module

public import Obfuscation.Statements.lem_one_share_sim
public import Obfuscation.Lib.TrackC.OneShareEmissions
public import Obfuscation.Lib.ExpGarbling.ExponentRange
public import Obfuscation.Lib.OpenPower.MaskPower

/-!
Outside Lean: `Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`),
`CslibFrontier.Probability.Product` (`PMF.pi`, `PMF.pi_map`),
`CslibFrontier.Probability.StatisticalDistance.CloseTo`
(`CloseTo.bind_left`, `CloseTo.bind_right`), and
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_bind`, `PMF.bind_map`).
The interval comparison uses `CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete`
(`indistinguishableWithin_edaBitMask_div`) through `OneShareOpening`
and `OneShareSmudging`.
-/

@[expose] public section

namespace Obfuscation

open scoped BigOperators
open Cslib.Probability.PMF (pi pi_map pi_uniformOfFintype uniformOfFintype
  uniformOfFintype_map_equiv uniformOfFintype_prod)


section

open ExpGarbling OpenPower Routing
open Cslib.Probability (CloseTo)
open scoped ENNReal

private theorem oneShare_main (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    {q n o ellP W h S₀ : ℕ} (data : Sharing.SharingPublic q ellP W h S₀ (n + NB ellP))
    (layout : Layout q n o) (x : def_bits n) (rawB : def_bits (NB ellP)) (u : Fin (h + 1))
    (outside : Fin h → Sharing.ShareArray (M q) (Sharing.outputTypeCount q ellP W h S₀))
    (realizes : Sharing.RealizesOpening data layout x rawB) :
    CloseTo (Sharing.realLaw F κ d data layout x rawB u outside)
      (Sharing.idealLaw F κ d data layout x rawB u outside)
      ((↑(AM q ellP * M q ^ 2) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * W ^ 4))⁻¹) := by
  let zeroWords : Sharing.MaskWordGrid q ellP W := fun _ => ⟨0, Nat.two_pow_pos _⟩
  let exponents (wire : Sharing.SelectedWireGrid q ellP) :=
    Sharing.scalarExponents layout x rawB (Sharing.wireWordMatrix u outside wire zeroWords)
  let disclose (wire : Sharing.SelectedWireGrid q ellP) := Sharing.disclosureOf F κ d rawB (exponents wire)
  let outsideSum (i : Sharing.OpeningIndex q ellP) :=
    maskValue (ellP := ellP) (W := W) (Sharing.maskWords (Sharing.omittedArray u outside) i)
  let opened (wire : Sharing.SelectedWireGrid q ellP) (words : Sharing.MaskWordGrid q ellP W)
      (i : Sharing.OpeningIndex q ellP) := outsideSum i + exponents wire i + (words i).val
  let kernel (wire : Sharing.SelectedWireGrid q ellP) (y : Sharing.OpeningIndex q ellP → ℕ) :
      PMF (Sharing.SimulationView F κ d q ellP W h S₀) :=
    (Sharing.simulationFromOpening data u outside y).map fun view =>
      ⟨disclose wire, view, fun i => maskPower F .two κ d (y i) - (disclose wire).scalarPower i⟩
  let wireLaw := uniformOfFintype (Sharing.SelectedWireGrid q ellP)
  have expEq (wire : Sharing.SelectedWireGrid q ellP) (words : Sharing.MaskWordGrid q ellP W)
      (masks : Sharing.SelectedFormulaGrid q ellP W h S₀) (edges : Sharing.SelectedEdgeGrid q ellP W h S₀) :
      Sharing.scalarExponents layout x rawB (u.insertNth (Sharing.selectedTape wire words masks edges) outside) =
        exponents wire :=
    Sharing.scalarExponents_selectedTape u outside wire words masks edges layout x rawB zeroWords
      (fun _ _ _ => false) (fun _ _ _ _ _ => false)
  have readOpening (wire : Sharing.SelectedWireGrid q ellP) (words : Sharing.MaskWordGrid q ellP W) :
      Sharing.sharingTranscript data (globalMessage x rawB) (Sharing.wireWordMatrix u outside wire words) =
        Sharing.openingTranscript (W := W) (h := h) (opened wire words) := by
    rw [realizes]
    congr 1
    funext i
    change maskedValue (ellP := ellP) (W := W)
      (Sharing.scalarExponents layout x rawB (u.insertNth (Sharing.selectedTape wire words _ _) outside) i)
      (Sharing.maskWords (u.insertNth (Sharing.selectedTape wire words _ _) outside) i) = _
    rw [maskedValue, expEq, Sharing.maskValue_selectedTape]
    change exponents wire i + (outsideSum i + (words i).val) = _
    unfold opened
    ac_rfl
  have realSplit :
      Sharing.realLaw F κ d data layout x rawB u outside =
        wireLaw.bind (fun wire => (Sharing.trueOpeningLaw u outside (exponents wire)).bind (kernel wire)) := by
    unfold Sharing.realLaw
    rw [Sharing.selectedTape_bind]
    congr 1
    funext wire
    rw [Sharing.trueOpeningLaw_eq_wordGrid, PMF.bind_map]
    congr 1
    funext words
    change _ = kernel wire (opened wire words)
    unfold kernel
    rw [← Sharing.selectedEmissions_law data (globalMessage x rawB) u outside wire words (opened wire words)
      (readOpening wire words)]
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1
    funext masks
    congr 1
    funext edges
    congr 1
    funext coins
    simp only [Function.comp_apply, expEq]
    congr 1
    funext i
    rw [Sharing.maskValue_selectedTape]
    change maskPower F .two κ d (outsideSum i + (words i).val) =
      maskPower F .two κ d (opened wire words i) - maskPower F .two κ d (exponents wire i)
    rw [show opened wire words i = exponents wire i + (outsideSum i + (words i).val) by
      unfold opened
      ac_rfl, maskPower_add_sub_left]
  have idealSplit :
      Sharing.idealLaw F κ d data layout x rawB u outside =
        wireLaw.bind (fun wire => (Sharing.replacementOpeningLaw u outside).bind (kernel wire)) := by
    unfold Sharing.idealLaw
    rw [Sharing.selectedTape_bind]
    simp only [expEq, PMF.bind_const]
    rfl
  rw [realSplit, idealSplit]
  apply CloseTo.bind_right
  intro wire _
  refine (Sharing.trueOpeningLaw_closeTo u outside (exponents wire) ?_).bind_left (kernel wire)
  intro i
  exact transcriptExponent_lt layout (Sharing.wireWordMatrix u outside wire zeroWords)
    ((Nat.le_add_right _ _).trans (Sharing.slotPrefixFits q ellP W h S₀)) x rawB
    (gridSite i.1.1 i.1.2) i.2

theorem lem_one_share_sim : Statements.lem_one_share_sim := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro XLen h u X
    exact Sharing.outsideInputsLaw_uniform u X
  · intro q ellP W h S₀ u outside
    exact Sharing.wireCoinsLaw_uniform u outside
  · intro q ellP W h S₀ output site wire
    exact Sharing.wireCoinGrid_offset output site wire
  · intro m
    exact ⟨Sharing.treeIncidence_injective m, Sharing.treeIncidence_range m⟩
  · intro F κ d q n o ellP W h S₀ data layout x rawB u outside realizes
    exact oneShare_main F κ d data layout x rawB u outside realizes

end

end Obfuscation

end
