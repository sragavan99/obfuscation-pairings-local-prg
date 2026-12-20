module

public import Obfuscation.Defs.Sharing.Simulation
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.IID
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Outside Lean: `CslibFrontier.Probability.IID` (`PMF.piFin_const`, `PMF.piFin_map`,
`PMF.iid_uniformOfFintype`), cslib-frontier `PMF.pi_map`, `PMF.pi_uniformOfFintype`,
`PMF.uniformOfFintype_map_equiv` and `BitString.bitEquiv`, cslib
`PMF.uniformOfFintype_prod`, and Mathlib `PMF.map_comp`, `PMF.bind_map` and
`PMF.map_bind`.
Checks that the one-share simulation uses only independent fair bits.
-/

@[expose] public noncomputable section

namespace Obfuscation.Sharing

open Cslib Cslib.Probability.PMF OpenPower ExpGarbling LocalVariables Routing

abbrev SimUpperPosition (n : ℕ) := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2}

abbrev SimFormulaCoordinate (M a n : ℕ) := SharingCell M × Fin a × (SimUpperPosition n ⊕ Fin n)

abbrev SimEdgeCoordinate (M a n h j : ℕ) := Fin a × SharingPosition n ×
  TreeEdge (connectorLeafCount n h j) × Fin M × Fin M

abbrev SimEmissionCoordinate (M a n h j XLen : ℕ) :=
  (Fin h × Fin XLen) ⊕ (SimFormulaCoordinate M a n ⊕ SimEdgeCoordinate M a n h j)

abbrev SimTapeCoordinate (q ellP W h S₀ XLen : ℕ) :=
  (OpeningIndex q ellP × Fin (maskWidth ellP W)) ⊕
    SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h
      (JLoc q ellP W) XLen

instance (M a n h j XLen : ℕ) : Fintype (SimEmissionCoordinate M a n h j XLen) := by
  unfold SimEmissionCoordinate SimFormulaCoordinate SimUpperPosition SimEdgeCoordinate
  infer_instance

instance (q ellP W h S₀ XLen : ℕ) : Fintype (SimTapeCoordinate q ellP W h S₀ XLen) := by
  unfold SimTapeCoordinate
  infer_instance

instance (M a n h j XLen : ℕ) : DecidableEq (SimEmissionCoordinate M a n h j XLen) :=
  Classical.decEq _

instance (q ellP W h S₀ XLen : ℕ) : DecidableEq (SimTapeCoordinate q ellP W h S₀ XLen) :=
  Classical.decEq _

private theorem bitValue_equiv (b : Bool) : bitValue b = BitString.bitEquiv.symm b := by cases b <;> rfl

/-- The replacement word is a fair mask of the same width added to the fixed outside sum. -/
def simOpeningFromTape {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (fair : OpeningIndex q ellP → def_bits (maskWidth ellP W)) (i : OpeningIndex q ellP) : ℕ :=
  maskValue (ellP := ellP) (W := W) (maskWords (omittedArray u outside) i) + unsigned (fair i)

theorem simOpeningFromTape_lt {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (fair : OpeningIndex q ellP → def_bits (maskWidth ellP W)) (i : OpeningIndex q ellP) :
    simOpeningFromTape u outside fair i < 2 ^ openedWidth ellP W (h + 1) := by
  have masks : maskValue (ellP := ellP) (W := W) (maskWords (omittedArray u outside) i) ≤
      (h + 1) * 2 ^ maskWidth ellP W := by
    unfold maskValue
    calc
      _ ≤ ∑ _ : Fin (h + 1), 2 ^ maskWidth ellP W := Finset.sum_le_sum (fun _ _ => Fin.isLt _ |>.le)
      _ = _ := by simp
  unfold simOpeningFromTape
  calc
    _ < (h + 1) * 2 ^ maskWidth ellP W + 2 ^ maskWidth ellP W :=
      Nat.add_lt_add_of_le_of_lt masks (Fin.isLt _)
    _ = (h + 1 + 1) * 2 ^ maskWidth ellP W := by rw [Nat.add_mul (h + 1), Nat.one_mul]
    _ ≤ 2 ^ Nat.clog 2 (h + 1 + 1) * 2 ^ maskWidth ellP W :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]

/-- Read the outside global shares followed by the triangular form and edge coins. -/
def simEmissionFromTape {q ellP W h S₀ XLen : ℕ} (data : SharingPublic q ellP W h S₀ XLen)
    (u : Fin (h + 1)) (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (opened : OpeningIndex q ellP → ℕ)
    (fair : SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (JLoc q ellP W) XLen → Bool) :
    SharingView (M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (JLoc q ellP W) :=
  let outsideInputs := fun s j => bitValue (fair (.inl (s, j)))
  let transcript := openingTranscript (W := W) (h := h) opened
  let systems := fun cell f => triangularMaskSim (transcript cell f)
    (fun r => bitValue (fair (.inr (.inl (cell, f, .inl r)))))
    (fun r => bitValue (fair (.inr (.inl (cell, f, .inr r)))))
  let off := sharingOffTree data u outsideInputs outside
  fun cell f p v => sharingFillTree u (systems cell f p.1 p.2) (off cell f p)
    (fun e => bitValue (fair (.inr (.inr (f, p, e, cell.2, cell.1))))) v

private theorem replacementOpeningLaw_eq_fair {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) :
    replacementOpeningLaw u outside =
      (uniformOfFintype (OpeningIndex q ellP → def_bits (maskWidth ellP W))).map
        (simOpeningFromTape u outside) := by
  let e := openingIndex q ellP
  let read : (Fin ((M q * M q) * AM q ellP) → def_bits (maskWidth ellP W)) ≃
      (OpeningIndex q ellP → def_bits (maskWidth ellP W)) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  unfold replacementOpeningLaw
  dsimp only
  simp only [piFin_map, piFin_const, iid_uniformOfFintype, PMF.map_comp]
  have hr := uniformOfFintype_map_equiv read
  let words := Equiv.arrowCongr (Equiv.refl (Fin ((M q * M q) * AM q ellP)))
    (BitString.equivFin (maskWidth ellP W))
  have hw := uniformOfFintype_map_equiv words
  rw [← hr, ← hw, PMF.map_comp, PMF.map_comp]
  congr 1
  funext tape i
  simp [read, words, e, simOpeningFromTape, Function.comp_apply]

private theorem uniformProduct_map {A B R : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (f : A → B → R) :
    (uniformOfFintype A).bind (fun a => (uniformOfFintype B).map (f a)) =
      (uniformOfFintype (A × B)).map (fun p => f p.1 p.2) := by
  rw [← uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

private def simInputEquiv (XLen h : ℕ) : ((Fin h × Fin XLen) → Bool) ≃ SharingInputShares XLen h :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => BitString.bitEquiv.symm)

private def simFormulaEquiv (M a n : ℕ) : (SimFormulaCoordinate M a n → Bool) ≃
    (SharingCell M → Fin a → FormulaUpperTape n × FormulaShiftTape n) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
      (Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.piCongrRight fun _ => BitString.bitEquiv.symm)
          (Equiv.piCongrRight fun _ => BitString.bitEquiv.symm))))

private def simEdgeEquiv (M a n h j : ℕ) : (SimEdgeCoordinate M a n h j → Bool) ≃ TreeCoinGrid M a n h j :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))

private def simEmissionEquiv (M a n h j XLen : ℕ) : (SimEmissionCoordinate M a n h j XLen → Bool) ≃
    (SharingInputShares XLen h × ((SharingCell M → Fin a → FormulaUpperTape n × FormulaShiftTape n) ×
      TreeCoinGrid M a n h j)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (simInputEquiv XLen h)
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (simFormulaEquiv M a n) (simEdgeEquiv M a n h j))))

/-- The emissions in the frozen kernel are exactly the readout of the named fair coins. -/
theorem simulationFromOpening_eq_fair {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (opened : OpeningIndex q ellP → ℕ) :
    simulationFromOpening data u outside opened =
      (uniformOfFintype (SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1))
        (formulaPaddingIndex S₀) h (JLoc q ellP W) XLen → Bool)).map
          (simEmissionFromTape data u outside opened) := by
  classical
  let a := encodedBitCount q ellP W (h + 1)
  let n := formulaPaddingIndex S₀
  let j := JLoc q ellP W
  let transcript := openingTranscript (W := W) (h := h) opened
  let system (c : SharingCell (M q)) (f : Fin a) (t : FormulaUpperTape n × FormulaShiftTape n) :=
    triangularMaskSim (transcript c f) t.1 t.2
  have hf (c : SharingCell (M q)) :
      (pi fun f : Fin a => triangularMaskSimLaw n (transcript c f)) =
      (uniformOfFintype (Fin a → FormulaUpperTape n × FormulaShiftTape n)).map (fun tapes f => system c f (tapes f)) := by
    simp only [triangularMaskSimLaw, triangularMaskTapeLaw, pi_map, pi_uniformOfFintype]
    rfl
  have hsystems : (pi fun c : SharingCell (M q) => pi fun f : Fin a => triangularMaskSimLaw n (transcript c f)) =
      (uniformOfFintype (SharingCell (M q) → Fin a → FormulaUpperTape n × FormulaShiftTape n)).map
        (fun tapes c f => system c f (tapes c f)) := by
    simp only [hf, pi_map, pi_uniformOfFintype]
  unfold simulationFromOpening
  dsimp only
  rw [hsystems]
  simp only [PMF.bind_map, Function.comp_def, uniformProduct_map]
  rw [← uniformOfFintype_map_equiv (simEmissionEquiv (M q) a n h j XLen), PMF.map_comp]
  congr 1
  funext tape cell f p v
  simp only [simEmissionFromTape, Function.comp_apply, simEmissionEquiv, simInputEquiv, simFormulaEquiv,
    simEdgeEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, bitValue_equiv]
  rfl

/-- Fix every independent coin of the explicit kernel using one flat fair tape. -/
def simFromTape {q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (powers : Disclosure F κ d q ellP)
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Bool) : SimulationView F κ d q ellP W h S₀ :=
  let opened := simOpeningFromTape u outside (fun i k => tape (.inl (i, k)))
  ⟨powers, simEmissionFromTape data u outside opened (tape ∘ .inr),
    fun i => maskPower F .two κ d (opened i) - powers.scalarPower i⟩

/-- In particular the common processor's coins do not depend on the group or the disclosure. -/
theorem simLaw_eq_fairTape {q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (powers : Disclosure F κ d q ellP) :
    simLaw F κ d data u outside powers =
      (uniformOfFintype (SimTapeCoordinate q ellP W h S₀ XLen → Bool)).map
        (simFromTape F κ d data u outside powers) := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow (OpeningIndex q ellP × Fin (maskWidth ellP W))
      (SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h
        (JLoc q ellP W) XLen) Bool).trans (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))
  simp only [simLaw, replacementOpeningLaw_eq_fair, PMF.bind_map, simulationFromOpening_eq_fair,
    PMF.map_comp, Function.comp_def, uniformProduct_map]
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

end Obfuscation.Sharing

end
