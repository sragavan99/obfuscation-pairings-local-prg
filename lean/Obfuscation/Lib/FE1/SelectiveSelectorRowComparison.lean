module

public import Obfuscation.Lib.FE1.SelectiveSelectorRowCharge
public import Obfuscation.Lib.FE1.SelectiveComparison
import Obfuscation.Lib.TrackC.QuadViewCircuits

/-!
Checks the composition of a bounded selector-row circuit with a bounded shared continuation,
including both endpoint errors and the width-lifting charge.
Outside Lean: Mathlib's `PMF.bind_comm`, `PMF.bind_map`, `PMF.map_comp`, and `Fintype.card_fin`,
and cslib's `Circuit.eval_comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability
open scoped Cslib.Probability.PMF NNReal

variable {F : def_pairing} {κ r count n : ℕ} {G M A : Type} [Fintype G] [Fintype M]

/-- Width of the receiving description and a publicly chosen sequence of selector outputs. -/
abbrev selectorRowReadoutLength (F : def_pairing) (κ count : ℕ) :=
  F.descriptionLength κ + count * F.elementLength .two κ

/-- Serialize the output group words in the order of the supplied public slot addresses. -/
def selectorRowReadout (slots : Fin count → SelectorOutputSlot F κ r G M)
    (d : F.Desc κ) (powers : SelectorPowers F κ d r G M) : def_bits (selectorRowReadoutLength F κ count) :=
  bitsAppend (F.encodeDesc κ d) fun j =>
    let ix := finProdFinEquiv.symm j
    let p := slots ix.1
    F.encode .two κ d (powers p.1 p.2.1 p.2.2.1 p.2.2.2) ix.2

/-- The full circuit size of the injected row serializer. -/
def selectorRowCircuitSize (F : def_pairing) (κ r ell count : ℕ) (G M : Type) [Fintype G] [Fintype M] : ℕ :=
  mddhLength F κ .two 2 (SelectorRowWidth r M) 1 + 2 * selectorRowReadoutLength F κ count +
    3 * (Fintype.card (SelectorOutputSlot F κ r G M) * SelectorRowCircuit.entryCharge F κ r ell + 1)

/-- The row serializer exposes the same receiving description as the challenge input. -/
theorem selectorRowReadout_computes {ell : ℕ} (active : SelectorActiveRow F κ r G)
    (data : SelectorData F κ r G M A) (shifts : G × M → SelectorGuess r)
    (tape : SelectorRowWeights F κ r G M (def_bits ell)) (slots : Fin count → SelectorOutputSlot F κ r G M) :
    ∃ C : def_circuit (mddhLength F κ .two 2 (SelectorRowWidth r M) 1) (selectorRowReadoutLength F κ count),
      circuitSize C ≤ selectorRowCircuitSize F κ r ell count G M ∧
      ∀ X, evalCircuit C (SelectorRowSource F κ r M X) = selectorRowReadout slots X.desc
        (selectorInjectedPowers active X (selectorRowWeightsOnTape X.desc tape) data shifts) := by
  let wires (j : Fin (count * F.elementLength .two κ)) :
      SelectorOutputSlot F κ r G M × Fin (F.elementLength .two κ) :=
    let ix := finProdFinEquiv.symm j
    (slots ix.1, ix.2)
  have h := (SelectorRowCircuit.processor F κ r M).readDesc.append
    (SelectorRowCircuit.powers active tape data shifts wires)
  obtain ⟨C, hC, eval⟩ := h.exists_circuit
  exact ⟨C, circuitSize_le_of_gateCount C (by simpa only [Nat.zero_add] using hC), eval⟩

/-- Sample a continuation circuit after fixing the external auxiliary data. -/
def selectorReadoutProcess (slots : Fin count → SelectorOutputSlot F κ r G M)
    (readout : SelectorData F κ r G M A → PMF (def_circuit (selectorRowReadoutLength F κ count) n)) :
    SelectorProcessor F κ r n G M A :=
  fun d data powers => (readout data).map fun P => evalCircuit P (selectorRowReadout slots d powers)

/-- One independent draw of bounded circuits serves both selector challenge laws. -/
theorem Configuration.selectorRowBoundedProcessors (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (aux : PMF (SelectorData C.pairing (C.groupIndex I) r G M A))
    (slots : Fin count → SelectorOutputSlot C.pairing (C.groupIndex I) r G M)
    (readout : SelectorData C.pairing (C.groupIndex I) r G M A →
      PMF (def_circuit (selectorRowReadoutLength C.pairing (C.groupIndex I) count) n))
    (cap : ℕ) (fits : ∀ data ∈ aux.support, ∀ P ∈ (readout data).support, circuitSize P ≤ cap)
    (active : SelectorActiveRow C.pairing (C.groupIndex I) r G) :
    let F := C.pairing
    let κ := C.groupIndex I
    let ell := C.scalarTapeWidth I
    ∃ reductions : PMF (def_circuit (mddhLength F κ .two 2 (SelectorRowWidth r M) 1) n),
      (∀ P ∈ reductions.support, circuitSize P ≤ selectorRowCircuitSize F κ r ell count G M + cap) ∧
      ∀ real : Bool,
        dist (processMixture reductions (fun _ => widthChallengeLaw F κ (SelectorRowWidth r M) (some .two) real) id)
          (selectorRowsView (fun _ => aux) (selectorReadoutProcess slots readout) (active.val + if real then 0 else 1)) ≤
          (selectorRowDrawCount F κ r G M : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  classical
  intro F κ ell
  let T := SelectorRowWeights F κ r G M (def_bits ell)
  choose S hS hEval using fun (data : SelectorData F κ r G M A) (shifts : G × M → SelectorGuess r) (tape : T) =>
    selectorRowReadout_computes active data shifts tape slots
  let reductions := aux.bind fun data => (selectorShiftLaw r G M).bind fun shifts =>
    (selectorRowTapeLaw F κ r G M ell).bind fun tape => (readout data).map fun P => P.comp (S data shifts tape)
  refine ⟨reductions, ?_, fun real => ?_⟩
  · intro P hP
    obtain ⟨data, hd, hP⟩ := (PMF.mem_support_bind_iff _ _ _).mp hP
    obtain ⟨shifts, _, hP⟩ := (PMF.mem_support_bind_iff _ _ _).mp hP
    obtain ⟨tape, _, hP⟩ := (PMF.mem_support_bind_iff _ _ _).mp hP
    obtain ⟨R, hR, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hP
    exact (circuitSize_comp_le R _).trans ((Nat.add_le_add (fits data hd R hR) (hS data shifts tape)).trans_eq (Nat.add_comm _ _))
  have hLaw : processMixture reductions
      (fun _ => widthChallengeLaw F κ (SelectorRowWidth r M) (some .two) real) id =
      selectorInjectedWithTapeLaw (ell := ell) (fun _ => aux) (selectorReadoutProcess slots readout) active real := by
    let L := selectorChallengeSample F κ r M real
    unfold processMixture selectorInjectedWithTapeLaw
    simp only [reductions, PMF.bind_bind, PMF.bind_map, Function.comp_def, id_eq, selectorReadoutProcess]
    change (aux.bind fun data => (selectorShiftLaw r G M).bind fun shifts =>
      (selectorRowTapeLaw F κ r G M ell).bind fun tape => (readout data).bind fun P =>
        (L.map (SelectorRowSource F κ r M)).map (evalCircuit (P.comp (S data shifts tape)))) = _
    simp only [PMF.map_comp, Function.comp_def, Cslib.Circuits.Circuit.eval_comp]
    rw [PMF.bind_comm L aux]
    apply congrArg aux.bind
    funext data
    rw [PMF.bind_comm L (selectorShiftLaw r G M)]
    apply congrArg (selectorShiftLaw r G M).bind
    funext shifts
    rw [PMF.bind_comm L (selectorRowTapeLaw F κ r G M ell)]
    apply congrArg (selectorRowTapeLaw F κ r G M ell).bind
    funext tape
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    rw [PMF.bind_comm (readout data) L]
    apply congrArg L.bind
    funext X
    apply congrArg (readout data).bind
    funext P
    exact congrArg (PMF.pure ∘ evalCircuit P) (hEval data shifts tape X)
  rw [hLaw]
  exact C.selectorInjectedWithTapeLaw_dist I valid shape (fun _ => aux) (selectorReadoutProcess slots readout) active real

end Obfuscation.FE1

end
