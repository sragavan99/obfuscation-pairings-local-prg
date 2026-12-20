module

public import Obfuscation.Lib.FE1.OrderQuadNativeOutput
import Obfuscation.Lib.FE1.OrderContinuation
import Obfuscation.Lib.FE1.OrderFormWidthBound
import Obfuscation.Lib.CircuitSize

/-!
Checks the supported native quadratic auxiliary circuit with all earlier words
and the root matrix in its payload, including its circuit size bound.
Outside Lean: Lean's `Function.update_self` and `Function.update_of_ne`, and
cslib's `Circuit.eval_comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Circuits

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

private theorem encodeScalar_transport {F : def_pairing} {κ : ℕ} {d e : F.Desc κ}
    (h : d = e) (z : F.Scalar κ d) : F.encodeScalar κ d z = F.encodeScalar κ e (cast (congrArg (F.Scalar κ) h) z) := by
  cases h
  rfl

variable (t : Fin C.levels) (msg : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
variable (coin : S.OrderQuadFairCoins)

set_option maxHeartbeats 1000000 in
/-- Compute each earlier complete word with fixed keys, form coefficients, and rows. -/
theorem nativeQuadPrior_computes (correct : S.plan.InstructionsCorrect) (j : Fin C.levels) :
    QuadComputes (w := quadViewLength C.pairing (C.groupIndex I) (S.plan.firstWidth j) (S.plan.secondWidth j)
      (S.plan.columns j)) (S.nativeQuadSource t)
      (fun d => (nativeQuadPrior (S.nativeQuadHonest t msg fit coin d) t j : S.plan.CompleteLevelWord j)) S.nativeQuadPrefixGates := by
  by_cases hj : j < t
  · let H := S.nativeQuadHonest t msg fit coin
    let K := S.nativeQuadProcessor t j
    let base := S.honestStateOnFairDraws msg fit coin
    have eq (d : C.pairing.Desc (C.groupIndex I)) : (S.withActiveGroup t d).groups j = S.groups j := by
      simp only [Function.update_of_ne (ne_of_lt hj)]
    have hr : QuadComputes (S.nativeQuadSource t) (fun _ => C.pairing.encodeDesc (C.groupIndex I) (S.groups j)) 0 :=
      K.readDesc.eq_output fun d => congrArg (C.pairing.encodeDesc (C.groupIndex I)) (eq d)
    let left d (i : Fin (S.plan.firstWidth j)) : C.pairing.Scalar (C.groupIndex I) (S.groups j) :=
      cast (congrArg (C.pairing.Scalar (C.groupIndex I)) (eq d)) (((H d).quadData j).z₁ i)
    let right d (i : Fin (S.plan.secondWidth j)) : C.pairing.Scalar (C.groupIndex I) (S.groups j) :=
      cast (congrArg (C.pairing.Scalar (C.groupIndex I)) (eq d)) (((H d).quadData j).z₂ i)
    obtain ⟨hl, hv⟩ := S.nativeQuadInputs t msg fit coin j hj.le correct
    let cap := OrderHonestState.quadInputEntryGates S j S.nativeQuadReadCost
    have hLeft (i : Fin (S.plan.firstWidth j)) : QuadComputes (S.nativeQuadSource t)
        (fun d => C.pairing.encodeScalar (C.groupIndex I) (S.groups j) (left d i)) cap :=
      (hl i).eq_output fun d => encodeScalar_transport (eq d) (((H d).quadData j).z₁ i)
    have hRight (i : Fin (S.plan.secondWidth j)) : QuadComputes (S.nativeQuadSource t)
        (fun d => C.pairing.encodeScalar (C.groupIndex I) (S.groups j) (right d i)) cap :=
      (hv i).eq_output fun d => encodeScalar_transport (eq d) (((H d).quadData j).z₂ i)
    have hw : QuadComputes (S.nativeQuadSource t)
        (fun d => S.orderCompleteAt j (S.groups j) base.setupTail base.encryption.tape (left d) (right d))
        (earlierQuadGates C.pairing (C.groupIndex I) (S.plan.firstWidth j) (S.plan.secondWidth j)
          (S.plan.columns j) cap) :=
      earlierQuad_computes (F := C.pairing) (κ := C.groupIndex I) (src := S.nativeQuadSource t)
        (u := S.plan.firstWidth j) (v := S.plan.secondWidth j) (Q := S.plan.columns j) (d := S.groups j)
        hr (S.orderMasterAt j (S.groups j) base.setupTail)
        (S.orderRowsOnRaw j (S.groups j) base.encryption.tape)
        (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups j) j) left right hLeft hRight
    refine (hw.budget ?_).eq_output ?_
    · unfold nativeQuadPrefixGates
      refine (Finset.single_le_sum (f := fun j => earlierQuadGates C.pairing (C.groupIndex I)
        (S.plan.firstWidth j) (S.plan.secondWidth j) (S.plan.columns j)
        (OrderHonestState.quadInputEntryGates S j S.nativeQuadReadCost)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_right _ _)
    · intro d
      change S.orderCompleteAt j (S.groups j) base.setupTail base.encryption.tape (left d) (right d) =
        nativeQuadPrior (H d) t j
      rw [nativeQuadPrior, ite_eq_left hj, (H d).completeLevel_onRaw,
        S.nativeQuadTail t msg fit coin d, S.nativeQuadTape t msg fit coin d]
      have he := S.orderCompleteAt_cast j (eq d) base.setupTail base.encryption.tape
        ((H d).quadData j).z₁ ((H d).quadData j).z₂
      simpa only [left, right, orderCompleteAt, orderRowsOnRaw] using he.symm
  · exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun d => by simp only [nativeQuadPrior, ite_eq_right hj]

private theorem encodeAux_transport {F : def_pairing} {κ u v q a b : ℕ} {d e : F.Desc κ}
    (h : d = e) (out : QuadAuxData (F.Scalar κ d) u v q a) (payload : def_bits b) :
    quadEncodeAuxData (P := F) (κ := κ) (d := d) (a := b) {out with data := payload} =
      quadEncodeAuxData (@quadAuxWithPayload F κ u v q a b d e h out payload) := by
  cases h
  rfl

set_option maxHeartbeats 1000000 in
/-- The explicit bound covers the auxiliary's private operands, coefficient words, and payload. -/
theorem nativeQuadOutput_computes (correct : S.plan.InstructionsCorrect) :
    QuadComputes (S.nativeQuadSource t) (fun d => quadEncodeAuxData (S.nativeQuadOutput t msg fit coin d))
      (S.nativeQuadAuxGates t) := by
  let H := S.nativeQuadHonest t msg fit coin
  let K := S.nativeQuadProcessor t t
  let prior d := nativeQuadPrior (H d) t
  let matrix d := (H d).encryption.powerB
  let out (d : C.pairing.Desc (C.groupIndex I)) : QuadAuxData (K.Scalar d)
      (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t) S.orderViewInputWidth :=
    { (H d).quadData t with data := S.orderContinuationAdvice (matrix d) (prior d) }
  have hMatrix : QuadComputes (S.nativeQuadSource t) matrix S.nativeQuadPrefixGates :=
    (S.nativeQuadMatrix t msg fit coin).budget (Nat.le_add_left _ _)
  have hData := S.orderContinuationAdvice_computes hMatrix (S.nativeQuadPrior_computes t msg fit coin correct)
  obtain ⟨hl, hr⟩ := S.nativeQuadInputs t msg fit coin t le_rfl correct
  have hf : ∀ q i, K.ScalarComputes (fun d => (out d).forms q i)
      (orderFormScalarGates C.pairing (C.groupIndex I) (orderFormWidth C I)) :=
    S.plan.orderForms_computes K (C.rows I S.wirings) S.sharing t (S.plan.orderForm_fits (C.rows I S.wirings) S.sharing t)
  have hc := QuadProcessor.quadAuxData_computes K out hl hr hf hData
  refine hc.eq_output fun d => ?_
  simp only [out, prior, matrix, H, nativeQuadOutput, ← encodeAux_transport]
  rfl

set_option maxHeartbeats 1000000 in
/-- Compose the description preprocessor with the auxiliary gates and count the input and output ports. -/
theorem nativeQuadOutput_circuit (correct : S.plan.InstructionsCorrect) :
    ∃ A : def_circuit (C.pairing.descriptionLength (C.groupIndex I))
      (quadAuxLength C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)
        (S.plan.columns t) S.orderViewInputWidth),
      circuitSize A ≤ S.nativeQuadAuxSize t ∧ ∀ d,
        evalCircuit A (C.pairing.encodeDesc (C.groupIndex I) d) = quadEncodeAuxData (S.nativeQuadOutput t msg fit coin d) := by
  obtain ⟨A, hA, a⟩ := (S.nativeQuadSource_computes t).exists_circuit
  obtain ⟨B, hB, b⟩ := (S.nativeQuadOutput_computes t msg fit coin correct).exists_circuit
  refine ⟨B.comp A, (circuitSize_comp_le B A).trans ?_, fun d => ?_⟩
  · have h := Nat.add_le_add (circuitSize_le_of_gateCount B hB) (circuitSize_le_of_gateCount A hA)
    refine h.trans ?_
    dsimp only [nativeQuadAuxSize]
    omega
  · simp only [Circuit.eval_comp, a, b]

/-- The independent fair tape can be used as the auxiliary PMF in the quadratic comparison. -/
def nativeQuadAux (correct : S.plan.InstructionsCorrect) :
    QuadAux C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t)
      S.orderViewInputWidth (S.nativeQuadAuxSize t) S.OrderQuadFairCoins where
  output := fun d coin => S.nativeQuadOutput t msg fit coin d
  circuit := fun coin => Classical.choose (S.nativeQuadOutput_circuit t msg fit coin correct)
  correct := fun d _ coin => (Classical.choose_spec (S.nativeQuadOutput_circuit t msg fit coin correct)).2 d
  size_le := fun coin => (Classical.choose_spec (S.nativeQuadOutput_circuit t msg fit coin correct)).1

end Obfuscation.FE1.SetupPlan
