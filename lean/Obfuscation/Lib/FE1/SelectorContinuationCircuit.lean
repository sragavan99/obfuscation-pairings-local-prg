module

public import Obfuscation.Lib.FE1.SelectorContinuationColumns
public import Obfuscation.Lib.FE1.OrderContinuationCircuit
import Obfuscation.Lib.FE1.OrderFormWidthBound
import Obfuscation.Lib.CircuitSize

/-!
Checks the bounded active quadratic simulation after a selector row
comparison and connects its encoded result to the suffix continuation.
Outside Lean: cslib's `Circuit.eval_comp` and Mathlib's `PMF.map_bind`
and `PMF.map_comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

abbrev SelectorContinuationNode (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) :=
  (S.plan.instructions.incoming t).get i

abbrev SelectorContinuationAdvice (t : Fin C.levels) :=
  (j : Fin (S.plan.instructions.incoming t).length) →
    SelectorOtherNodeAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.SelectorContinuationNode t j)

abbrev selectorContinuationTapes (t : Fin C.levels) :=
  (j : Fin (S.plan.instructions.incoming t).length) →
    SelectorOtherNodeTape C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.SelectorContinuationNode t j)

abbrev selectorContinuationQuadTape (t : Fin C.levels) :=
  QuadSimulatorSlot (S.plan.firstWidth t) (S.plan.secondWidth t) → def_bits (C.scalarTapeWidth I)

abbrev SelectorContinuationInput (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) :=
  SelectorNodeReadoutInput C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)

abbrev selectorContinuationSource (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) :=
  selectorNodeReadoutSource C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)

def selectorContinuationActiveOnTape (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (tapes : S.selectorContinuationTapes t)
    (quad : S.selectorContinuationQuadTape t) (X : S.SelectorContinuationInput t i) :
    Option (S.plan.CompleteLevelWord t) :=
  let columns := selectorContinuationColumns i data tapes X
  quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing X.1 t)
    (fun j => columns[j.val]?.getD 0) quad

/-- Gate count for the active simulation and its packed fixed prefix. -/
def selectorActiveContinuationGates (t : Fin C.levels) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  S.orderViewInputWidth + quadSimulatorGates F κ (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t)
    (quadProcessorUnit F κ + orderFormScalarGates F κ (orderFormWidth C I) +
      selectorContinuationColumnCost F κ ell (S.plan.instructions.incoming t) + reshareDrawCost F κ ell)

def selectorActiveContinuationSize (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) : ℕ :=
  selectorNodeReadoutWidth C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i) +
    2 * S.orderContinuationInputWidth t + 3 * (S.selectorActiveContinuationGates t + 1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem exists_selectorActiveContinuationCircuit (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (tapes : S.selectorContinuationTapes t)
    (quad : S.selectorContinuationQuadTape t) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I) :
    ∃ A : def_circuit (selectorNodeReadoutWidth C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i))
      (S.orderContinuationInputWidth t), circuitSize A ≤ S.selectorActiveContinuationSize t i ∧
        ∀ X : S.SelectorContinuationInput t i,
          evalCircuit A (S.selectorContinuationSource t i X) =
            S.orderContinuationSource t (X.1, S.orderContinuationAdvice matrix prior,
              S.selectorContinuationActiveOnTape t i data tapes quad X) := by
  let K := selectorNodeReadoutProcessor C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)
  have hForms := S.plan.orderForms_computes K (C.rows I S.wirings) S.sharing t
    (S.plan.orderForm_fits (C.rows I S.wirings) S.sharing t)
  have hPowers (q : Fin (S.plan.columns t)) := selectorContinuationColumn_computes i data tapes q.val
  have hActive := quadSimulatorBounded_computes K hForms hPowers (fun j => QuadComputes.const (quad j))
  have hOut := K.readDesc.append ((QuadComputes.const (S.orderContinuationAdvice matrix prior)).append hActive)
  obtain ⟨A, hA, hRun⟩ := hOut.exists_circuit
  refine ⟨A, circuitSize_le_of_gateCount A ?_, hRun⟩
  simpa only [selectorActiveContinuationGates, Nat.zero_add, reshareDrawCost] using hA

/-- Independent fair tapes for the preceding placements and the active quadratic sampler. -/
def selectorContinuationTapeLaw (t : Fin C.levels) :
    PMF (S.selectorContinuationTapes t × S.selectorContinuationQuadTape t) :=
  let tapes := PMF.pi (fun j => selectorOtherNodeTapeLaw C.pairing (C.groupIndex I)
    (C.scalarTapeWidth I) (S.SelectorContinuationNode t j))
  tapes.bind fun earlier => (PMF.uniformOfFintype (S.selectorContinuationQuadTape t)).map (Prod.mk earlier)

/-- The two challenge endpoints share the same mixture of continuation circuits. -/
def selectorContinuationCircuitLaw (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I) :
    PMF (def_circuit (selectorNodeReadoutWidth C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)) n) :=
  (S.selectorContinuationTapeLaw t).bind fun tape =>
    (S.orderContinuationCircuitLaw t).map fun R =>
      R.comp ((S.exists_selectorActiveContinuationCircuit t i data tape.1 tape.2 prior matrix).choose)

theorem selectorContinuationCircuitLaw_size (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I)
    (A : def_circuit (selectorNodeReadoutWidth C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)) n)
    (h : A ∈ (S.selectorContinuationCircuitLaw t i data prior matrix).support) :
    circuitSize A ≤ S.selectorActiveContinuationSize t i + S.orderContinuationCircuitSize t n := by
  obtain ⟨tape, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨R, hR, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact (circuitSize_comp_le R _).trans (Nat.add_le_add (S.orderContinuationCircuitLaw_size t R hR)
    (S.exists_selectorActiveContinuationCircuit t i data tape.1 tape.2 prior matrix).choose_spec.1) |>.trans_eq
    (Nat.add_comm _ _)

theorem selectorContinuationCircuitLaw_eval (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I)
    (X : S.SelectorContinuationInput t i) :
    ((S.selectorContinuationCircuitLaw (n := n) t i data prior matrix).map
      (fun A => evalCircuit A (S.selectorContinuationSource t i X))) =
      (S.selectorContinuationTapeLaw t).bind fun tape =>
        (S.orderContinuationCircuitLaw t).map fun R =>
          evalCircuit R (S.orderContinuationSource t (X.1, S.orderContinuationAdvice matrix prior,
            S.selectorContinuationActiveOnTape t i data tape.1 tape.2 X)) := by
  simp only [selectorContinuationCircuitLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, Cslib.Circuits.Circuit.eval_comp]
  apply congrArg (S.selectorContinuationTapeLaw t).bind
  funext tape
  apply congrArg (fun f => (S.orderContinuationCircuitLaw t).map f)
  funext R
  change evalCircuit R (evalCircuit _ (S.selectorContinuationSource t i X)) = _
  rw [(S.exists_selectorActiveContinuationCircuit t i data tape.1 tape.2 prior matrix).choose_spec.2 X]

end Obfuscation.FE1.SetupPlan

end
