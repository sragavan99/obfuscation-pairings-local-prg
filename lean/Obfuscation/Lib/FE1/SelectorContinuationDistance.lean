module

public import Obfuscation.Lib.FE1.SelectorContinuationCircuit
public import Obfuscation.Lib.FE1.SelectorContinuationSampling
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Ring

/-!
Checks that the bounded selector continuation loses at most one charge
per preceding placement coordinate, active quadratic draw, or suffix draw.
Outside Lean: cslib-frontier's `PMF.dist_bind_le`, and Mathlib's PMF map and
bind equations, the triangle inequality and real arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

def selectorContinuationDraws (t : Fin C.levels) : ℕ :=
  selectorContinuationPlacedDraws C.pairing (C.groupIndex I) (S.plan.instructions.incoming t) +
    (9 + 9 * (S.plan.firstWidth t + S.plan.secondWidth t)) +
      ((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum

/-- Exact continuation of one active node, holding the other supplied honest tapes fixed. -/
def selectorContinuationExact (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I)
    (X : S.SelectorContinuationInput t i) : BitLaw n :=
  (selectorContinuationColumnsExact i data X).bind fun powers =>
    (quadOrderFromPowers (S.plan.orderForms (C.rows I S.wirings) S.sharing X.1 t) (fun j => powers[j.val]?.getD 0)).bind
      ((S.orderContinuationPlan t X.1).orderContinuation t prior matrix)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem selectorContinuationCircuitLaw_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (data : S.SelectorContinuationAdvice t) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I)
    (X : S.SelectorContinuationInput t i)
    (good : ∀ j, S.orderContinuationGroups t X.1 j ∈ (C.pairing.setup (C.groupIndex I)).support) :
    dist (S.selectorContinuationExact (n := n) t i data prior matrix X)
      ((S.selectorContinuationCircuitLaw t i data prior matrix).map
        (fun A => evalCircuit A (S.selectorContinuationSource t i X))) ≤
        (S.selectorContinuationDraws t : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  let δ := (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ)
  let form := S.plan.orderForms (C.rows I S.wirings) S.sharing X.1 t
  let tapeLaw := PMF.pi (fun j => selectorOtherNodeTapeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    (S.SelectorContinuationNode t j))
  let cols := fun tape : S.selectorContinuationTapes t => selectorContinuationColumns i data tape X
  let finish : Option (S.plan.CompleteLevelWord t) → BitLaw n := (S.orderContinuationPlan t X.1).orderContinuation (n := n) t prior matrix
  let qLaw := PMF.uniformOfFintype (S.selectorContinuationQuadTape t)
  let exactQuad := fun (lst : List (C.pairing.Carrier .two (C.groupIndex I) X.1)) =>
    quadOrderFromPowers form (fun j => lst[j.val]?.getD 0)
  let boundedQuad := fun (lst : List (C.pairing.Carrier .two (C.groupIndex I) X.1)) =>
    qLaw.map (quadSimulatorBounded form (fun j => lst[j.val]?.getD 0))
  have hd : X.1 ∈ (C.pairing.setup (C.groupIndex I)).support := by
    simpa only [orderContinuationGroups, ite_true] using good t
  rw [S.selectorContinuationCircuitLaw_eval]
  let mid₁ := tapeLaw.bind fun tape => (exactQuad (cols tape)).bind finish
  let mid₂ := tapeLaw.bind fun tape => (boundedQuad (cols tape)).bind finish
  refine (dist_triangle _ mid₁ _).trans ?_
  have hPlace := selectorContinuationColumns_dist valid shape i data X hd (fun lst => (exactQuad lst).bind finish)
  have hQuad : dist mid₁ mid₂ ≤ ((9 + 9 * (S.plan.firstWidth t + S.plan.secondWidth t) : ℕ) : ℝ) * δ := by
    apply bind_dist_le_const
    intro tape _
    have h := C.quadSimulatorBounded_dist I valid shape hd form (fun j => (cols tape)[j.val]?.getD 0)
    rw [dist_comm] at h
    exact (PMF.dist_bind_le _ _ finish).trans h
  have hSuffix : dist mid₂ ((S.selectorContinuationTapeLaw t).bind fun tape =>
      (S.orderContinuationCircuitLaw t).map fun R =>
        evalCircuit R (S.orderContinuationSource t (X.1, S.orderContinuationAdvice matrix prior,
          S.selectorContinuationActiveOnTape t i data tape.1 tape.2 X))) ≤
      (((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum : ℝ) * δ := by
    let boundedFinish := fun tape quad => (S.orderContinuationCircuitLaw (n := n) t).map fun R =>
      evalCircuit R (S.orderContinuationSource t (X.1, S.orderContinuationAdvice matrix prior,
        S.selectorContinuationActiveOnTape t i data tape quad X))
    have hMid : mid₂ = tapeLaw.bind (fun tape => qLaw.bind fun quad =>
        finish (S.selectorContinuationActiveOnTape t i data tape quad X)) := by
      unfold mid₂ boundedQuad
      apply congrArg tapeLaw.bind
      funext tape
      rw [PMF.bind_map]
      rfl
    have hEnd : ((S.selectorContinuationTapeLaw t).bind fun tape => boundedFinish tape.1 tape.2) =
        tapeLaw.bind (fun tape => qLaw.bind (boundedFinish tape)) := by
      simp only [selectorContinuationTapeLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rfl
    change dist mid₂ ((S.selectorContinuationTapeLaw t).bind fun tape => boundedFinish tape.1 tape.2) ≤ _
    rw [hMid, hEnd]
    refine bind_dist_le_const tapeLaw _ _ _ fun tape _ => ?_
    refine bind_dist_le_const qLaw _ _ _ fun quad _ => ?_
    let activeResult := S.selectorContinuationActiveOnTape t i data tape quad X
    have h := S.orderContinuationCircuitLaw_dist (n := n) valid shape t
      (X.1, S.orderContinuationAdvice matrix prior, activeResult) good
    rw [S.orderContinuationMatrix_advice, S.orderContinuationPrior_advice] at h
    exact h
  refine (add_le_add hPlace ((dist_triangle _ mid₂ _).trans (add_le_add hQuad hSuffix))).trans_eq ?_
  simp only [selectorContinuationDraws, Nat.cast_add, δ, add_mul]
  ring

end Obfuscation.FE1.SetupPlan

end
