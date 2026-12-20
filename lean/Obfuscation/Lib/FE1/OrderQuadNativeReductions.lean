module

public import Obfuscation.Lib.FE1.OrderQuadNativeComparison
public import Obfuscation.Lib.FE1.OrderQuadNativeAux
public import Obfuscation.Lib.FE1.OrderQuadFairState

/-!
Outside Lean: Mathlib's `PMF.bind` and Lean's dependent substitution.
Checks that the native quadratic auxiliary payload and exact continuation read
out the honest state on the same fair setup and encryption words. Assembles
the three bounded native quadratic comparisons at one uniform reserve.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

private theorem continuationPlan_eq_active (groups : C.LevelDescriptions I)
    (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) :
    (S.suffixWithGroups groups).orderContinuationPlan t d = (S.suffixWithGroups groups).withActiveGroup t d :=
  congrArg S.suffixWithGroups (S.orderContinuationGroups_eq_update groups t d)

set_option maxHeartbeats 1000000 in
private theorem nativeQuadOutput_readout (x : def_bits I.messageWidth) (valid : C.Valid)
    (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) (groups : C.LevelDescriptions I)
    (phase : QuadOrderPhase) (coin : S.OrderQuadFairCoins) :
    let A := S.suffixWithGroups groups
    let H := A.nativeQuadHonest t x (C.seedFits I valid) coin d
    let out := A.nativeQuadOutput t x (C.seedFits I valid) coin d
    (quadOrderGivenGroup out phase).bind (fun result =>
      (A.orderContinuationPlan t d).orderContinuation (n := n) t (A.orderContinuationPrior out.data)
        (A.orderContinuationMatrix out.data) result) =
      (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t) := by
  intro A H out
  let T := A.withActiveGroup t d
  let prior := nativeQuadPrior (A := T) H t
  let matrix := H.encryption.powerB
  have phaseEq : quadOrderGivenGroup out phase = quadOrderGivenGroup (H.quadData t) phase :=
    A.nativeQuadOutput_phase t x (C.seedFits I valid) coin d phase
  have payload : out.data = A.orderContinuationAdvice matrix prior := rfl
  have priorEq : A.orderContinuationPrior out.data = prior :=
    (congrArg A.orderContinuationPrior payload).trans (A.orderContinuationPrior_advice matrix prior)
  have matrixEq : A.orderContinuationMatrix out.data = matrix :=
    (congrArg A.orderContinuationMatrix payload).trans (A.orderContinuationMatrix_advice matrix prior)
  rw [phaseEq, priorEq, matrixEq]
  apply congrArg (quadOrderGivenGroup (H.quadData t) phase).bind
  funext result
  calc
    _ = T.orderContinuation (n := n) t prior matrix result :=
      congrArg (fun descriptions : C.LevelDescriptions I =>
        (S.suffixWithGroups descriptions).orderContinuation (n := n) t prior matrix result)
        (S.orderContinuationGroups_eq_update groups t d)
    _ = T.orderContinuation t H.completeLevel matrix result :=
      T.orderContinuation_congr_before t prior H.completeLevel matrix result (fun _ hj => ite_eq_left hj)
    _ = H.finishOrderLevel t result := T.orderContinuation_eq_finishOrderLevel H t result

set_option maxHeartbeats 1000000 in
/-- An auxiliary output equal to the honest word gives the prescribed prefix approximation. -/
theorem nativeQuadPrefixApprox_of_output (x : def_bits I.messageWidth) (valid : C.Valid) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (t : Fin C.levels)
    (aux : S.OrderQuadAuxAdvice t (S.nativeQuadAuxSize t) S.OrderQuadFairCoins)
    (hOut : ∀ d groups coin, aux.output d (groups, coin) =
      (S.suffixWithGroups groups).nativeQuadOutput t x (C.seedFits I valid) coin d) :
    S.QuadPrefixApprox x t (PMF.uniformOfFintype S.OrderQuadFairCoins) aux n := by
  intro phase d hd groups hg
  let T := (S.suffixWithGroups groups).withActiveGroup t d
  have hT : (S.suffixWithGroups groups).orderContinuationPlan t d = T :=
    S.continuationPlan_eq_active groups t d
  have good : ∀ j, T.groups j ∈ (C.pairing.setup (C.groupIndex I)).support := by
    simpa only [hT] using S.orderContinuationPlan_support hg t hd
  have hView : S.orderQuadAdviceExactView (n := n) t aux
      (PMF.uniformOfFintype S.OrderQuadFairCoins) d groups phase =
      (PMF.uniformOfFintype T.OrderQuadFairCoins).bind fun coin =>
        let H := T.honestStateOnFairDraws x (C.seedFits I valid) coin
        (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t) := by
    unfold orderQuadAdviceExactView
    dsimp only
    apply congrArg (PMF.uniformOfFintype S.OrderQuadFairCoins).bind
    funext coin
    rw [hOut]
    exact S.nativeQuadOutput_readout (n := n) x valid t d groups phase coin
  rw [hT, hView]
  exact T.orderQuadState_fair_dist x valid shape hPlan good t phase

end Obfuscation.FE1.SetupPlan

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- Add the independent advice descriptions to the fair prefix tape. -/
def nativeQuadGroupedAux (x : def_bits I.messageWidth) (valid : C.Valid)
    (correct : S.plan.InstructionsCorrect) (t : Fin C.levels) :
    S.OrderQuadAuxAdvice t (S.nativeQuadAuxSize t) S.OrderQuadFairCoins where
  output d advice := ((S.suffixWithGroups advice.1).nativeQuadAux t x (C.seedFits I valid) correct).output d advice.2
  circuit advice := ((S.suffixWithGroups advice.1).nativeQuadAux t x (C.seedFits I valid) correct).circuit advice.2
  correct d hd advice := ((S.suffixWithGroups advice.1).nativeQuadAux t x (C.seedFits I valid) correct).correct d hd advice.2
  size_le advice := ((S.suffixWithGroups advice.1).nativeQuadAux t x (C.seedFits I valid) correct).size_le advice.2

end SetupPlan

set_option maxHeartbeats 1000000 in
/-- The entire native quadratic subchain has one fixed reduction reserve. -/
theorem exists_nativeQuadraticReductions (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, NativeQuadraticReductions C valid viewWidth reserve := by
  apply exists_nativeQuadraticReductions_of_prefix C valid viewWidth
  intro I shape o S hPlan correct x t
  exact ⟨S.OrderQuadFairCoins, PMF.uniformOfFintype _, S.nativeQuadGroupedAux x valid correct t,
    S.nativeQuadPrefixApprox_of_output x valid shape hPlan t _ (fun _ _ _ => rfl)⟩

end Obfuscation.FE1

end
