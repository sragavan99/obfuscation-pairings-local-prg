module

public import Obfuscation.Lib.FE1.OrderSelectorNativeComparison
import Obfuscation.Lib.FE1.OrderSelectorFairState

/-!
Checks the complete native selector comparison using canonical tapes and
one polynomial reserve for every receiving level and node.
Outside Lean: Mathlib's PMF bind congruence.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

theorem nativeSelectorPrefixApprox (x : def_bits I.messageWidth) (valid : C.Valid) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect)
    (old t : Fin C.levels) (prev : InstructionList.previousLevel t = some old)
    (i : Fin (S.plan.instructions.incoming t).length) :
    S.SelectorPrefixApprox x (C.seedFits I valid) old t i n := by
  intro j d hd groups hg
  let T := (S.suffixWithGroups groups).orderContinuationPlan t d
  let fit := C.seedFits I valid
  have hEq : ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun tape =>
        S.orderSelectorExactAdvice (n := n) x fit old t i (groups, tape) d (.rows j)) =
      ((PMF.uniformOfFintype T.OrderQuadFairCoins).bind fun tape =>
        let H := T.honestStateOnFairDraws x fit tape
        H.finishOrderSelection t (H.selectorColumns old t i.val (.rows j))) := by
    apply congrArg (PMF.uniformOfFintype S.OrderQuadFairCoins).bind
    funext coin
    exact (S.orderSelectorExactAdvice_eq x fit hPlan correct old t prev i (groups, coin) d (.rows j)).symm
  dsimp only
  rw [hEq]
  exact T.orderSelectorState_fair_dist x valid shape hPlan (S.orderContinuationPlan_support hg t hd)
    prev i.val (.rows j)

end SetupPlan

/-- The native selector subchain is covered by a reduction reserve fixed before the input instance. -/
theorem exists_nativeSelectorReductions (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, NativeSelectorReductions C valid viewWidth reserve := by
  apply exists_nativeSelectorReductions_of_prefix C valid viewWidth
  intro I shape o S hPlan correct x old t prev i
  exact S.nativeSelectorPrefixApprox x valid shape hPlan correct old t prev i

end Obfuscation.FE1

end
