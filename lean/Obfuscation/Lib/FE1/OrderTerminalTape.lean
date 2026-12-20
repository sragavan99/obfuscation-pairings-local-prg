module

public import Obfuscation.Lib.FE1.OrderRootTape
public import Obfuscation.Lib.FE1.OrderSuffixTape

/-!
Checks the composed root and suffix sampler, the fair tape fixed before receipt
of the powers, and the sum of all field-slot approximation charges.
Outside Lean: Mathlib's `PMF.bind_bind`, `PMF.bind_map` and `PMF.bind_pure_comp`,
cslib-frontier's `PMF.dist_bind_le`, and Lean's monadic list-fold equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

abbrev orderLaterLevels (_ : SetupPlan C I o) : List (Fin C.levels) := (List.finRange C.levels).drop 1

abbrev orderTerminalTape :=
  S.rootQuadTape × OrderSuffixTapes S.plan S.orderLaterLevels

def orderTerminalTapeLaw : PMF S.orderTerminalTape :=
  S.orderRootTapeLaw.bind fun root => (S.orderSuffixTapesLaw S.orderLaterLevels).map (Prod.mk root)

def orderTerminalDraws : ℕ :=
  S.orderRootDraws + (S.orderLaterLevels.map S.orderSuffixLevelDraws).sum

/-- Process the powers with the same fair tape law at every input. -/
def orderTerminalOnTape (powers : RootPowerView C I (S.groups S.rootLevel))
    (tape : S.orderTerminalTape) : def_bits n :=
  let matrix := encodeGroupMatrix C.pairing (C.groupIndex I) .two (S.groups S.rootLevel) powers.matrixPower
  let start := (S.orderRootOnTape powers tape.1).map S.orderStartWords
  S.packOrderView matrix (S.orderSuffixOnTapes S.orderLaterLevels tape.2 start)

private theorem suffix_fold_abort (levels : List (Fin C.levels)) :
    levels.foldlM (m := PMF) S.orderSuffixStep (none : S.suffixState) = PMF.pure none := by
  induction levels with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldlM_cons]
    change (PMF.pure none).bind _ = _
    rw [PMF.pure_bind, ih]

theorem orderTerminalFromPowers_eq_rootBind (powers : RootPowerView C I (S.groups S.rootLevel)) :
    S.orderTerminalFromPowers (n := n) powers =
      (S.orderRootExact powers).bind fun result =>
        (S.orderLaterLevels.foldlM (m := PMF) S.orderSuffixStep (result.map S.orderStartWords)).bind
          (fun state => PMF.pure (S.packOrderView
            (encodeGroupMatrix C.pairing (C.groupIndex I) .two (S.groups S.rootLevel) powers.matrixPower) state)) := by
  unfold orderTerminalFromPowers
  rw [← PMF.bind_pure_comp, S.plan.simulateOrderFromRoot_eq_bind, PMF.bind_bind]
  apply congrArg ((S.orderRootExact powers).bind)
  funext result
  cases result with
  | none => rw [show Option.map S.orderStartWords none = none from rfl, S.suffix_fold_abort]; rfl
  | some word =>
    simp only [Option.map_some, orderStartWords, rootLevel]
    rw [S.simulateOrderSuffix_eq_fold]
    rfl

/-- The root charge and the sum of the later level charges pay for all bounded field draws. -/
theorem orderTerminalOnTape_bounded_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (groupsGood : ∀ t, S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support)
    (powers : RootPowerView C I (S.groups S.rootLevel)) :
    dist (S.orderTerminalFromPowers (n := n) powers) (S.orderTerminalTapeLaw.map (S.orderTerminalOnTape powers)) ≤
      (S.orderTerminalDraws : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  let matrix := encodeGroupMatrix C.pairing (C.groupIndex I) .two (S.groups S.rootLevel) powers.matrixPower
  let finish := fun state => PMF.pure (S.packOrderView (n := n) matrix state)
  let finishSuffix := fun (res : Option (S.plan.CompleteLevelWord S.rootLevel)) =>
    (S.orderLaterLevels.foldlM (m := PMF) S.orderSuffixStep (res.map S.orderStartWords)).bind finish
  let mid := S.orderRootTapeLaw.bind fun tape => finishSuffix (S.orderRootOnTape powers tape)
  have hExact : S.orderTerminalFromPowers (n := n) powers = (S.orderRootExact powers).bind finishSuffix :=
    S.orderTerminalFromPowers_eq_rootBind powers
  have hBounded : S.orderTerminalTapeLaw.map (S.orderTerminalOnTape (n := n) powers) =
      S.orderRootTapeLaw.bind fun root =>
        (S.orderSuffixTapesLaw S.orderLaterLevels).bind fun suffix =>
          finish (S.orderSuffixOnTapes S.orderLaterLevels suffix
            ((S.orderRootOnTape powers root).map S.orderStartWords)) := by
    simp only [orderTerminalTapeLaw, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, orderTerminalOnTape, matrix, finish]
  rw [hExact, hBounded, orderTerminalDraws, Nat.cast_add, add_mul]
  refine (dist_triangle _ mid _).trans (add_le_add ?_ ?_)
  · exact S.orderRootOnTape_bounded_dist valid shape (groupsGood S.rootLevel) powers finishSuffix
  · apply bind_dist_le_const
    intro root _
    exact S.orderSuffixOnTapes_bounded_dist valid shape groupsGood S.orderLaterLevels
      ((S.orderRootOnTape powers root).map S.orderStartWords) finish

end SetupPlan

end Obfuscation.FE1

end
