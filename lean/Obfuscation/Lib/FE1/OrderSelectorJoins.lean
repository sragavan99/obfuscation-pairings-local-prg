module

public import Obfuscation.Defs.FE1.OrderLaws
import CslibFrontier.Probability.PMF.Bind

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Bind` (`bind_congr_on_support`),
and Mathlib's `PMF.bind_const` and `PMF.mem_support_map_iff`.

Checks the link from uniform selector placement to the initial reshare phase in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}
  (H : OrderHonestState S)

theorem selectorColumns_all_placed (old t : Fin C.levels) :
    H.selectorColumns old t (S.plan.instructions.incoming t).length .repaired =
      H.resharedColumns old t 0 := by
  unfold selectorColumns resharedColumns
  dsimp only
  congr 1
  congr 1
  funext i
  simp only [i.isLt, ↓reduceIte, selectorOrderPowers, selectorResharedPowers,
    Nat.zero_sub, Nat.not_lt_zero, PMF.bind_const]

end Obfuscation.FE1.OrderHonestState

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o width : ℕ}
  (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
  (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)

theorem prepareSetupFromPublic_plan_groups (wirings : C.CompiledWirings I)
    (descriptions : C.LevelDescriptions I) (S : SetupPlan C I o)
    (hsetup : prepareSetupFromPublic C I o f hasRoot wirings descriptions = some S) :
    S.plan = publicPlan C I (C.rows I wirings) hasRoot ∧ S.groups = descriptions := by
  unfold prepareSetupFromPublic at hsetup
  cases hlayout : selectedLayout (C.gridLog I) f.val with
  | none => simp [hlayout] at hsetup
  | some layout =>
    simp only [hlayout, bind, Option.bind_some] at hsetup
    cases hsharing : sharingForLayout (ellP := C.scalarTapeWidth I) (W := C.groupW I)
      (h := C.sharingIndex I) (C.formulaBound I) layout with
    | none => simp [hsharing] at hsetup
    | some sharing =>
      simp only [hsharing, Option.bind_some, pure, Option.some.injEq] at hsetup
      subst S
      exact ⟨rfl, rfl⟩

theorem orderSetupGivenIndices_plan (wirings : C.CompiledWirings I)
    (hwirings : C.wiringsFromIndices I indices = some wirings)
    (S : SetupPlan C I o) (hS : some S ∈ (orderSetupGivenIndices f hasRoot indices).support) :
    S.plan = publicPlan C I (C.rows I wirings) hasRoot := by
  unfold orderSetupGivenIndices at hS
  obtain ⟨descriptions, _, hsetup⟩ := (PMF.mem_support_map_iff _ _ _).mp hS
  simp only [hwirings, Option.bind_some] at hsetup
  exact (prepareSetupFromPublic_plan_groups f hasRoot wirings descriptions S hsetup).1

theorem orderSelectorViewGiven_all_placed (t old : Fin C.levels)
    (hprev : InstructionList.previousLevel t = some old)
    (wirings : C.CompiledWirings I)
    (hwirings : C.wiringsFromIndices I indices = some wirings) :
    orderSelectorViewGiven (n := width) f x hasRoot indices t
        ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).length .repaired =
      orderReshareViewGiven f x hasRoot indices t 0 := by
  unfold orderSelectorViewGiven orderReshareViewGiven orderWithHonestState
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro ready hready
  cases ready with
  | none => exact (Option.elim_none _ _).trans (Option.elim_none _ _).symm
  | some S =>
    simp only [Option.elim_some, hprev]
    rw [← orderSetupGivenIndices_plan f hasRoot indices wirings hwirings S hready]
    simp only [OrderHonestState.selectorColumns_all_placed]

end Obfuscation.FE1

end
