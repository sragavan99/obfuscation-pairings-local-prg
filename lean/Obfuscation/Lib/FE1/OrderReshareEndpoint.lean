module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderSuffixLaw
import Mathlib.Data.List.OfFn

/-!
Outside Lean: Lean's `List.take_append_drop`, `List.take_succ_eq_append_getElem`,
`List.mapM_map` and `Function.update` equations, Mathlib's `List.ofFn_get` and
`finProdFinEquiv_apply_val`, and Mathlib's `PMF.map_bind` and `PMF.map_comp`.

Checks that fully resharing a level gives the suffix simulator initialized
with the complete ciphertext of its predecessor, in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

private theorem SelectionInstructions.omissionOrdinal_lt (S : SelectionInstructions)
    (pair : S.Omission) : S.omissionOrdinal pair < S.triples := by
  have hv := (finProdFinEquiv pair).isLt
  rw [finProdFinEquiv_apply_val] at hv
  simpa [SelectionInstructions.omissionOrdinal, SelectionInstructions.triples, Nat.add_comm, Nat.mul_comm]
    using hv

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o n : ℕ}
    {S : SetupPlan C I o} (H : OrderHonestState S)

theorem resharedColumns_saturated (old t : Fin C.levels) :
    H.resharedColumns old t ((S.plan.instructions.incoming t).map SelectionInstructions.triples).sum =
      selectorLevelFromOmissions (u := S.plan.firstWidth old) (S.groups old) (S.groups t)
        (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext
        (S.plan.instructions.incoming t) := by
  unfold resharedColumns selectorLevelFromOmissions
  dsimp only
  apply congrArg (PMF.map List.flatten)
  let nodes := S.plan.instructions.incoming t
  let ct := (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext
  let simulate := fun node : SelectionInstructions =>
    (selectorResharedPowers node (S.groups old) (S.groups t) node.triples (fun _ _ => false)
      (node.encodedOmissions (u := S.plan.firstWidth old) (S.groups old) ct)).map node.columnPowers
  have allNodes : (List.finRange nodes.length).map nodes.get = nodes := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  change _ = nodes.mapM simulate
  rw [← allNodes, List.mapM_map]
  apply congrArg (fun process => (List.finRange nodes.length).mapM process)
  funext i
  let node := nodes.get i
  let passed := ((nodes.take i.val).map SelectionInstructions.triples).sum
  let total := (nodes.map SelectionInstructions.triples).sum
  have hle : node.triples ≤ total - passed := by
    have split := congrArg (fun l : List SelectionInstructions => (l.map SelectionInstructions.triples).sum)
      (List.take_append_drop (i.val + 1) nodes)
    rw [List.take_succ_eq_append_getElem i.isLt] at split
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] at split
    change passed + node.triples + _ = total at split
    omega
  change (selectorResharedPowers node (S.groups old) (S.groups t) (total - passed)
      (H.selectorData old t node).correctPayloads _).map node.columnPowers = simulate node
  unfold simulate selectorResharedPowers
  congr 1
  congr 1
  funext coins
  have used (pair : node.Omission) : node.omissionOrdinal pair < total - passed :=
    (node.omissionOrdinal_lt pair).trans_le hle
  simp only [used, node.omissionOrdinal_lt, ↓reduceIte]
  rfl

theorem finishOrderSelection_saturated (old t : Fin C.levels)
    (hprev : InstructionList.previousLevel t = some old) :
    H.finishOrderSelection (n := n) t
      (H.resharedColumns old t ((S.plan.instructions.incoming t).map SelectionInstructions.triples).sum) =
    H.finishOrderLevel old (some (H.completeLevel old)) := by
  classical
  rw [H.resharedColumns_saturated]
  unfold finishOrderSelection finishOrderLevel
  dsimp only
  rw [Function.update_eq_self, InstructionList.previousLevel_succ hprev,
    S.plan.simulateOrderSuffix_step _ _ _ t old hprev]
  simp only [PMF.map_bind]
  congr 1
  funext powers
  congr 1
  funext result
  cases result with
  | none => simp [SetupPlan.packOrderView]
  | some word => rfl

end OrderHonestState

end Obfuscation.FE1

end
