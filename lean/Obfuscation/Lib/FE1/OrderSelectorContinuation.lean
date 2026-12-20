module

public import Obfuscation.Lib.FE1.OrderPrefixComplete
public import Obfuscation.Lib.FE1.SelectorContinuationDistance
public import Obfuscation.Lib.FE1.OrderSelectorAuxiliary

/-!
Checks that the native continuation after the active selector uses the
same public column order and that its prepared inputs depend only on the
previous groups.
Outside Lean: Mathlib's `PMF.bind_bind`, `PMF.bind_map`,
`PMF.bind_comm` and `PMF.pure_bind`, and Lean's list splitting equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ} {S : SetupPlan C I o}

namespace SelectorHonestAdvice

private def withSums {F : def_pairing} {κ width : ℕ} {node : SelectionInstructions}
    (advice : SelectorHonestAdvice F κ width node) (sums : node.Omission → Fin (node.digitBase ^ 2)) :
    SelectorData F κ node.matchingCap (Fin node.grids) (Fin node.matchings) Unit :=
  ⟨advice.old, (), sums, advice.base, advice.row, (advice.words.toCoins advice.old advice.old).masks⟩

end SelectorHonestAdvice

namespace OrderHonestState

variable (H : OrderHonestState S)

private def selectorDataSums (old : Fin C.levels) (node : SelectionInstructions) :
    node.Omission → Fin (node.digitBase ^ 2) :=
  fun pair =>
    let pick :=  fun (sums : Fin (S.plan.secondWidth old) → ℤ) => if h : node.position pair.1 pair.2 < S.plan.secondWidth old
      then (sums ⟨node.position pair.1 pair.2, h⟩).toNat else 0
    ⟨pick (H.privateSums old) % node.digitBase ^ 2, Nat.mod_lt _ (pow_pos (pow_pos (by decide) _) _)⟩

private theorem selectorData_from_advice (old t : Fin C.levels) (node : SelectionInstructions) :
    H.selectorData old t node = (H.selectorHonestAdvice old t node).withSums (H.selectorDataSums old node) := rfl

theorem selectorData_congr_across_groups {groups : C.LevelDescriptions I}
    (K : OrderHonestState (S.suffixWithGroups groups)) (old t : Fin C.levels)
    (descs : ∀ k : Fin C.levels, k ≤ old → S.groups k = groups k)
    (tail : H.setupTail = K.setupTail) (tape : H.encryption.tape = K.encryption.tape)
    (seeds : H.encryption.seeds = K.encryption.seeds)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (node : SelectionInstructions) :
    H.selectorData old t node = K.selectorData old t node := by
  rw [H.selectorData_from_advice, K.selectorData_from_advice]
  have hSums := H.privateSums_congr_across_groups K old.val old le_rfl seeds hPlan descs
    (fun _ _ node _ => congrArg (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) tape)
  have hAdvice : H.selectorHonestAdvice old t node = K.selectorHonestAdvice old t node := by
    rw [H.selectorHonestAdvice_onRaw, K.selectorHonestAdvice_onRaw, tail, tape]
    change S.orderHonestAdviceAt old (S.groups old) K.setupTail K.encryption.tape node =
      S.orderHonestAdviceAt old (groups old) K.setupTail K.encryption.tape node
    rw [descs old le_rfl]
  rw [hAdvice]
  apply congrArg ((K.selectorHonestAdvice old t node).withSums)
  funext pair
  apply Fin.ext
  unfold selectorDataSums
  dsimp only
  rw [hSums]
  rfl

def selectorContinuationAdvice (old t : Fin C.levels) : S.SelectorContinuationAdvice t :=
  fun j =>
    let node := S.SelectorContinuationNode t j
    ⟨H.selectorData old t node,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape⟩

theorem selectorContinuationAdvice_congr_across_groups {groups : C.LevelDescriptions I}
    (K : OrderHonestState (S.suffixWithGroups groups)) (old t : Fin C.levels)
    (descs : ∀ k : Fin C.levels, k ≤ old → S.groups k = groups k)
    (tail : H.setupTail = K.setupTail) (tape : H.encryption.tape = K.encryption.tape)
    (seeds : H.encryption.seeds = K.encryption.seeds)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) :
    H.selectorContinuationAdvice old t = K.selectorContinuationAdvice old t := by
  funext j
  let node := S.SelectorContinuationNode t j
  exact congrArg₂ (SelectorOtherNodeAdvice.mk (node := node))
    (H.selectorData_congr_across_groups K old t descs tail tape seeds hPlan node)
    (congrArg (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) tape)

private theorem atIndexMapM {α β : Type} (xs : List α) (i : Fin xs.length) (sample : α → PMF β) :
    (xs.mapM sample) = (sample (xs.get i)).bind (fun active =>
      ((xs.take i.val).mapM sample).bind fun before =>
        ((xs.drop (i.val + 1)).mapM sample).map fun after => before ++ active :: after) := by
  conv_lhs => rw [← List.take_append_drop i.val xs, List.drop_eq_getElem_cons i.isLt, List.mapM_append, List.mapM_cons]
  simp only [bind, pure, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm ((xs.take i.val).mapM sample) (sample (xs.get i))
    (fun before active => ((xs.drop (i.val + 1)).mapM sample).map (fun after => before ++ active :: after))

private theorem mapM_congr_mem {α β : Type} (xs : List α) (f g : α → PMF β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Move the active selector draw outside the surrounding node laws. -/
private theorem selectorColumns_eq_continuation (old t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) (phase : SelectorOrderPhase) :
    H.selectorColumns old t i.val phase =
      (selectorOrderPowers (S.SelectorContinuationNode t i) (S.groups t)
        (H.selectorData old t (S.SelectorContinuationNode t i)) phase).bind fun powers =>
      selectorContinuationColumnsExact i (H.selectorContinuationAdvice old t) ⟨S.groups t, powers⟩ := by
  let nodes := S.plan.instructions.incoming t
  let nums := List.finRange nodes.length
  let pos : Fin nums.length := Fin.cast List.length_finRange.symm i
  let exactLaw (powers : (S.SelectorContinuationNode t i).PowerArray (S.groups t)) (j : Fin nodes.length) := (selectorSurroundingPowerExact i
    (H.selectorContinuationAdvice old t) ⟨S.groups t, powers⟩ j).map (nodes.get j).columnPowers
  let honestLaw (j : Fin nodes.length) :=
    let node := nodes.get j
    let data := H.selectorData old t node
    let out := if j.val < i.val then selectorOrderPowers node (S.groups t) data .placed
      else if j.val = i.val then selectorOrderPowers node (S.groups t) data phase
      else PMF.pure (selectorPowersOnTape (S.groups t) data (H.selectorTape old t node))
    out.map node.columnPowers
  have lookup : nums.get pos = i := by
    rw [List.get_finRange]
    exact Fin.ext rfl
  have off (powers : (S.SelectorContinuationNode t i).PowerArray (S.groups t)) (j : Fin nodes.length) (h : j ≠ i) : exactLaw powers j = honestLaw j := by
    have hj : j.val ≠ i.val := fun eq => h (Fin.ext eq)
    simp only [exactLaw, honestLaw, selectorSurroundingPowerExact, h, dite_false, hj, ite_false]
    by_cases hj' : j.val < i.val
    · have hp : j < i := hj'
      simp only [hj', hp, ite_true, selectorOrderPowers, selectorContinuationAdvice]
      rfl
    · have hn : ¬ j < i := hj'
      simp only [hj', hn, ite_false, selectorContinuationAdvice, selectorTape]
      rfl
  have before (powers) : (nums.take i.val).mapM (exactLaw powers) = (nums.take i.val).mapM honestLaw := by
    apply mapM_congr_mem
    intro j hj
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hj
    have h := (Nat.lt_min.mp (by simpa only [List.length_take] using hl)).1
    rw [List.getElem_take, List.getElem_finRange]
    exact off powers _ (fun eq => (Nat.ne_of_lt h) (congrArg Fin.val eq))
  have after (powers) : (nums.drop (i.val + 1)).mapM (exactLaw powers) = (nums.drop (i.val + 1)).mapM honestLaw := by
    apply mapM_congr_mem
    intro j hj
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_drop, List.getElem_finRange]
    exact off powers _ (fun eq => by have he := congrArg Fin.val eq; dsimp at he; omega)
  change ((nums.mapM honestLaw).map List.flatten) = _
  rw [atIndexMapM nums pos honestLaw, lookup]
  simp only [pos, Fin.val_cast, honestLaw, Nat.lt_irrefl, ite_false, ite_true, PMF.map_bind, PMF.bind_map,
    Function.comp_def]
  apply congrArg (selectorOrderPowers (S.SelectorContinuationNode t i) (S.groups t)
    (H.selectorData old t (S.SelectorContinuationNode t i)) phase).bind
  funext powers
  change _ = (nums.mapM (exactLaw powers)).map List.flatten
  rw [atIndexMapM nums pos (exactLaw powers), lookup]
  simp only [pos, Fin.val_cast]
  rw [before, after]
  simp only [exactLaw, selectorSurroundingPowerExact, dite_true, PMF.pure_map, PMF.pure_bind, PMF.map_bind]
  rfl

theorem selectorFinish_eq_continuation {old t : Fin C.levels}
    (i : Fin (S.plan.instructions.incoming t).length) (phase : SelectorOrderPhase) :
    H.finishOrderSelection (n := n) t (H.selectorColumns old t i.val phase) =
      (selectorOrderPowers (S.SelectorContinuationNode t i) (S.groups t)
        (H.selectorData old t (S.SelectorContinuationNode t i)) phase).bind fun powers =>
      S.selectorContinuationExact t i (H.selectorContinuationAdvice old t) H.completeLevel H.encryption.powerB
        ⟨S.groups t, powers⟩ := by
  unfold OrderHonestState.finishOrderSelection SetupPlan.selectorContinuationExact
  rw [H.selectorColumns_eq_continuation old t i, PMF.bind_bind]
  apply congrArg (selectorOrderPowers (S.SelectorContinuationNode t i) (S.groups t)
    (H.selectorData old t (S.SelectorContinuationNode t i)) phase).bind
  funext powers
  apply congrArg (selectorContinuationColumnsExact i (H.selectorContinuationAdvice old t) ⟨S.groups t, powers⟩).bind
  funext columns
  apply congrArg (quadOrderFromPowers (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t)
    (fun j => columns[j.val]?.getD 0)).bind
  funext active
  rw [← S.orderContinuation_eq_finishOrderLevel H t]
  let run (groups : C.LevelDescriptions I) :=
    (S.suffixWithGroups groups).orderContinuation (n := n) t H.completeLevel H.encryption.powerB active
  exact congrArg run (S.orderContinuationGroups_self t).symm

end OrderHonestState
end Obfuscation.FE1

end
