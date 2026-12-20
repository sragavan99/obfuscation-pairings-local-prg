module

public import Obfuscation.Defs.FE1.OrderLaws

/-!
Outside Lean: Lean's `List.drop_eq_getElem_cons`, `List.getElem_finRange`,
`List.foldlM_cons`, and `Function.update` equations, and Mathlib's
`PMF.bind_bind`, `PMF.bind_map` and `PMF.pure_bind`.

Checks that suffix simulation advances by one level, that an abort
propagates, and that only the completed prefix influences the suffix.
-/

public noncomputable section

namespace Obfuscation.FE1

namespace InstructionList

theorem previousLevel_succ {k : ℕ} {t old : Fin k} (ht : previousLevel t = some old) :
    old.val + 1 = t.val := by
  unfold previousLevel at ht
  split at ht
  · rename_i hpos
    have hval : t.val - 1 = old.val := congrArg Fin.val (Option.some.inj ht)
    omega
  · cases ht

end InstructionList

namespace PublicPlan

open Cslib.Probability

variable {C : Configuration} {I : Instance} (P : PublicPlan C I)

private def runSuffixLevel (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (current : Option P.CompleteLevelWords) (t : Fin C.levels) :
    PMF (Option P.CompleteLevelWords) :=
  match current, InstructionList.previousLevel t with
  | some words, some old =>
      let ct := (P.splitCompleteLevel old (words old)).ciphertext
      (selectorLevelFromOmissions (u := P.firstWidth old) (v := P.secondWidth old)
        (descriptions old) (descriptions t) ct (P.instructions.incoming t)).bind fun powers =>
          (quadOrderFromPowers (P.orderForms rows data (descriptions t) t)
            (fun j => powers[j.val]?.getD 0)).map fun result =>
              Option.map (fun word => Function.update words t word) result
  | _, _ => PMF.pure none

private theorem runSuffix_abort (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (remaining : List (Fin C.levels)) :
    remaining.foldlM (m := PMF) (P.runSuffixLevel descriptions rows data) none = PMF.pure none := by
  induction remaining with
  | nil => rfl
  | cons t remaining ih =>
    rw [List.foldlM_cons]
    change (PMF.pure none).bind _ = _
    rwa [PMF.pure_bind]

private theorem simulateOrderSuffix_unfold (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (t : Fin C.levels) (words : P.CompleteLevelWords) :
    P.simulateOrderSuffix descriptions rows data t.val words =
      (P.runSuffixLevel descriptions rows data (some words) t).bind
        (fun ready => ((List.finRange C.levels).drop (t.val + 1)).foldlM
          (m := PMF) (P.runSuffixLevel descriptions rows data) ready) := by
  change ((List.finRange C.levels).drop t.val).foldlM
    (m := PMF) (P.runSuffixLevel descriptions rows data) (some words) = _
  have ht : t.val < (List.finRange C.levels).length := by simp
  rw [List.drop_eq_getElem_cons ht, List.getElem_finRange, List.foldlM_cons]
  rfl

theorem simulateOrderSuffix_step (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (t old : Fin C.levels)
    (hprev : InstructionList.previousLevel t = some old) (words : P.CompleteLevelWords) :
    P.simulateOrderSuffix descriptions rows data t.val words =
      (selectorLevelFromOmissions (u := P.firstWidth old) (v := P.secondWidth old)
        (descriptions old) (descriptions t) (P.splitCompleteLevel old (words old)).ciphertext
        (P.instructions.incoming t)).bind (fun powers =>
          (quadOrderFromPowers (P.orderForms rows data (descriptions t) t)
            (fun j => powers[j.val]?.getD 0)).bind (fun result =>
              result.elim (PMF.pure none) (fun word =>
                P.simulateOrderSuffix descriptions rows data (t.val + 1) (Function.update words t word)))) := by
  rw [P.simulateOrderSuffix_unfold]
  simp only [runSuffixLevel, hprev, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext powers
  congr 1
  funext result
  cases result with
  | none => exact P.runSuffix_abort descriptions rows data _
  | some word => rfl

theorem simulateOrderSuffix_congr (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (start : ℕ) (words other : P.CompleteLevelWords)
    (h : ∀ i : Fin C.levels, i.val < start → words i = other i) :
    P.simulateOrderSuffix descriptions rows data start words =
      P.simulateOrderSuffix descriptions rows data start other := by
  classical
  by_cases hs : start < C.levels
  · let t : Fin C.levels := ⟨start, hs⟩
    change P.simulateOrderSuffix descriptions rows data t.val words =
      P.simulateOrderSuffix descriptions rows data t.val other
    cases hp : InstructionList.previousLevel t with
    | none =>
      rw [P.simulateOrderSuffix_unfold, P.simulateOrderSuffix_unfold]
      simp only [runSuffixLevel, hp]
    | some old =>
      rw [P.simulateOrderSuffix_step descriptions rows data t old hp,
        P.simulateOrderSuffix_step descriptions rows data t old hp]
      have hold : old.val < start := by
        exact Nat.lt_of_succ_le (InstructionList.previousLevel_succ hp).le
      rw [h old hold]
      congr 1
      funext powers
      congr 1
      funext result
      cases result with
      | none => rfl
      | some word =>
        change _ = P.simulateOrderSuffix descriptions rows data (start + 1) (Function.update other t word)
        apply simulateOrderSuffix_congr descriptions rows data
        intro i hi
        change i.val < start + 1 at hi
        by_cases hit : i = t
        · subst i
          simp
        · simp only [Function.update_of_ne hit]
          have hn : i.val ≠ start := fun hval => hit (Fin.ext hval)
          exact h i (by omega)
  · exact congrArg (P.simulateOrderSuffix descriptions rows data start)
      (funext fun i => h i (i.isLt.trans_le (Nat.le_of_not_gt hs)))
termination_by C.levels - start
decreasing_by omega

end PublicPlan

end Obfuscation.FE1

end
