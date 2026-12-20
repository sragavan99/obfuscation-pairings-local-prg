module

public import Obfuscation.Lib.FE1.InstructionOffsets
public import Obfuscation.Lib.FE1.InstructionOmissions
public import Obfuscation.Lib.FE1.SelectorOrderLaw
public import Obfuscation.Defs.FE1.OrderLaws

/-!
Outside Lean: Mathlib's `Equiv.ofBijective` and Lean's
`List.getElem?_append`, `List.find?_eq_some_iff_getElem`, and `List.length_flatMap`.

Checks the correspondence between the compiled selector segments and their
public forest nodes in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

theorem previousLevel_some {k : ℕ} {old t : Fin k}
    (h : InstructionList.previousLevel t = some old) : old.val + 1 = t.val := by
  unfold InstructionList.previousLevel at h
  split at h
  · have hval := congrArg Fin.val (Option.some.inj h)
    dsimp only at hval
    omega
  · cases h

theorem list_find_unique_on {A : Type} (l : List A) (p : A → Bool) (x : A)
    (hx : x ∈ l) (hp : ∀ y ∈ l, p y = true ↔ y = x) : l.find? p = some x := by
  have hs : (l.find? p).isSome := List.find?_isSome.mpr ⟨x, hx, (hp x hx).mpr rfl⟩
  cases h : l.find? p with
  | none => simp [h] at hs
  | some y => rw [(hp y (List.mem_of_find?_eq_some h)).mp (List.find?_some h)]

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

@[expose] def selectionGridEquiv (node : D.SelectionNode) :
    Fin (D.grids node).length ≃
      SelectorNodeGrid D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape :=
  Equiv.ofBijective (D.grids node).get
    ⟨(selectorNodeGridOrder_nodup ..).injective_get,
      fun x => List.mem_iff_get.mp (selectorNodeGridOrder_mem _ _ _ _ x)⟩

@[expose] def selectionMatchingEquiv (node : D.SelectionNode) :
    Fin (D.matchings node).length ≃ SelectorNodeMatching M D.schedule node.2 :=
  Equiv.ofBijective (D.matchings node).get
    ⟨(selectorNodeMatchingOrder_nodup ..).injective_get,
      fun x => List.mem_iff_get.mp (selectorNodeMatchingOrder_mem _ _ _ x)⟩

theorem selectionGridEquiv_val (node : D.SelectionNode) (i : Fin (D.grids node).length) :
    D.selectionGridEquiv node i = (D.grids node).get i := rfl

theorem selectionMatchingEquiv_val (node : D.SelectionNode) (i : Fin (D.matchings node).length) :
    D.selectionMatchingEquiv node i = (D.matchings node).get i := rfl

theorem selectionNode_find {t : ℕ} {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t) :
    ((D.selectionNodes t).find? fun p => p.1.val == node.1.val) = some node := by
  apply list_find_unique_on _ _ _ hn
  intro p hp
  rw [beq_iff_eq]
  constructor
  · intro h
    exact List.inj_on_of_nodup_map (D.selectionNodes_nodup_indices t) hp hn (Fin.ext h)
  · rintro rfl
    rfl

end DescentPlan

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

theorem planSelector_node {old : Fin C.levels} {ins : SelectionInstructions}
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hi : ins ∈ (S.plan.instructions.levels old).selectors) :
    ∃ node ∈ S.plan.descent.selectionNodes old.val, ∃ offsets : ℕ × ℕ × ℕ × ℕ,
      ins = S.plan.descent.nodeInstructions old.val node offsets := by
  revert hi
  rw [hPlan]
  intro hi
  let P := publicPlan C I (C.rows I S.wirings) S.hk
  let D := P.descent
  let start := (P.instructions.levels old).rowStart + 6 * C.scalarTapeWidth I
  exact D.selectorInstructions_mem C.pairing (C.groupIndex I) (C.scalarTapeWidth I) old.val start ins hi

end OrderHonestState

theorem selectorBlock_get {A B : Type} (l : List A) (f : A → List B)
    (i : Fin l.length) (j : ℕ) (hj : j < (f (l.get i)).length) :
    (l.flatMap f)[((l.take i.val).map fun a => (f a).length).sum + j]? =
      (f (l.get i))[j]? := by
  have hsplit : l.take i.val ++ l.get i :: l.drop (i.val + 1) = l := by
    rw [List.get_eq_getElem, List.getElem_cons_drop i.isLt, List.take_append_drop]
  rw [← congrArg (List.flatMap f) hsplit]
  simp only [List.flatMap_append, List.flatMap_cons]
  rw [List.getElem?_append_right, List.length_flatMap, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]
  rw [List.length_flatMap]
  exact Nat.le_add_right _ _

theorem selectorBlock_exists {A B : Type} (l : List A) (f : A → List B)
    (j : ℕ) (hj : j < (l.flatMap f).length) :
    ∃ i : Fin l.length, let start := ((l.take i.val).map fun a => (f a).length).sum
      start ≤ j ∧ j < start + (f (l.get i)).length := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
      rw [List.flatMap_cons, List.length_append] at hj
      by_cases h : j < (f a).length
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le j, by simpa using h⟩
      · obtain ⟨i, iLo, iHi⟩ := ih (j - (f a).length) (by omega)
        refine ⟨i.succ, ?_, ?_⟩
        · simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        · simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
          change j < (f a).length + ((l.take i.val).map fun a => (f a).length).sum + (f (l.get i)).length
          omega

theorem selectorBlock_before {A : Type} (l : List A) (len : A → ℕ)
    (i j : Fin l.length) (hji : j.val < i.val) :
    ((l.take j.val).map len).sum + len (l.get j) ≤ ((l.take i.val).map len).sum := by
  let zs := l.take i.val
  have hlen : zs.length = i.val := by simp [zs]
  let j' : Fin zs.length := ⟨j.val, hlen.symm ▸ hji⟩
  have hs := List.sum_take_add_sum_drop (zs.map len) j'.val
  have hd : (zs.map len).drop j'.val = len (l.get j) :: ((zs.map len).drop (j'.val + 1)) := by
    rw [List.drop_eq_getElem_cons (by simpa [j', hlen] using hji)]
    congr 1
    simp [j', zs, List.get_eq_getElem]
  rw [hd, List.sum_cons, ← List.map_take, List.take_take, Nat.min_eq_left hji.le] at hs
  change ((l.take j.val).map len).sum + (len (l.get j) + _) =
    ((l.take i.val).map len).sum at hs
  omega

end Obfuscation.FE1

end
