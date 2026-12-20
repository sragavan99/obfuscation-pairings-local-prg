module

public import Obfuscation.Lib.FE1.PublicWorkInstructionWord
import Obfuscation.Lib.FE1.InstructionCandidates
import Obfuscation.Lib.FE1.SelectorDigitsLaw
import Obfuscation.Lib.Bilinear.ForestDepthLaw
import Obfuscation.Lib.Bilinear.Floors

/-!
Checks the bounds on forest indices, weighted invocations, and the
coordinates of pointers used by the public-work instruction list.
Outside Lean: Lean's List.length_flatMap, List.length_filter_le,
List.mem_iff_get, and List.mem_flatMap.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

private theorem flatMap_length_le {A B : Type} (xs : List A) (f : A → List B)
    (cap : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ cap) :
    (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    rw [Nat.add_comm (xs.length * cap)]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem forestLayers_length_le {A : Type} (children : A → List A) (cap : ℕ)
    (h : ∀ x, (children x).length ≤ cap) (fuel : ℕ) (layer : List A) :
    (forestLayers children fuel layer).length ≤ layer.length * (cap + 1) ^ fuel := by
  induction fuel generalizing layer with
  | zero => simp [forestLayers]
  | succ fuel ih =>
    rw [forestLayers, List.length_append]
    have hChildren := flatMap_length_le layer children cap (fun x _ => h x)
    have hPow : 1 ≤ (cap + 1) ^ fuel := Nat.pow_pos (by omega)
    calc
      _ ≤ layer.length + (layer.length * cap) * (cap + 1) ^ fuel :=
        Nat.add_le_add_left ((ih _).trans (Nat.mul_le_mul_right _ hChildren)) _
      _ ≤ layer.length * (cap + 1) ^ fuel + (layer.length * cap) * (cap + 1) ^ fuel :=
        Nat.add_le_add_right (by simpa only [mul_one] using Nat.mul_le_mul_left layer.length hPow) _
      _ = _ := by rw [pow_succ]; ring

private theorem ForestNode.children_length_le {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) (parent : ForestNode s M m roots n) (cap : ℕ)
    (h : ∀ root ν shape, invocationCount s (a root) W ν shape ≤ cap) :
    (parent.children a W weights hM hA).length ≤ 1 + cap * n ^ 2 := by
  unfold ForestNode.children
  split
  · rename_i hr
    have hInv := h parent.address.root ⟨parent.round.val, hr⟩ parent.state.shape
    apply (List.length_filter_le ..).trans
    simp only [List.length_cons, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]
    rw [show n * n = n ^ 2 by ring, Nat.add_comm 1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hInv) _
  · simp

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

theorem forestShapes_length_le (invBound : ℕ)
    (hInv : ∀ root ν shape, invocationCount D.schedule (D.addresses root) D.rule ν shape ≤ invBound) :
    D.forestShapes.length ≤ roots * (2 + invBound * pBits ^ 2) ^ k := by
  unfold forestShapes
  split
  · simp
  · unfold descentForestShape descentForest forestPublicShape
    rw [List.length_map]
    refine (forestLayers_length_le _ _ (fun parent =>
      ForestNode.children_length_le D.addresses D.rule _ D.rowsPos D.admissible parent invBound hInv) _ _).trans_eq ?_
    rw [List.length_ofFn, show 1 + invBound * pBits ^ 2 + 1 = 2 + invBound * pBits ^ 2 by omega]

theorem selectionNode_level_succ_lt {t : ℕ} {node : D.SelectionNode}
    (hn : node ∈ D.selectionNodes t) : t + 1 < k := by
  have hData := D.selectionNode_data hn
  let shape := D.nodeAt node
  have hmem : shape ∈ D.forestShapes := List.get_mem _ _
  have hLevel : shape.address.level ≤ shape.round.val := by
    unfold forestShapes at hmem
    split at hmem
    · simp at hmem
    · unfold descentForestShape forestPublicShape at hmem
      obtain ⟨actual, ha, he⟩ := List.mem_map.mp hmem
      rw [← he]
      exact descentForest_level_le_round D.addresses D.rule _ D.roundsPos D.rowsPos D.admissible _ ha
  change shape.address.level = t ∧ shape.round = node.2.round ∧ _ at hData
  have hStep := node.2.isLt
  change node.2.round.val < k - 1 at hStep
  have hr : shape.round.val = node.2.round.val := congrArg Fin.val hData.2.1
  omega

private theorem listProducts_pointer_mem (candidates : List BitPointer) {n : ℕ}
    (entries : (BitPointer → Bool) → Fin n → ℤ) {p : BitProduct} {q : BitPointer}
    (hp : p ∈ (listProducts candidates entries).toList) (hq : q ∈ p.pointers) :
    q ∈ candidates := by
  unfold listProducts at hp
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hp
  split at hi
  · rw [← hi] at hq
    simp at hq
  · rw [← hi] at hq
    obtain ⟨probe, hProbe, hRead⟩ := List.mem_filterMap.mp hq
    obtain ⟨candidate, hc, rfl⟩ := List.mem_map.mp hProbe
    simp only at hRead
    split at hRead
    · exact Option.some.inj hRead ▸ hc
    · simp at hRead

theorem firstProducts_pointer_mem (literals : RootLiterals k M m roots)
    (candidates : List BitPointer) (t : ℕ) {p : BitProduct} {q : BitPointer}
    (hp : p ∈ (D.firstProducts literals candidates t).toList) (hq : q ∈ p.pointers) :
    q ∈ candidates :=
  listProducts_pointer_mem _ _ hp hq

theorem secondProducts_pointer_mem (literals : RootLiterals k M m roots)
    (candidates : List BitPointer) (t : ℕ) {p : BitProduct} {q : BitPointer}
    (hp : some p ∈ (D.secondProducts literals candidates t).toList) (hq : q ∈ p.pointers) :
    q ∈ candidates := by
  unfold secondProducts at hp
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hp
  split at hi
  · simp at hi
  · rw [← Array.getElem?_toList] at hi
    exact listProducts_pointer_mem _ _ (List.mem_of_getElem? hi) hq

end DescentPlan

theorem seedPointers_numericFields_le {q shares types nG bound : ℕ} {p : BitPointer}
    (hp : p ∈ seedPointers q shares types nG)
    (hShares : shares ≤ bound) (hTypes : types ≤ bound)
    (hM : Routing.M q ≤ bound) (hm : nG ≤ bound) :
    ∀ n ∈ p.numericFields, n ≤ bound := by
  unfold seedPointers at hp
  obtain ⟨u, hu, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_range] at hu ha hj hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp only [BitPointer.numericFields, List.mem_cons, List.mem_nil_iff, or_false] <;> omega

theorem Configuration.descents_invocationCount_le (C : Configuration) (I : Instance)
    (rows : C.Rows I) (hk : 0 < C.levels) (root : Fin _)
    (ν : Step C.levels) (shape : Shape (C.matrixSide I)) :
    let D := C.descentPlan I rows hk
    invocationCount D.schedule (D.addresses root) D.rule ν shape ≤
      16 * SelectorPayloadLength C.pairing (C.groupIndex I) * C.matrixSide I := by
  let D := C.descentPlan I rows hk
  have hr := D.schedule.r_le D.rowsPos D.admissible ν
  have hpos := D.schedule.r_pos (C.matrixSide I) ν
  have hDigit := (digitBase_bounds hpos).2.2
  change invocationCount D.schedule (D.addresses root) D.rule ν shape ≤ _
  unfold invocationCount
  split
  · exact Nat.zero_le _
  · change 4 * SelectorPayloadLength C.pairing (C.groupIndex I) *
      digitBase (D.schedule.r (C.matrixSide I) ν) ^ 2 ≤ _
    refine (Nat.mul_le_mul_left _ (hDigit.trans (Nat.mul_le_mul_left 4 hr))).trans_eq ?_
    ring

end Obfuscation.FE1

end
