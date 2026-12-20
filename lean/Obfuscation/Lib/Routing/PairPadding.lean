module

public import Obfuscation.Lib.Routing.EulerTrail

/-!
Outside Lean: Lean's `List.count_flatMap`, `List.count_replicate`,
`List.map_fst_zip`, `List.map_snd_zip` and array fold equations, and
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`List.sum_toFinset`,
`Finset.sum_add_distrib`).

The two deficit lists have the same length because each edge occurrence
counts once on each side. Zipping them supplies the missing incidences
while retaining every original occurrence and its ordinal.
-/

@[expose] public section

namespace Obfuscation.Routing

open scoped BigOperators

private theorem countP_sum {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p = (xs.map (fun x => (p x).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases h : p x <;> simp [h, ih, Nat.add_comm]

private theorem sumFinRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem arrayCount_as_sum {α : Type} (array : Array α) (p : α → Bool) :
    array.toList.countP p = ∑ i : Fin array.size, (p array[i]).toNat := by
  have code : (List.finRange array.size).map (fun i : Fin array.size => array[i]) = array.toList := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  rw [countP_sum, ← code, List.map_map, sumFinRange]
  rfl

theorem pairDegree_countP (m : ℕ) (edges : PairEdges) (v : ℕ) :
    pairDegree m edges v = edges.toList.countP (fun e => pairTouches m e v) := by
  rw [arrayCount_as_sum]
  simp [pairDegree, Array.getD_eq_getD_getElem?]

private def side (right : Bool) (edge : ℕ × ℕ) : ℕ :=
  if right then edge.2 else edge.1

private def sideArray (right : Bool) (counts : Array ℕ × Array ℕ) : Array ℕ :=
  if right then counts.2 else counts.1

private def sideVertex (m : ℕ) (right : Bool) (i : ℕ) : ℕ :=
  if right then m + i else i

private theorem sideBound {m : ℕ} {edge : ℕ × ℕ} (bounded : edge.1 < m ∧ edge.2 < m) (right : Bool) :
    side right edge < m := by
  cases right
  · exact bounded.1
  · exact bounded.2

private theorem degree_side_count {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (right : Bool) (i : ℕ) (hi : i < m) :
    pairDegree m edges (sideVertex m right i) = (edges.toList.map (side right)).count i := by
  rw [pairDegree_countP, List.count_eq_countP, List.countP_map]
  -- Only the in-bounds endpoints stored in this array contribute to either count.
  rw [arrayCount_as_sum, arrayCount_as_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have bounds := bounded j.val j.isLt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem j.isLt, Option.getD_some] at bounds
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.2
  change pairTouches m edges[j.val] (sideVertex m right i) = true ↔ (side right edges[j.val] == i) = true
  rw [pairTouches_iff, beq_iff_eq]
  cases right
  · change i = edges[j.val].1 ∨ i = m + edges[j.val].2 ↔ edges[j.val].1 = i
    omega
  · change m + i = edges[j.val].1 ∨ m + i = m + edges[j.val].2 ↔ edges[j.val].2 = i
    omega

private theorem degree_modify (arr : Array ℕ) (p v : ℕ) (hv : v < arr.size) :
    (arr.modify p (· + 1)).getD v 0 = arr.getD v 0 + if p = v then 1 else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hv,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv]
  split <;> simp

private theorem sideDegrees_count (m : ℕ) (edges : PairEdges) (right : Bool) (v : ℕ) (hv : v < m) :
    (sideArray right (pairDegrees m edges)).getD v 0 = (edges.toList.map (side right)).count v := by
  let step (x : Array ℕ × Array ℕ) (e : ℕ × ℕ) :=
    (x.1.modify e.1 (· + 1), x.2.modify e.2 (· + 1))
  have fold (xs : List (ℕ × ℕ)) (counts : Array ℕ × Array ℕ)
      (size : (sideArray right counts).size = m) :
      (sideArray right (xs.foldl step counts)).getD v 0 =
        (sideArray right counts).getD v 0 + (xs.map (side right)).count v := by
    induction xs generalizing counts with
    | nil => simp
    | cons x tail ih =>
      have size' : (sideArray right (step counts x)).size = m := by
        cases right <;> simpa [sideArray, step] using size
      have read : (sideArray right (step counts x)).getD v 0 =
          (sideArray right counts).getD v 0 + if side right x = v then 1 else 0 := by
        cases right <;> exact degree_modify _ _ _ (size.symm ▸ hv)
      rw [List.foldl_cons, ih _ size', read]
      simp [List.count_cons, beq_iff_eq]
      omega
  unfold pairDegrees
  rw [← Array.foldl_toList]
  change (sideArray right (edges.toList.foldl step (Array.replicate m 0, Array.replicate m 0))).getD v 0 = _
  have init : (sideArray right (Array.replicate m 0, Array.replicate m 0)).size = m := by cases right <;> simp [sideArray]
  rw [fold _ _ init]
  cases right <;> simp [sideArray, Array.getD_eq_getD_getElem?, hv]

private theorem sum_mapped_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  have code : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem (by simp)
    simp
  rw [← code, List.map_map, sumFinRange]
  rfl

private theorem deficits_count {m : ℕ} (counts : Array ℕ) {i : ℕ} (hi : i < m) :
    (pairDeficits m counts).count i = 4 - counts.getD i 0 := by
  rw [pairDeficits, List.count_flatMap, sum_mapped_range]
  have term (j : Fin m) : (List.replicate (4 - counts.getD j.val 0) j.val).count i =
      if j = (⟨i, hi⟩ : Fin m) then 4 - counts.getD i 0 else 0 := by
    by_cases same : j = ⟨i, hi⟩
    · subst j
      simp
    · have eq : j.val ≠ i := fun h => same (Fin.ext h)
      simp [List.count_replicate, eq, same]
  change (∑ j : Fin m, (List.replicate (4 - counts.getD j.val 0) j.val).count i) = _
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem deficits_mem_lt {m : ℕ} (counts : Array ℕ) {i : ℕ} (mem : i ∈ pairDeficits m counts) :
    i < m := by
  obtain ⟨j, hj, hi⟩ := List.mem_flatMap.1 mem
  have eq := List.eq_of_mem_replicate hi
  exact eq ▸ List.mem_range.1 hj

private theorem sum_bounded_counts (m : ℕ) (xs : List ℕ) (bounded : ∀ v ∈ xs, v < m) :
    (∑ i : Fin m, xs.count i.val) = xs.length := by
  induction xs with
  | nil => simp
  | cons v rest ih =>
    have hv := bounded v List.mem_cons_self
    have term (i : Fin m) : (v :: rest).count i.val =
        rest.count i.val + if i = (⟨v, hv⟩ : Fin m) then 1 else 0 := by
      rw [List.count_cons]
      by_cases same : i = ⟨v, hv⟩
      · subst i
        simp
      · have eq : v ≠ i.val := fun h => same (Fin.ext h.symm)
        simp [eq, same]
    simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx)), List.length_cons]

private theorem deficits_size {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (degree : ∀ v < 2 * m, pairDegree m edges v ≤ 4) (right : Bool) :
    (pairDeficits m (sideArray right (pairDegrees m edges))).length + edges.size = 4 * m := by
  let counts := sideArray right (pairDegrees m edges)
  have limited (i : Fin m) : counts.getD i.val 0 ≤ 4 := by
    change (sideArray right (pairDegrees m edges)).getD i.val 0 ≤ 4
    rw [sideDegrees_count m edges right i.val i.isLt, ← degree_side_count bounded right i.val i.isLt]
    apply degree
    have := i.isLt
    cases right <;> simp [sideVertex] <;> omega
  have total : (∑ i : Fin m, counts.getD i.val 0) = edges.size := by
    have all : ∀ v ∈ edges.toList.map (side right), v < m := by
      intro v mem
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 mem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
      have h : j < edges.size := by simpa using hj
      apply sideBound (right := right)
      simpa [Array.getD_eq_getD_getElem?, h, Array.getElem?_eq_getElem] using bounded j h
    change (∑ i : Fin m, (sideArray right (pairDegrees m edges)).getD i.val 0) = _
    simpa only [sideDegrees_count m edges right _ (Fin.isLt _), List.length_map, Array.length_toList] using
      (sum_bounded_counts m (edges.toList.map (side right)) all)
  change (pairDeficits m counts).length + edges.size = _
  rw [pairDeficits, List.length_flatMap]
  simp only [List.length_replicate, sum_mapped_range]
  rw [← total, ← Finset.sum_add_distrib]
  simp only [Nat.sub_add_cancel (limited _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  exact Nat.mul_comm ..

structure PadsToFour (m : ℕ) (edges padded : PairEdges) : Prop where
  prefixEdges : ∀ k < edges.size, padded.getD k (0, 0) = edges.getD k (0, 0)
  length : edges.size ≤ padded.size
  bounded : padded.Bounded m
  degree : ∀ v < 2 * m, pairDegree m padded v = 4

theorem padPairEdges_spec {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (degree : ∀ v < 2 * m, pairDegree m edges v ≤ 4) :
    PadsToFour m edges (padPairEdges m edges) := by
  let left := pairDeficits m (pairDegrees m edges).1
  let right := pairDeficits m (pairDegrees m edges).2
  let extra := left.zip right
  have leftSize : left.length + edges.size = 4 * m := deficits_size bounded degree false
  have rightSize : right.length + edges.size = 4 * m := deficits_size bounded degree true
  have same : left.length = right.length := by omega
  have padded : padPairEdges m edges = edges ++ extra.toArray := rfl
  have prefixEq (i : ℕ) (hi : i < edges.size) :
      (padPairEdges m edges).getD i (0, 0) = edges.getD i (0, 0) := by
    rw [padded]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi]
  have boundPad : (padPairEdges m edges).Bounded m := by
    intro k hk
    rw [padded] at hk ⊢
    have mem : (edges ++ extra.toArray).getD k (0, 0) ∈ edges.toList ++ extra := by
      rw [← List.toList_toArray (as := extra), ← Array.toList_append, Array.mem_toList_iff]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
      exact Array.getElem_mem hk
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.1 mem
      have lt : i < edges.size := by simpa using hi
      rw [← eq]
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt] using bounded i lt
    · obtain ⟨l, r⟩ := List.of_mem_zip mem
      exact ⟨deficits_mem_lt _ l, deficits_mem_lt _ r⟩
  refine ⟨prefixEq, by simp [padded], boundPad, ?_⟩
  have degreeSide (b : Bool) (i : ℕ) (hi : i < m) : pairDegree m (padPairEdges m edges) (sideVertex m b i) = 4 := by
    have extraSide : extra.map (side b) = pairDeficits m (sideArray b (pairDegrees m edges)) := by
      cases b
      · exact List.map_fst_zip same.le
      · exact List.map_snd_zip same.ge
    rw [degree_side_count boundPad b i hi, padded, Array.toList_append, List.toList_toArray,
      List.map_append, List.count_append, extraSide, deficits_count _ hi,
      sideDegrees_count m edges b i hi, ← degree_side_count bounded b i hi]
    have limit : sideVertex m b i < 2 * m := by cases b <;> simp [sideVertex] <;> omega
    have := degree _ limit
    omega
  intro v hv
  by_cases low : v < m
  · exact degreeSide false v low
  · have hi : v - m < m := by omega
    simpa [sideVertex, Nat.add_sub_of_le (Nat.le_of_not_gt low)] using degreeSide true (v - m) hi

end Obfuscation.Routing

end
