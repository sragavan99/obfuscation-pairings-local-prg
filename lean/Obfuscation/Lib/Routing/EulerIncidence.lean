module

public import Obfuscation.Defs.Routing.Coloring
public import Mathlib.Algebra.BigOperators.Fin


/-!
Outside Lean: Lean's `Array.getElem?_modify`, `Array.getElem?_setIfInBounds`,
`Array.foldl_toList` and `List.mk_mem_zipIdx_iff_getElem?`.

An Euler trail stores uncoloured occurrences at both endpoints until it
colours them. Removing stale entries preserves the remaining incidences.
-/

@[expose] public section

namespace Obfuscation.Routing

open scoped BigOperators

def PairEdges.Bounded (m : ℕ) (edges : PairEdges) : Prop :=
  ∀ k < edges.size, (edges.getD k (0, 0)).1 < m ∧ (edges.getD k (0, 0)).2 < m

def pairTouches (m : ℕ) (edge : ℕ × ℕ) (cursor : ℕ) : Bool :=
  cursor == edge.1 || cursor == m + edge.2

theorem pairTouches_iff {m : ℕ} {edge : ℕ × ℕ} {cursor : ℕ} :
    pairTouches m edge cursor = true ↔ cursor = edge.1 ∨ cursor = m + edge.2 := by
  simp [pairTouches]

theorem pairTouches_bound {m k cursor : ℕ} {edges : PairEdges} (bounds : edges.Bounded m)
    (hk : k < edges.size) (touch : pairTouches m (edges.getD k (0, 0)) cursor = true) :
    cursor < 2 * m := by
  obtain ⟨left, right⟩ := bounds k hk
  rcases pairTouches_iff.1 touch with h | h <;> omega

def pairDegree (m : ℕ) (edges : PairEdges) (cursor : ℕ) : ℕ :=
  ∑ k : Fin edges.size, (pairTouches m (edges.getD k.val (0, 0)) cursor).toNat

def pairColorDegree (m : ℕ) (edges : PairEdges) (colors : Array (Option Bool))
    (cursor : ℕ) (paint : Bool) : ℕ :=
  ∑ k : Fin edges.size,
    if pairTouches m (edges.getD k.val (0, 0)) cursor && colors.getD k.val none == some paint then 1 else 0

theorem arrayRead_set {α : Type} (arr : Array α) (i j : ℕ) (value fallback : α)
    (bound : i < arr.size) :
    (arr.setIfInBounds i value).getD j fallback = if i = j then value else arr.getD j fallback := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> simp [Array.getD_eq_getD_getElem?]

private theorem incidentRead_add (arr : Array (List ℕ)) (i v k : ℕ) (hi : i < arr.size) :
    (arr.modify i (k :: ·)).getD v [] = if i = v then k :: arr.getD v [] else arr.getD v [] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split
  · rename_i eq
    subst v
    simp [hi, Array.getD_eq_getD_getElem?]
  · rw [Array.getD_eq_getD_getElem?]

private theorem mem_incident_insert (m : ℕ) (arr : Array (List ℕ)) (edge : ℕ × ℕ)
    (i cursor k : ℕ) (size : arr.size = 2 * m) (he : edge.1 < m ∧ edge.2 < m) :
    k ∈ ((arr.modify edge.1 (i :: ·)).modify (m + edge.2) (i :: ·)).getD cursor [] ↔
      k ∈ arr.getD cursor [] ∨ (k = i ∧ pairTouches m edge cursor = true) := by
  have left : edge.1 < arr.size := by omega
  have right : m + edge.2 < (arr.modify edge.1 (i :: ·)).size := by
    rw [Array.size_modify, size]
    omega
  rw [incidentRead_add _ _ _ _ right, incidentRead_add _ _ _ _ left, pairTouches_iff]
  by_cases l : edge.1 = cursor <;> by_cases r : m + edge.2 = cursor <;>
    simp [l, r, eq_comm (a := cursor), or_comm]

private theorem zipIdx_getD {edges : PairEdges} {a : ℕ × ℕ} {k : ℕ} :
    (a, k) ∈ edges.zipIdx.toList ↔ k < edges.size ∧ edges.getD k (0, 0) = a := by
  rw [Array.toList_zipIdx, List.mk_mem_zipIdx_iff_getElem?]
  by_cases h : k < edges.size <;> simp [h, Array.getD_eq_getD_getElem?]

private theorem incident_fold (m : ℕ) (xs : List ((ℕ × ℕ) × ℕ)) (arr : Array (List ℕ))
    (size : arr.size = 2 * m) (bounded : ∀ p ∈ xs, p.1.1 < m ∧ p.1.2 < m) (cursor k : ℕ) :
    let out := xs.foldl (fun a ((i, j), e) => (a.modify i (e :: ·)).modify (m + j) (e :: ·)) arr
    out.size = arr.size ∧
      (k ∈ out.getD cursor [] ↔
        k ∈ arr.getD cursor [] ∨ ∃ e, (e, k) ∈ xs ∧ pairTouches m e cursor = true) := by
  induction xs generalizing arr with
  | nil => simp
  | cons p tail ih =>
    rcases p with ⟨edge, i⟩
    let after := (arr.modify edge.1 (i :: ·)).modify (m + edge.2) (i :: ·)
    have same : after.size = arr.size := by simp [after]
    have folded := ih after (same.trans size) (fun p hp => bounded p (List.mem_cons_of_mem _ hp))
    obtain ⟨outSize, mem⟩ := folded
    refine ⟨outSize.trans same, ?_⟩
    rw [List.foldl_cons, mem, mem_incident_insert m arr edge i cursor k size (bounded _ List.mem_cons_self)]
    constructor
    · rintro ((old | ⟨rfl, head⟩) | ⟨e, rest, h⟩)
      · exact Or.inl old
      · exact Or.inr ⟨edge, List.mem_cons_self, head⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ rest, h⟩
    · rintro (old | ⟨e, present, touch⟩)
      · exact Or.inl (Or.inl old)
      · rcases List.mem_cons.1 present with eq | rest
        · have ek : e = edge := congrArg Prod.fst eq
          have kk : k = i := congrArg Prod.snd eq
          exact Or.inl (Or.inr ⟨kk, ek ▸ touch⟩)
        · exact Or.inr ⟨e, rest, touch⟩

theorem pairIncidence_size (m : ℕ) (edges : PairEdges) : (pairIncidence m edges).size = 2 * m := by
  have size (xs : List ((ℕ × ℕ) × ℕ)) (init : Array (List ℕ)) :
      (xs.foldl (fun a ((i, j), k) => (a.modify i (k :: ·)).modify (m + j) (k :: ·)) init).size =
        init.size := by
    induction xs generalizing init with
    | nil => rfl
    | cons p tail ih =>
      rcases p with ⟨⟨i, j⟩, k⟩
      simpa only [List.foldl_cons, Array.size_modify] using
        ih ((init.modify i (k :: ·)).modify (m + j) (k :: ·))
  unfold pairIncidence
  rw [← Array.foldl_toList, size]
  simp

theorem pairIncidence_mem {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m) (cursor k : ℕ) :
    k ∈ (pairIncidence m edges).getD cursor [] ↔
      k < edges.size ∧ pairTouches m (edges.getD k (0, 0)) cursor = true := by
  have all : ∀ p ∈ edges.zipIdx.toList, p.1.1 < m ∧ p.1.2 < m := by
    rintro ⟨edge, i⟩ hp
    obtain ⟨hi, rfl⟩ := zipIdx_getD.1 hp
    exact bounded i hi
  have invariant := (incident_fold m edges.zipIdx.toList (Array.replicate (2 * m) []) (by simp)
    all cursor k).2
  unfold pairIncidence
  rw [← Array.foldl_toList, invariant]
  have empty : (Array.replicate (2 * m) ([] : List ℕ)).getD cursor [] = [] := by
    by_cases h : cursor < 2 * m <;> simp [Array.getD_eq_getD_getElem?, h]
  simp only [empty, List.not_mem_nil, false_or, zipIdx_getD]
  constructor
  · rintro ⟨e, ⟨h, rfl⟩, touch⟩
    exact ⟨h, touch⟩
  · exact fun ⟨h, touch⟩ => ⟨_, ⟨h, rfl⟩, touch⟩

structure EulerValid (m : ℕ) (edges : PairEdges) (state : EulerState) : Prop where
  incidentSize : state.incident.size = 2 * m
  colorSize : state.color.size = edges.size
  sound : ∀ v k, k ∈ state.incident.getD v [] →
    k < edges.size ∧ pairTouches m (edges.getD k (0, 0)) v = true
  covers : ∀ v k, k < edges.size → pairTouches m (edges.getD k (0, 0)) v = true →
    state.color.getD k none = none → k ∈ state.incident.getD v []

theorem eulerInitial_valid {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m) :
    EulerValid m edges ⟨pairIncidence m edges, Array.replicate edges.size none, 0⟩ :=
  ⟨pairIncidence_size m edges, by simp, fun v k => (pairIncidence_mem bounded v k).1,
    fun v k hi touch _ => (pairIncidence_mem bounded v k).2 ⟨hi, touch⟩⟩

structure TakeUnusedSpec (colors : Array (Option Bool)) (entries rest : List ℕ) (picked : Option ℕ) : Prop where
  subset : rest ⊆ entries
  chosen : ∀ k, picked = some k → k ∈ entries ∧ colors.getD k none = none
  retained : ∀ k ∈ entries, colors.getD k none = none → picked = some k ∨ k ∈ rest
  cleared : picked = none → rest = []

theorem takeUnused_spec (colors : Array (Option Bool)) (entries : List ℕ) :
    let (rest, picked, _) := takeUnused colors entries
    TakeUnusedSpec colors entries rest picked := by
  induction entries with
  | nil =>
    change TakeUnusedSpec colors [] [] none
    exact ⟨fun _ hm => hm, by simp, by simp, fun _ => rfl⟩
  | cons k tail ih =>
    by_cases vacant : (colors.getD k none).isNone = true
    · simp only [takeUnused, vacant, ite_true]
      refine ⟨fun j hj => List.mem_cons_of_mem _ hj, ?_, ?_, by simp⟩
      · intro j same
        obtain rfl := Option.some.inj same
        exact ⟨List.mem_cons_self, Option.isNone_iff_eq_none.1 vacant⟩
      · intro j mem _
        rcases List.mem_cons.1 mem with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr ht
    · simp only [takeUnused, ite_eq_right vacant]
      rcases result : takeUnused colors tail with ⟨rest, picked, visits⟩
      rw [result] at ih
      change TakeUnusedSpec colors (k :: tail) rest picked
      refine ⟨fun j hj => List.mem_cons_of_mem _ (ih.subset hj), ?_, ?_, ih.cleared⟩
      · intro j hj
        obtain ⟨mem, unused⟩ := ih.chosen j hj
        exact ⟨List.mem_cons_of_mem _ mem, unused⟩
      · intro j mem unused
        rcases List.mem_cons.1 mem with rfl | hm
        · exact (vacant (Option.isNone_iff_eq_none.2 unused)).elim
        · exact ih.retained j hm unused

end Obfuscation.Routing

end
