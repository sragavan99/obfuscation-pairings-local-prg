module

public import Obfuscation.Lib.Routing.PairPadding
public import Mathlib.Data.List.Nodup

/-!
Outside Lean: Lean's `List.mk_mem_zipIdx_iff_getElem?`, `Array.getElem_zipIdx`,
`List.countP_filter`, `Array.getElem?_setIfInBounds` and `List.Nodup.getElem_inj`,
`Mathlib.Algebra.BigOperators.Group.Finset.Defs` (`Fintype.sum_equiv`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_pair`) and
`Mathlib.Algebra.Order.BigOperators.Group.Finset` (`Finset.sum_le_sum_of_subset`).

Each degree-four vertex has two occurrences of each first colour.
Restricting to one first colour gives degree two, so the second split gives
one occurrence of each port number. Original edge ordinals survive both splits.
-/

@[expose] public section

namespace Obfuscation.Routing

open scoped BigOperators

private abbrev MarkedEdge := (ℕ × ℕ) × ℕ

private theorem colorPart_mem {padded : PairEdges} {first : Array (Option Bool)} {child : Bool}
    {p : MarkedEdge} :
    p ∈ (colorPart padded first child).toList ↔
      p.2 < padded.size ∧ padded.getD p.2 (0, 0) = p.1 ∧ first.getD p.2 none = some child := by
  rcases p with ⟨e, i⟩
  simp only [colorPart, Array.toList_filter, Array.toList_zipIdx, List.mem_filter,
    List.mk_mem_zipIdx_iff_getElem?, beq_iff_eq]
  by_cases bound : i < padded.size <;> simp [bound, Array.getD_eq_getD_getElem?]

private theorem colorPart_nodup_indices (padded : PairEdges) (first : Array (Option Bool)) (child : Bool) :
    (((colorPart padded first child).toList).map Prod.snd).Nodup := by
  have sub : List.Sublist (colorPart padded first child).toList padded.toList.zipIdx := by
    simp only [colorPart, Array.toList_filter, Array.toList_zipIdx]
    exact List.filter_sublist
  have unique : (padded.toList.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  exact (sub.map Prod.snd).nodup unique

private theorem colorPart_index_injective (padded : PairEdges) (first : Array (Option Bool)) (child : Bool) :
    Function.Injective (fun i : Fin (colorPart padded first child).size =>
      ((colorPart padded first child)[i.val]).2) := by
  intro i j same
  have unique := colorPart_nodup_indices padded first child
  have hi : i.val < ((colorPart padded first child).toList.map Prod.snd).length := by simp
  have hj : j.val < ((colorPart padded first child).toList.map Prod.snd).length := by simp
  have same' : ((colorPart padded first child).toList.map Prod.snd)[i.val]'hi =
      ((colorPart padded first child).toList.map Prod.snd)[j.val]'hj := by
    simpa only [List.getElem_map, Array.getElem_toList] using same
  exact Fin.ext ((unique.getElem_inj).1 same')

private theorem child_exists {padded : PairEdges} {first : Array (Option Bool)} {child : Bool}
    {i : ℕ} (hi : i < padded.size) (tag : first.getD i none = some child) :
    ∃ j : Fin (colorPart padded first child).size,
      (colorPart padded first child)[j.val] = (padded.getD i (0, 0), i) := by
  have mem : (padded.getD i (0, 0), i) ∈ (colorPart padded first child).toList :=
    colorPart_mem.2 ⟨hi, rfl, tag⟩
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.1 mem
  exact ⟨⟨j, by simpa using hj⟩, eq⟩

private theorem childEdges_bounded {m : ℕ} {padded : PairEdges} (bounded : padded.Bounded m)
    (first : Array (Option Bool)) (child : Bool) :
    PairEdges.Bounded m ((colorPart padded first child).map Prod.fst) := by
  intro j hj
  let part := colorPart padded first child
  have bound : j < part.size := by simpa [part] using hj
  have mem : part[j] ∈ part.toList := Array.getElem_mem_toList bound
  obtain ⟨hi, eq, _⟩ := colorPart_mem.1 mem
  have good := bounded part[j].2 hi
  rw [eq] at good
  simpa [part, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
    Array.getElem?_eq_getElem bound] using good

private theorem pairColorDegree_as_count (m : ℕ) (edges : PairEdges) (colors : Array (Option Bool))
    (cursor : ℕ) (child : Bool) :
    pairColorDegree m edges colors cursor child =
      edges.zipIdx.toList.countP (fun (e, i) => pairTouches m e cursor && colors.getD i none == some child) := by
  rw [arrayCount_as_sum, pairColorDegree]
  refine Fintype.sum_equiv (finCongr Array.size_zipIdx.symm) _ _ fun i => ?_
  have h : i.val < edges.zipIdx.size := by simp
  change (if pairTouches m (edges.getD i.val (0, 0)) cursor && colors.getD i.val none == some child
    then 1 else 0) = ((fun (e, j) => pairTouches m e cursor && colors.getD j none == some child)
      (edges.zipIdx[i.val]'h)).toNat
  rw [Array.getElem_zipIdx h, Nat.zero_add, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem i.isLt, Option.getD_some]
  let touches := pairTouches m edges[i.val] cursor && (colors.getD i.val none == some child)
  change (if touches = true then 1 else 0) = touches.toNat
  cases touches <;> rfl

private theorem childEdges_degree (m : ℕ) (padded : PairEdges) (first : Array (Option Bool)) (child : Bool)
    (cursor : ℕ) :
    pairDegree m ((colorPart padded first child).map Prod.fst) cursor =
      pairColorDegree m padded first cursor child := by
  rw [pairDegree_countP, pairColorDegree_as_count]
  simp only [colorPart, Array.toList_map, List.countP_map, Array.toList_filter, List.countP_filter]
  apply congrArg (fun p : MarkedEdge → Bool => (padded.zipIdx.toList).countP p)
  funext p
  cases p
  simp

private theorem read_update {values : Array ℕ} {k : ℕ} (hk : k < values.size)
    (i value : ℕ) :
    (values.setIfInBounds i value).getD k 0 = if i = k then value else values.getD k 0 := by
  by_cases same : i = k
  · subst i
    simp [Array.getD_eq_getD_getElem?, hk]
  · simp [Array.getD_eq_getD_getElem?, same]

private theorem foldWrites_size {α : Type} (items : List α) (index word : α → ℕ) (values : Array ℕ) :
    (items.foldl (fun v i => v.setIfInBounds (index i) (word i)) values).size = values.size := by
  induction items generalizing values with
  | nil => rfl
  | cons item tail ih => simp [ih]

private theorem foldWrites_read {α : Type} (items : List α) (index word : α → ℕ) (values : Array ℕ)
    (k expected : ℕ) (hk : k < values.size)
    (agrees : ∀ e ∈ items, index e = k → word e = expected) :
    (items.foldl (fun v i => v.setIfInBounds (index i) (word i)) values).getD k 0 =
      if k ∈ items.map index then expected else values.getD k 0 := by
  induction items generalizing values with
  | nil => simp
  | cons item tail ih =>
    have nextBound : k < (values.setIfInBounds (index item) (word item)).size := by simpa using hk
    rw [List.foldl_cons, ih _ nextBound (fun e he => agrees e (List.mem_cons_of_mem _ he)),
      read_update hk]
    by_cases writes : index item = k
    · simp [writes, agrees item List.mem_cons_self writes]
    · simp [writes, Ne.symm writes]

private def childPortWord (ports : Array (Option Bool)) (child : Bool) (x : MarkedEdge × ℕ) : ℕ :=
  2 * child.toNat + ((ports.getD x.2 none).getD false).toNat

private theorem colorChild_size (m : ℕ) (padded : PairEdges) (first : Array (Option Bool))
    (child : Bool) (values : Array ℕ) : (colorChild m padded first child values).1.size = values.size := by
  let part := colorPart padded first child
  rcases split : splitEven m (part.map Prod.fst) with ⟨ports, visits⟩
  unfold colorChild
  change (match splitEven m (part.map Prod.fst) with
    | (lastColor, visits) => (part.zipIdx.foldl (fun (v : Array ℕ) (e : MarkedEdge × ℕ) =>
        v.setIfInBounds e.1.2 (childPortWord lastColor child e)) values, visits)).1.size = _
  rw [split]
  change (part.zipIdx.foldl (fun (v : Array ℕ) (e : MarkedEdge × ℕ) => v.setIfInBounds e.1.2 (childPortWord ports child e)) values).size = _
  rw [← Array.foldl_toList]
  exact foldWrites_size _ _ _ _

private theorem colorChild_read (m : ℕ) (padded : PairEdges) (first : Array (Option Bool))
    (child : Bool) (values : Array ℕ) (k : ℕ) (hk : k < values.size) (j : Fin (colorPart padded first child).size)
    (ordinal : ((colorPart padded first child)[j.val]).2 = k) :
    (colorChild m padded first child values).1.getD k 0 =
      2 * child.toNat + (((splitEven m ((colorPart padded first child).map Prod.fst)).1.getD j.val none).getD false).toNat := by
  let part := colorPart padded first child
  rcases split : splitEven m (part.map Prod.fst) with ⟨ports, visits⟩
  change (match splitEven m (part.map Prod.fst) with
    | (lastColor, visits) => (part.zipIdx.foldl (fun (v : Array ℕ) (e : MarkedEdge × ℕ) =>
        v.setIfInBounds e.1.2 (childPortWord lastColor child e)) values, visits)).1.getD k 0 =
      2 * child.toNat + ((ports.getD j.val none).getD false).toNat
  rw [split]
  change (part.zipIdx.foldl (fun (v : Array ℕ) (e : MarkedEdge × ℕ) => v.setIfInBounds e.1.2 (childPortWord ports child e)) values).getD k 0 = _
  rw [← Array.foldl_toList]
  have expected : ∀ e ∈ part.zipIdx.toList, e.1.2 = k →
      childPortWord ports child e = 2 * child.toNat + ((ports.getD j.val none).getD false).toNat := by
    rintro ⟨entry, rank⟩ mem origin
    rw [Array.toList_zipIdx, List.mk_mem_zipIdx_iff_getElem?] at mem
    obtain ⟨rankBound, eq⟩ := List.getElem?_eq_some_iff.1 mem
    have h : rank < part.size := by simpa using rankBound
    have equal : part[rank]'h = entry := eq
    have indices : (⟨rank, h⟩ : Fin part.size) = j :=
      colorPart_index_injective padded first child (by
        change part[rank].2 = part[j.val].2
        rw [equal, ordinal]
        exact origin)
    have rankEq := congrArg Fin.val indices
    change rank = j.val at rankEq
    simp [childPortWord, rankEq]
  have present : k ∈ part.zipIdx.toList.map (fun e : MarkedEdge × ℕ => e.1.2) := by
    refine List.mem_map.2 ⟨(part[j.val], j.val), ?_, ordinal⟩
    rw [Array.toList_zipIdx, List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList,
      Array.getElem?_eq_getElem j.isLt]
  exact (foldWrites_read _ _ _ _ k _ hk expected).trans (ite_eq_left present)

private theorem colorChild_preserve (m : ℕ) (padded : PairEdges) (first : Array (Option Bool))
    (child : Bool) (values : Array ℕ) (k : ℕ) (hk : k < values.size)
    (other : first.getD k none ≠ some child) :
    (colorChild m padded first child values).1.getD k 0 = values.getD k 0 := by
  let part := colorPart padded first child
  rcases split : splitEven m (part.map Prod.fst) with ⟨ports, visits⟩
  change (match splitEven m (part.map Prod.fst) with
    | (lastColor, visits) => (part.zipIdx.foldl (fun (v : Array ℕ) (e : MarkedEdge × ℕ) =>
        v.setIfInBounds e.1.2 (childPortWord lastColor child e)) values, visits)).1.getD k 0 = _
  rw [split]
  change (part.zipIdx.foldl (fun (v : Array ℕ) (e : MarkedEdge × ℕ) => v.setIfInBounds e.1.2 (childPortWord ports child e)) values).getD k 0 = _
  rw [← Array.foldl_toList]
  have absent : k ∉ part.zipIdx.toList.map (fun e : MarkedEdge × ℕ => e.1.2) := by
    rintro mem
    obtain ⟨⟨entry, rank⟩, member, eq⟩ := List.mem_map.1 mem
    have tag := (colorPart_mem.1 (List.fst_mem_of_mem_zipIdx (by simpa using member))).2.2
    exact other (eq ▸ tag)
  rw [foldWrites_read _ _ _ _ k 0 hk ?_, ite_eq_right absent]
  intro e mem eq
  exact (absent (List.mem_map.2 ⟨e, mem, eq⟩)).elim

private theorem unique_color_at {m : ℕ} {edges : PairEdges} {colors : Array (Option Bool)}
    (split : EvenSplit m edges colors) {v : ℕ} (hv : v < 2 * m) (degree : pairDegree m edges v = 2)
    {i j : Fin edges.size} {port : Bool}
    (hi : pairTouches m (edges.getD i.val (0, 0)) v = true) (ci : colors.getD i.val none = some port)
    (hj : pairTouches m (edges.getD j.val (0, 0)) v = true) (cj : colors.getD j.val none = some port) : i = j := by
  let count (k : Fin edges.size) : ℕ :=
    if pairTouches m (edges.getD k.val (0, 0)) v && colors.getD k.val none == some port then 1 else 0
  have total : (∑ k, count k) = 1 := by
    have half := split.halfDegree v hv port
    change 2 * (∑ k, count k) = _ at half
    omega
  by_contra different
  have sub : (∑ k ∈ ({i, j} : Finset (Fin edges.size)), count k) ≤ ∑ k, count k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have oneI : count i = 1 := by simp only [count, hi, ci, beq_self_eq_true, Bool.and_self, ite_true]
  have oneJ : count j = 1 := by simp only [count, hj, cj, beq_self_eq_true, Bool.and_self, ite_true]
  rw [Finset.sum_pair different, total, oneI, oneJ] at sub
  omega

/-- An edge gets a colour between zero and three and no two incident edges share a colour. -/
structure PairColoring (m : ℕ) (edges : PairEdges) (colors : Array ℕ) : Prop where
  length : colors.size = edges.size
  range : ∀ i < edges.size, colors.getD i 0 < 4
  injectiveAt : ∀ i < edges.size, ∀ j < edges.size, ∀ v : ℕ,
    pairTouches m (edges.getD i (0, 0)) v = true →
    pairTouches m (edges.getD j (0, 0)) v = true →
    colors.getD i 0 = colors.getD j 0 → i = j

private theorem colorPairs_value (m : ℕ) (edges : PairEdges) :
    (colorPairs m edges).1 =
      let padded := padPairEdges m edges
      let first := (splitEven m padded).1
      let low := (colorChild m padded first false (Array.replicate edges.size 0)).1
      (colorChild m padded first true low).1 := by
  unfold colorPairs
  dsimp only

private def childEdges (padded : PairEdges) (first : Array (Option Bool)) (b : Bool) : PairEdges :=
  (colorPart padded first b).map Prod.fst

private def childPorts (m : ℕ) (padded : PairEdges) (first : Array (Option Bool)) (b : Bool) :
    Array (Option Bool) :=
  (splitEven m (childEdges padded first b)).1

private theorem childDegree_two {m : ℕ} {edges padded : PairEdges} {first : Array (Option Bool)}
    (pad : PadsToFour m edges padded) (split : EvenSplit m padded first)
    (b : Bool) (v : ℕ) (hv : v < 2 * m) : pairDegree m (childEdges padded first b) v = 2 := by
  rw [childEdges, childEdges_degree]
  have half := split.halfDegree v hv b
  rw [pad.degree v hv] at half
  omega

private theorem childPorts_spec {m : ℕ} {edges padded : PairEdges} {first : Array (Option Bool)}
    (pad : PadsToFour m edges padded) (split : EvenSplit m padded first) (b : Bool) :
    EvenSplit m (childEdges padded first b) (childPorts m padded first b) :=
  splitEven_spec (childEdges_bounded pad.bounded first b) fun v hv => by
    rw [childDegree_two pad split b v hv]
    decide

private theorem colorParts_read {m : ℕ} {edges padded : PairEdges} {first : Array (Option Bool)}
    (pad : PadsToFour m edges padded) (split : EvenSplit m padded first) (i : ℕ) (hi : i < edges.size) :
    let init := Array.replicate edges.size 0
    let low := (colorChild m padded first false init).1
    let result := (colorChild m padded first true low).1
    ∃ (b : Bool) (j : Fin (colorPart padded first b).size) (p : Bool),
      (colorPart padded first b)[j.val] = (edges.getD i (0, 0), i) ∧
      (childPorts m padded first b).getD j.val none = some p ∧
      result.getD i 0 = 2 * b.toNat + p.toNat := by
  let init := Array.replicate edges.size 0
  let low := (colorChild m padded first false init).1
  have hiInit : i < init.size := by simpa [init] using hi
  have hiLow : i < low.size := by
    change i < (colorChild m padded first false init).1.size
    rw [colorChild_size]
    exact hiInit
  obtain ⟨b, color⟩ := split.total i (hi.trans_le pad.length)
  obtain ⟨j, entry⟩ := child_exists (hi.trans_le pad.length) color
  have hj : j.val < (childEdges padded first b).size := j.isLt.trans_eq Array.size_map.symm
  obtain ⟨port, paint⟩ := (childPorts_spec pad split b).total j.val hj
  refine ⟨b, j, port, entry.trans (by rw [pad.prefixEdges i hi]), paint, ?_⟩
  have ordinal := congrArg Prod.snd entry
  change (colorChild m padded first true low).1.getD i 0 = _
  cases b
  · have other : first.getD i none ≠ some true := by simp [color]
    rw [colorChild_preserve m padded first true low i hiLow other]
    change (colorChild m padded first false init).1.getD i 0 = _
    rw [colorChild_read m padded first false init i hiInit j ordinal]
    exact congrArg (fun c : Option Bool => 2 * false.toNat + (c.getD false).toNat) paint
  · rw [colorChild_read m padded first true low i hiLow j ordinal]
    exact congrArg (fun c : Option Bool => 2 * true.toNat + (c.getD false).toNat) paint

private theorem childPortPair_injective {b c p r : Bool}
    (same : 2 * b.toNat + p.toNat = 2 * c.toNat + r.toNat) : b = c ∧ p = r := by
  cases b <;> cases c <;> cases p <;> cases r <;> first | decide | contradiction

private theorem childEdges_read (padded : PairEdges) (first : Array (Option Bool)) (b : Bool)
    (j : Fin (colorPart padded first b).size) :
    (childEdges padded first b).getD j.val (0, 0) = ((colorPart padded first b)[j.val]).1 := by
  simp [childEdges, Array.getD_eq_getD_getElem?, j.isLt]

private theorem colorParts_injective {m : ℕ} {edges padded : PairEdges} {first : Array (Option Bool)}
    (bounds : edges.Bounded m) (pad : PadsToFour m edges padded) (split : EvenSplit m padded first)
    {i k : ℕ} (hi : i < edges.size) (hk : k < edges.size) (v : ℕ)
    (touchI : pairTouches m (edges.getD i (0, 0)) v = true)
    (touchK : pairTouches m (edges.getD k (0, 0)) v = true)
    (same : let init := Array.replicate edges.size 0
      let low := (colorChild m padded first false init).1
      let result := (colorChild m padded first true low).1
      result.getD i 0 = result.getD k 0) : i = k := by
  obtain ⟨b, j, p, eqI, paintI, wordI⟩ := colorParts_read pad split i hi
  obtain ⟨b', j', p', eqK, paintK, wordK⟩ := colorParts_read pad split k hk
  obtain ⟨rfl, rfl⟩ := childPortPair_injective (wordI.symm.trans (same.trans wordK))
  have hv := pairTouches_bound bounds hi touchI
  have dj : j.val < (childEdges padded first b).size := j.isLt.trans_eq Array.size_map.symm
  have dj' : j'.val < (childEdges padded first b).size := j'.isLt.trans_eq Array.size_map.symm
  have rankEq : (⟨j.val, dj⟩ : Fin (childEdges padded first b).size) = ⟨j'.val, dj'⟩ :=
    unique_color_at (childPorts_spec pad split b) hv (childDegree_two pad split b v hv)
      (by change pairTouches m ((childEdges padded first b).getD j.val (0, 0)) v = true
          rw [childEdges_read, eqI]
          exact touchI) paintI
      (by change pairTouches m ((childEdges padded first b).getD j'.val (0, 0)) v = true
          rw [childEdges_read, eqK]
          exact touchK) paintK
  have ranks : j = j' := Fin.ext (congrArg (fun k : Fin (childEdges padded first b).size => k.val) rankEq)
  exact congrArg Prod.snd (eqI.symm.trans (ranks ▸ eqK))

theorem colorPairs_spec {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (degree : ∀ v < 2 * m, pairDegree m edges v ≤ 4) : PairColoring m edges (colorPairs m edges).1 := by
  rw [colorPairs_value]
  let padded := padPairEdges m edges
  let first := (splitEven m padded).1
  let init := Array.replicate edges.size 0
  let low := (colorChild m padded first false init).1
  have pad : PadsToFour m edges padded := padPairEdges_spec bounded degree
  have split : EvenSplit m padded first := splitEven_spec pad.bounded fun v hv => by
    rw [pad.degree v hv]
    decide
  refine ⟨?_, ?_, fun _ hi _ hk v => colorParts_injective bounded pad split hi hk v⟩
  · change (colorChild m padded first true low).1.size = _
    rw [colorChild_size]
    change (colorChild m padded first false init).1.size = _
    rw [colorChild_size]
    simp [init]
  · intro i hi
    obtain ⟨b, _, p, _, _, word⟩ := colorParts_read pad split i hi
    change (colorChild m padded first true low).1.getD i 0 < 4
    rw [word]
    cases b <;> cases p <;> decide

end Obfuscation.Routing

end
