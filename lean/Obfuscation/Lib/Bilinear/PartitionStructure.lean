module

public import Obfuscation.Defs.Bilinear.Partition
public import Obfuscation.Lib.Bilinear.RebucketFacts

/-!
Outside Lean: Mathlib.Algebra.Order.Floor.Div (`ceilDiv_le_iff_le_mul`),
Mathlib.Data.List.Nodup (`List.Nodup.eq_of_getElem_eq`), and
Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`Finset.card_eq_sum_card_fiberwise`, `Finset.sum_eq_multiset_sum`).

Checks that the consecutive pieces partition all ordinary cells, that each
named matching has one colour and at most the specified cap, and that the
number of pieces is bounded by the key count and the full-chunk charge.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

namespace Partition

theorem matchingAt_some_mem {B : ℕ} {P : Partition B} {c : GridCell B} {C : ↥P.matchings}
    (h : P.matchingAt c = some C) : c ∈ C.val := by
  unfold matchingAt at h
  obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.mp h
  have hf := List.find?_some hX
  exact of_decide_eq_true hf

theorem matchingAt_eq_none_iff {B : ℕ} (P : Partition B) (c : GridCell B) :
    P.matchingAt c = none ↔ ∀ C ∈ P.matchings, c ∉ C := by
  unfold matchingAt
  simp only [Option.map_eq_none_iff, List.find?_eq_none, List.mem_attach,
    true_implies, decide_eq_true_eq]
  constructor
  · intro h C hC
    exact h ⟨C, List.mem_toFinset.mp hC⟩
  · intro h C
    exact h C.val (List.mem_toFinset.mpr C.property)

theorem crossPairs_mem_iff {B : ℕ} (P : Partition B) (c : GridCell B) :
    c ∈ P.crossPairs ↔ ∃ C ∈ P.matchings, ∃ d ∈ C, ∃ e ∈ C, d ≠ e ∧ c = (e.1, d.2) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨d, e⟩, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne, C, hC, hd, he⟩ := (Finset.mem_filter.mp he).2
    exact ⟨C, hC, d, hd, e, he, hne, rfl⟩
  · rintro ⟨C, hC, d, hd, e, he, hne, rfl⟩
    exact Finset.mem_image.mpr ⟨(d, e), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hne, C, hC, hd, he⟩, rfl⟩

end Partition

private theorem gridCellOrder_nodup (B : ℕ) : (gridCellOrder B).Nodup :=
  (List.nodup_finRange B).product (List.nodup_finRange B)

private theorem gridCellOrder_mem {B : ℕ} (c : GridCell B) : c ∈ gridCellOrder B :=
  List.mem_flatMap.mpr ⟨c.1, List.mem_finRange _, List.mem_map.mpr ⟨c.2, List.mem_finRange _, rfl⟩⟩

private theorem gridCellOrder_length (B : ℕ) : (gridCellOrder B).length = B ^ 2 := by
  simp [gridCellOrder, List.length_flatMap, pow_two]

abbrev partitionKey (B : ℕ) :=
  colouredClass (B := B) (Nat.log 2 B) ((List.range (Nat.log 2 B + 1)).map greedyColours)

abbrev ordinaryCells (B : ℕ) :=
  (gridCellOrder B).filter fun c => !(outsideBand (Nat.log 2 B) c)

private abbrev classMembers (B : ℕ) (a : (ℕ × ℕ) × ℕ) :=
  (ordinaryCells B).filter fun c => decide (partitionKey B c = a)

private abbrev normalizedCap (B r : ℕ) := max 1 (min r (B ^ 2))

private def listChunks {α : Type*} [DecidableEq α] (l : List α) (cap : ℕ) : List (Finset α) :=
  (List.range (l.length ⌈/⌉ cap)).map fun j => ((l.drop (j * cap)).take cap).toFinset

theorem partition_exceptional_iff {B r : ℕ} (c : GridCell B) :
    c ∈ (partition B r).exceptional ↔ outsideBand (Nat.log 2 B) c = true := by
  change c ∈ ((gridCellOrder B).filter (outsideBand (Nat.log 2 B))).toFinset ↔ _
  simp [gridCellOrder_mem c]

private theorem mem_ordinaryCells {B r : ℕ} (c : GridCell B) :
    c ∈ ordinaryCells B ↔ c ∉ (partition B r).exceptional := by
  rw [partition_exceptional_iff]
  simp [gridCellOrder_mem c]

private theorem classMembers_nodup (B : ℕ) (a : (ℕ × ℕ) × ℕ) :
    (classMembers B a).Nodup := ((gridCellOrder_nodup B).filter _).filter _

private theorem classMembers_length (B : ℕ) (a : (ℕ × ℕ) × ℕ) :
    (classMembers B a).length ≤ B ^ 2 :=
  ((List.length_filter_le ..).trans (List.length_filter_le ..)).trans_eq (gridCellOrder_length B)

private theorem mem_listChunks {α : Type*} [DecidableEq α] {l : List α} {cap : ℕ}
    {C : Finset α} :
    C ∈ listChunks l cap ↔ ∃ j < l.length ⌈/⌉ cap, C = ((l.drop (j * cap)).take cap).toFinset := by
  simp [listChunks, List.mem_map, eq_comm]

private theorem chunks_mem_elements {α : Type*} [DecidableEq α] {l : List α} {cap : ℕ}
    {C : Finset α} (hC : C ∈ listChunks l cap) {x : α} (hx : x ∈ C) : x ∈ l := by
  obtain ⟨j, _, rfl⟩ := mem_listChunks.mp hC
  exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx))

private theorem chunkStart_lt {cap n i : ℕ} (hcap : 0 < cap) (hi : i < n ⌈/⌉ cap) :
    i * cap < n := by
  by_contra! h
  rw [Nat.mul_comm] at h
  exact (not_le_of_gt hi) ((ceilDiv_le_iff_le_mul hcap).mpr h)

private theorem chunkStart_mem {α : Type*} [DecidableEq α] (l : List α)
    {cap i : ℕ} (hcap : 0 < cap) (hi : i * cap < l.length) :
    l[i * cap] ∈ ((l.drop (i * cap)).take cap).toFinset := by
  apply List.mem_toFinset.mpr
  have hlength : 0 < ((l.drop (i * cap)).take cap).length := by
    simp [hcap, Nat.sub_pos_of_lt hi]
  refine List.mem_iff_getElem.mpr ⟨0, hlength, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]

private theorem chunks_nodup {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    {cap : ℕ} (hcap : 0 < cap) : (listChunks l cap).Nodup := by
  apply List.nodup_range.map_on
  intro i hi j _ hchunks
  have histart := chunkStart_lt hcap (List.mem_range.mp hi)
  have hmem := chunkStart_mem l hcap histart
  rw [hchunks] at hmem
  obtain ⟨offset, hoffset, helem⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
  have hoffset_cap := hoffset.trans_le (List.length_take_le _ _)
  simp only [List.getElem_take, List.getElem_drop] at helem
  have hindex := hl.eq_of_getElem_eq _ histart helem
  have hdiv := congrArg (· / cap) hindex
  rwa [Nat.mul_comm j cap, Nat.mul_add_div hcap, Nat.div_eq_of_lt hoffset_cap, Nat.add_zero,
    Nat.mul_div_cancel _ hcap, eq_comm] at hdiv

private theorem classMembers_key {B : ℕ} {key : (ℕ × ℕ) × ℕ} {cap : ℕ} {C : Finset (GridCell B)}
    (hC : C ∈ listChunks (classMembers B key) cap) {c : GridCell B} (hc : c ∈ C) :
    partitionKey B c = key := of_decide_eq_true ((List.mem_filter.mp (chunks_mem_elements hC hc)).2)

/-- Each chunk has a first member, so two equal chunks have the same colour and index.
This is the nodup argument of `LevelListTotal` for the canonical partition. -/
theorem partition_matchingOrder_nodup (B r : ℕ) : (partition B r).matchingOrder.Nodup := by
  let cap := normalizedCap B r
  have hcap : 0 < cap := Nat.zero_lt_one.trans_le (le_max_left _ _)
  change ((ordinaryCells B |>.map (partitionKey B)).eraseDups.flatMap
    (fun key => listChunks (classMembers B key) cap)).Nodup
  refine List.nodup_flatMap.mpr ⟨fun a _ => chunks_nodup _ (classMembers_nodup B a) hcap, ?_⟩
  refine List.nodup_eraseDups.imp ?_
  intro a b hab C ha hb
  obtain ⟨i, hi, rfl⟩ := mem_listChunks.mp ha
  have hx := chunkStart_mem (classMembers B a) hcap (chunkStart_lt hcap hi)
  exact hab ((classMembers_key ha hx).symm.trans (classMembers_key hb hx))

private theorem chunks_cover_unique {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {l : List α} {cap : ℕ} (hcap : 0 < cap) (hnd : l.Nodup) {x : α} (hx : x ∈ l) :
    ∃! C : Finset α, C ∈ listChunks l cap ∧ x ∈ C := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp hx
  have hh : l.length ≤ cap * (l.length ⌈/⌉ cap) := (ceilDiv_le_iff_le_mul hcap).mp le_rfl
  have hj : i / cap < l.length ⌈/⌉ cap := (Nat.div_lt_iff_lt_mul hcap).mpr
    (hi.trans_le (by simpa only [Nat.mul_comm] using hh))
  let j := i / cap
  let C := ((l.drop (j * cap)).take cap).toFinset
  have hd : j * cap + i % cap = i := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hpos : i % cap < ((l.drop (j * cap)).take cap).length := by
    rw [List.length_take, List.length_drop, Nat.lt_min]
    exact ⟨Nat.mod_lt _ hcap, by omega⟩
  refine ⟨C, ⟨mem_listChunks.mpr ⟨j, hj, rfl⟩, ?_⟩, ?_⟩
  · apply List.mem_toFinset.mpr
    refine List.mem_iff_getElem.mpr ⟨i % cap, hpos, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    simpa only [hd] using hx
  · intro C' hC'
    obtain ⟨j', _, rfl⟩ := mem_listChunks.mp hC'.1
    obtain ⟨u, hu, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hC'.2)
    have hucap := hu.trans_le (List.length_take_le ..)
    rw [List.getElem_take, List.getElem_drop] at he
    have heq : j' * cap + u = i := hnd.eq_of_getElem_eq _ hi (he.trans hx.symm)
    have hj' : j' = i / cap := by
      rw [← heq, Nat.mul_comm j' cap, Nat.mul_add_div hcap, Nat.div_eq_of_lt hucap, Nat.add_zero]
    rw [hj']

private theorem partition_matching_properties {B r : ℕ} {C : Finset (GridCell B)}
    (hC : C ∈ (partition B r).matchings) :
    ∃ key, ∀ c ∈ C, c ∉ (partition B r).exceptional ∧ partitionKey B c = key := by
  change C ∈ ((ordinaryCells B |>.map (partitionKey B)).eraseDups.flatMap
    (fun key => listChunks (classMembers B key) (normalizedCap B r))).toFinset at hC
  obtain ⟨key, _, hk⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hC)
  refine ⟨key, fun c hc => ?_⟩
  have hh := List.mem_filter.mp (chunks_mem_elements hk hc)
  exact ⟨(mem_ordinaryCells c).mp hh.1, of_decide_eq_true hh.2⟩

theorem partition_keys_eq {B r : ℕ} {C : Finset (GridCell B)} {c d : GridCell B}
    (hC : C ∈ (partition B r).matchings) (hc : c ∈ C) (hd : d ∈ C) :
    colouredClass (Nat.log 2 B) ((List.range (Nat.log 2 B + 1)).map greedyColours) c =
      colouredClass (Nat.log 2 B) ((List.range (Nat.log 2 B + 1)).map greedyColours) d := by
  obtain ⟨key, hk⟩ := partition_matching_properties hC
  exact (hk c hc).2.trans (hk d hd).2.symm

theorem partition_nonexceptional_of_mem {B r : ℕ} {C : Finset (GridCell B)} {c : GridCell B}
    (hC : C ∈ (partition B r).matchings) (hc : c ∈ C) :
    c ∉ (partition B r).exceptional := (partition_matching_properties hC).choose_spec c hc |>.1

theorem partition_matching_unique {B r : ℕ} {c : GridCell B}
    (hc : c ∉ (partition B r).exceptional) : ∃! C : ↥(partition B r).matchings, c ∈ C.val := by
  let k := partitionKey B c
  have hcap : 0 < normalizedCap B r := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hmem : c ∈ classMembers B k :=
    List.mem_filter.mpr ⟨(mem_ordinaryCells c).mpr hc, by simp [k]⟩
  obtain ⟨C, hC, hUnique⟩ := chunks_cover_unique hcap (classMembers_nodup B k) hmem
  have hkey : k ∈ ((ordinaryCells B).map (partitionKey B)).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨c, (mem_ordinaryCells c).mpr hc, rfl⟩
  have hC' : C ∈ (partition B r).matchings :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨k, hkey, hC.1⟩)
  refine ⟨⟨C, hC'⟩, hC.2, ?_⟩
  intro D hD
  obtain ⟨key, hk, hchunks⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp D.property)
  have hh := List.mem_filter.mp (chunks_mem_elements hchunks hD)
  have he : k = key := of_decide_eq_true hh.2
  subst key
  exact Subtype.ext (hUnique D.val ⟨hchunks, hD⟩)

theorem partition_matchingAt_of_mem {B r : ℕ} {c : GridCell B}
    {C : ↥(partition B r).matchings} (hc : c ∈ C.val) :
    (partition B r).matchingAt c = some C := by
  obtain ⟨D, _, hUnique⟩ := partition_matching_unique
    (partition_nonexceptional_of_mem C.property hc)
  cases he : (partition B r).matchingAt c with
  | none => exact (((partition B r).matchingAt_eq_none_iff c).mp he _ C.property hc).elim
  | some E => exact congrArg some ((hUnique E (Partition.matchingAt_some_mem he)).trans
      (hUnique C hc).symm)

theorem partition_matching_card_le {B r : ℕ} (hr : 0 < r) {C : Finset (GridCell B)}
    (hC : C ∈ (partition B r).matchings) : C.card ≤ r := by
  change C ∈ ((ordinaryCells B |>.map (partitionKey B)).eraseDups.flatMap
    (fun key => listChunks (classMembers B key) (normalizedCap B r))).toFinset at hC
  obtain ⟨key, _, hk⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hC)
  obtain ⟨j, _, rfl⟩ := mem_listChunks.mp hk
  exact (List.toFinset_card_le _).trans ((List.length_take_le ..).trans
    (max_le hr (min_le_left _ _)))

theorem partition_class_match {B : ℕ} {c d : GridCell B}
    (hclass : partitionClass c = partitionClass d) (hcoord : c.1 = d.1 ∨ c.2 = d.2) :
    c = d := by
  have he := congrArg Prod.fst hclass
  change c.1.val ^^^ c.2.val = d.1.val ^^^ d.2.val at he
  rcases hcoord with h | h
  · rw [h] at he
    exact Prod.ext h (Fin.ext (by simpa [← Nat.xor_assoc] using congrArg (d.1.val ^^^ ·) he))
  · rw [h] at he
    exact Prod.ext (Fin.ext (by simpa [Nat.xor_assoc] using congrArg (· ^^^ d.2.val) he)) h

theorem partition_isMatching {B r : ℕ} {C : Finset (GridCell B)}
    (hC : C ∈ (partition B r).matchings) : IsMatching C := by
  intro c hc d hd hcoord
  exact partition_class_match (congrArg Prod.fst (partition_keys_eq hC hc hd)) hcoord

private theorem chunks_large_cap {α : Type*} [DecidableEq α] (l : List α) {cap : ℕ}
    (hcap : 0 < cap) (hle : l.length ≤ cap) :
    listChunks l cap = if l.isEmpty then [] else [l.toFinset] := by
  cases l with
  | nil => simp [listChunks]
  | cons x l =>
    have hceil : (x :: l).length ⌈/⌉ cap = 1 := by
      apply Nat.le_antisymm
      · exact (ceilDiv_le_iff_le_mul hcap).mpr (by simpa using hle)
      · by_contra! h
        have hn := (ceilDiv_le_iff_le_mul hcap).mp (Nat.le_of_lt_succ h)
        simp at hn
    unfold listChunks
    rw [hceil]
    simpa only [List.range_one, List.map_cons, Nat.zero_mul, List.drop_zero, List.map_nil,
      List.isEmpty_cons, Bool.false_eq_true, ite_false] using
      congrArg (fun xs : List α => [xs.toFinset]) (List.take_of_length_le hle)

private theorem partition_chunks_eq {B r : ℕ} (hB : 0 < B) (hr : 0 < r) (key) :
    listChunks (classMembers B key) (normalizedCap B r) =
      listChunks (classMembers B key) r := by
  by_cases hrB : r ≤ B ^ 2
  · simp only [normalizedCap, min_eq_left hrB, max_eq_right (Nat.succ_le_of_lt hr)]
  · have hBr : B ^ 2 < r := Nat.lt_of_not_ge hrB
    have hb : 0 < B ^ 2 := Nat.pow_pos hB
    simp only [normalizedCap, min_eq_right hBr.le, max_eq_right (Nat.succ_le_of_lt hb)]
    rw [chunks_large_cap _ hb (classMembers_length B key),
      chunks_large_cap _ hr ((classMembers_length B key).trans hBr.le)]

/-- The coloured class keys appearing in the ordinary grid cells. -/
def partitionKeySet (B : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((ordinaryCells B).map (partitionKey B)).toFinset

theorem partitionKeySet_mem {B : ℕ} (r : ℕ) (key : (ℕ × ℕ) × ℕ) :
    key ∈ partitionKeySet B ↔
      ∃ c : GridCell B, c ∉ (partition B r).exceptional ∧ partitionKey B c = key := by
  simp only [partitionKeySet, List.mem_toFinset, List.mem_map, mem_ordinaryCells (r := r)]

private theorem classMembers_card_fiber (B : ℕ) (key : (ℕ × ℕ) × ℕ) :
    (classMembers B key).length =
      ((ordinaryCells B).toFinset.filter fun c => partitionKey B c = key).card := by
  rw [← List.toFinset_card_of_nodup (classMembers_nodup B key)]
  congr
  ext c
  simp [classMembers, and_left_comm, and_comm]

theorem partition_matchings_le_keys {B r : ℕ} (hB : 0 < B) (hr : 0 < r) :
    ((partition B r).matchings.card : ℝ) ≤
      (partitionKeySet B).card + (B : ℝ) ^ (2 : ℕ) / r := by
  let keys := ((ordinaryCells B).map (partitionKey B)).eraseDups
  let n := fun key => (classMembers B key).length
  have hkeys : keys.toFinset = partitionKeySet B := by
    ext key
    simp [keys, partitionKeySet]
  have hparts : ((partition B r).matchings.card : ℕ) =
      ∑ key ∈ partitionKeySet B, n key ⌈/⌉ r := by
    rw [Partition.matchings, List.toFinset_card_of_nodup (partition_matchingOrder_nodup B r)]
    change (keys.flatMap fun key => listChunks (classMembers B key) (normalizedCap B r)).length = _
    rw [List.length_flatMap, ← hkeys, Finset.sum_eq_multiset_sum]
    have hd : keys.toFinset.val = Multiset.ofList keys :=
      Multiset.dedup_eq_self.mpr (show (Multiset.ofList keys).Nodup from List.nodup_eraseDups)
    rw [hd]
    change ((keys.map fun a => (listChunks (classMembers B a) (normalizedCap B r)).length).sum) =
      (keys.map fun a => n a ⌈/⌉ r).sum
    congr 1
    apply List.map_congr_left
    intro a _
    rw [partition_chunks_eq hB hr]
    simp [listChunks, n]
  have hsum : (∑ key ∈ partitionKeySet B, n key) ≤ B ^ 2 := by
    have he : (∑ key ∈ partitionKeySet B, n key) = (ordinaryCells B).toFinset.card := by
      change (∑ key ∈ partitionKeySet B, (classMembers B key).length) = _
      simp_rw [classMembers_card_fiber]
      apply (Finset.card_eq_sum_card_fiberwise (f := partitionKey B) ?_).symm
      intro c hc
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_toFinset.mp hc, rfl⟩)
    rw [he]
    exact ((List.toFinset_card_le _).trans (List.length_filter_le ..)).trans_eq
      (gridCellOrder_length B)
  rw [hparts, Nat.cast_sum]
  calc
    _ ≤ ∑ key ∈ partitionKeySet B, (1 + (n key : ℝ) / r) := by
      apply Finset.sum_le_sum
      intro key _
      have hmod := Nat.mod_lt (n key) hr
      have hsplit := Nat.div_add_mod (n key) r
      have hceil : n key ⌈/⌉ r ≤ 1 + n key / r := (ceilDiv_le_iff_le_mul hr).mpr (by
        rw [Nat.mul_add, Nat.mul_one]
        omega)
      exact (by exact_mod_cast hceil : (↑(n key ⌈/⌉ r) : ℝ) ≤ 1 + ↑(n key / r)).trans
        (add_le_add_right Nat.cast_div_le _)
    _ = (partitionKeySet B).card + (∑ key ∈ partitionKeySet B, (n key : ℝ)) / r := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      gcongr
      exact_mod_cast hsum

theorem partition_matching_iff_pieces {B r : ℕ} (hB : 0 < B) (hr : 0 < r) (C : Finset (GridCell B)) :
    C ∈ (partition B r).matchings ↔
      ∃ c : GridCell B, c ∉ (partition B r).exceptional ∧
        let ordinary := (gridCellOrder B).filter fun x => decide (x ∉ (partition B r).exceptional)
        let colours := (List.range (Nat.log 2 B + 1)).map greedyColours
        let members := ordinary.filter fun d =>
          decide (colouredClass (Nat.log 2 B) colours d = colouredClass (Nat.log 2 B) colours c)
        ∃ j : Fin (members.length ⌈/⌉ r), C = ((members.drop (j.val * r)).take r).toFinset := by
  have hOrd : ((gridCellOrder B).filter fun x => decide (x ∉ (partition B r).exceptional)) =
      ordinaryCells B := by
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [partition_exceptional_iff]
  rw [hOrd]
  constructor
  · intro hC
    obtain ⟨key, hkey, hpieces⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hC)
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hkey)
    change C ∈ listChunks (classMembers B (partitionKey B c)) (normalizedCap B r) at hpieces
    rw [partition_chunks_eq hB hr] at hpieces
    obtain ⟨j, hj, he⟩ := mem_listChunks.mp hpieces
    exact ⟨c, (mem_ordinaryCells c).mp hmem, ⟨j, hj⟩, he⟩
  · rintro ⟨c, hc', j, rfl⟩
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨partitionKey B c, ?_, ?_⟩)
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c, (mem_ordinaryCells c).mpr hc', rfl⟩)
    · change _ ∈ listChunks (classMembers B (partitionKey B c)) (normalizedCap B r)
      rw [partition_chunks_eq hB hr]
      exact mem_listChunks.mpr ⟨j.val, j.isLt, rfl⟩

end Obfuscation.Bilinear

end
