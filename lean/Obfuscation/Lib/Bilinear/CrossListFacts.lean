module

public import Obfuscation.Lib.Bilinear.PartitionCrossGeometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Outside Lean: Mathlib.Data.Finset.Card (`Finset.card_bij`,
`Finset.card_erase_of_mem`, `List.toFinset_card_of_nodup`),
Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.card_biUnion`),
and Mathlib.Algebra.BigOperators.Group.Finset.Sigma (`Finset.sum_product`).

Checks the bijection from ordered cross terms to exceptional pairs with a
list entry, and the exact count and matching-cap bound it induces.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

namespace Partition

theorem crossList_nodup {B : ℕ} (P : Partition B) (c : GridCell B) : (P.crossList c).Nodup := by
  unfold crossList
  split
  · exact (List.nodup_finRange B).filter _
  · exact List.nodup_nil

theorem crossList_mem_iff {B : ℕ} (P : Partition B) (c : GridCell B) (y : Fin B) :
    y ∈ P.crossList c ↔
      c ∈ P.exceptional ∧ ∃ C ∈ P.matchings, (c.1, y) ∈ C ∧ ∃ d ∈ C, d.2 = c.2 := by
  by_cases hc : c ∈ P.exceptional <;>
    simp [Partition.crossList, hc, List.mem_finRange]

end Partition

theorem partition_crossPairs_subset {B s r : ℕ} (hB : B = 2 ^ s) :
    (partition B r).crossPairs ⊆ (partition B r).exceptional := by
  intro c hc
  obtain ⟨C, hC, d, hd, e, he, hne, rfl⟩ := ((partition B r).crossPairs_mem_iff c).mp hc
  exact (partition_cross_distances hB hC hd he hne).2.2.2.1

theorem partition_crossPair_dist {B s r : ℕ} (hB : B = 2 ^ s) {c : GridCell B}
    (hc : c ∈ (partition B r).crossPairs) : 64 * gridDistance s c ≤ 27 * s := by
  obtain ⟨C, hC, d, hd, e, he, hne, rfl⟩ := ((partition B r).crossPairs_mem_iff c).mp hc
  obtain ⟨_, h₁, h₂, _, _⟩ := partition_cross_distances hB hC hd he hne
  omega

theorem column_mem_crossList_of_crossTerm {B s r : ℕ} (hB : B = 2 ^ s)
    {c d : GridCell B} (h : (c, d) ∈ (partition B r).crossTerms) :
    d.2 ∈ (partition B r).crossList (d.1, c.2) := by
  let P := partition B r
  obtain ⟨hne, C, hC, hc, hd⟩ := (Finset.mem_filter.mp h).2
  exact (P.crossList_mem_iff _ _).mpr
    ⟨(partition_cross_distances hB hC hc hd hne).2.2.2.1, C, hC, hd, c, hc, rfl⟩

theorem exists_crossTerm_of_mem_crossList {B r : ℕ} {c : GridCell B} {y : Fin B}
    (h : y ∈ (partition B r).crossList c) :
    ∃ d : GridCell B, d.2 = c.2 ∧ (d, (c.1, y)) ∈ (partition B r).crossTerms := by
  obtain ⟨he, C, hC, hy, d, hd, hd₂⟩ := ((partition B r).crossList_mem_iff c y).mp h
  have hne : d ≠ (c.1, y) := by
    intro h
    have h₁ := congrArg (fun p : GridCell B => p.1) h
    have hc : d = c := Prod.ext h₁ hd₂
    exact partition_nonexceptional_of_mem hC (hc ▸ hd) he
  exact ⟨d, hd₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, C, hC, hd, hy⟩⟩

theorem partition_crossTerms_inj {B r : ℕ} {c d c' d' : GridCell B}
    (h : (c, d) ∈ (partition B r).crossTerms) (h' : (c', d') ∈ (partition B r).crossTerms)
    (hd : d = d') (hc₂ : c.2 = c'.2) : (c, d) = (c', d') := by
  subst d'
  obtain ⟨_, C, hC, hc, hd⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨_, D, hD, hc', hd'⟩ := (Finset.mem_filter.mp h').2
  have he := (partition_matchingAt_of_mem (C := ⟨C, hC⟩) hd).symm.trans
    (partition_matchingAt_of_mem (C := ⟨D, hD⟩) hd')
  have hcd : C = D := congrArg Subtype.val (Option.some.inj he)
  subst D
  exact Prod.ext (partition_isMatching hC c hc c' hc' (Or.inr hc₂)) rfl

theorem partition_crossList_bijOn {B s r : ℕ} (hB : B = 2 ^ s) :
    let P := partition B r
    Set.BijOn (fun (p : GridCell B × GridCell B) => (p.2.1, p.1.2, p.2.2))
      (P.crossTerms : Set (GridCell B × GridCell B))
      { t : Fin B × Fin B × Fin B |
        (t.1, t.2.1) ∈ P.exceptional ∧ t.2.2 ∈ P.crossList (t.1, t.2.1) } := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hl := column_mem_crossList_of_crossTerm hB hp
    exact ⟨((Partition.crossList_mem_iff (partition B r) _ _).mp hl).1, hl⟩
  · rintro ⟨c, d⟩ h ⟨c', d'⟩ h' e
    simp only [Prod.mk.injEq] at e
    exact partition_crossTerms_inj h h' (Prod.ext e.1 e.2.2) e.2.1
  · rintro ⟨x, y, z⟩ ⟨_, hz⟩
    obtain ⟨d, hd, hterm⟩ := exists_crossTerm_of_mem_crossList hz
    exact ⟨(d, (x, z)), hterm, congrArg (fun j => (x, j, z)) hd⟩

theorem partition_crossPairs_iff_list {B s r : ℕ} (hB : B = 2 ^ s) (c : GridCell B) :
    c ∈ (partition B r).crossPairs ↔ c ∈ (partition B r).exceptional ∧
      (partition B r).crossList c ≠ [] := by
  let P := partition B r
  constructor
  · intro hc
    obtain ⟨⟨d, e⟩, hp, rfl⟩ := Finset.mem_image.mp hc
    have hl := column_mem_crossList_of_crossTerm hB hp
    exact ⟨(P.crossList_mem_iff _ _).mp hl |>.1, fun he => by simp [he] at hl⟩
  · rintro ⟨_, hne⟩
    obtain ⟨y, hy⟩ : ∃ y, y ∈ P.crossList c := by
      by_contra! h
      exact hne (List.eq_nil_iff_forall_not_mem.mpr h)
    obtain ⟨d, hd, ht⟩ := exists_crossTerm_of_mem_crossList hy
    exact Finset.mem_image.mpr ⟨(d, (c.1, y)), ht, Prod.ext rfl hd⟩

private theorem partition_matching_disjoint {B r : ℕ} :
    ((partition B r).matchings : Set (Finset (GridCell B))).PairwiseDisjoint id := by
  intro C hC D hD hne
  apply Finset.disjoint_left.mpr
  intro c hc hd
  have he := (partition_matchingAt_of_mem (C := ⟨C, hC⟩) hc).symm.trans
    (partition_matchingAt_of_mem (C := ⟨D, hD⟩) hd)
  exact hne (congrArg Subtype.val (Option.some.inj he))

theorem partition_orderedPairs_bound {B r : ℕ} (hr : 0 < r) :
    (∑ C ∈ (partition B r).matchings, C.card * (C.card - 1)) ≤ (r - 1) * B ^ 2 := by
  calc
    _ ≤ ∑ C ∈ (partition B r).matchings, C.card * (r - 1) := by
      apply Finset.sum_le_sum
      intro C hC
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (partition_matching_card_le hr hC) 1)
    _ = (r - 1) * ((partition B r).matchings.biUnion id).card := by
      rw [Finset.card_biUnion partition_matching_disjoint, ← Finset.sum_mul, Nat.mul_comm]
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      simpa [Fintype.card_prod, pow_two] using
        Finset.card_le_univ ((partition B r).matchings.biUnion id))

private def orderedPairs {α : Type*} [DecidableEq α] (C : Finset α) : Finset (α × α) :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2

private theorem orderedPairs_card {α : Type*} [DecidableEq α] (C : Finset α) :
    (orderedPairs C).card = C.card * (C.card - 1) := by
  rw [orderedPairs, Finset.card_filter, Finset.sum_product, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.card_filter]
  have he : C.filter (fun y => x ≠ y) = C.erase x := by
    ext y
    simp [ne_comm, and_comm]
  rw [he, Finset.card_erase_of_mem hx]

private theorem crossTerms_card {B r : ℕ} :
    (partition B r).crossTerms.card = ∑ C ∈ (partition B r).matchings, C.card * (C.card - 1) := by
  let P := partition B r
  have he : P.crossTerms = P.matchings.biUnion orderedPairs := by
    ext p
    simp only [Partition.crossTerms, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, orderedPairs, Finset.mem_product]
    tauto
  rw [show (partition B r).crossTerms = _ from he, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun C _ => orderedPairs_card C
  · intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro p hp hz
    exact Finset.disjoint_left.mp (partition_matching_disjoint hC hD hne)
      ((Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      ((Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)

theorem partition_crossList_sum {B s r : ℕ} (hB : B = 2 ^ s) :
    (∑ c ∈ (partition B r).exceptional, ((partition B r).crossList c).length) =
      (∑ C ∈ (partition B r).matchings, C.card * (C.card - 1)) := by
  let P := partition B r
  let fibres := fun c : GridCell B => {c} ×ˢ (P.crossList c).toFinset
  let T := P.exceptional.biUnion fibres
  have hT (p : GridCell B × Fin B) : p ∈ T ↔
      p.1 ∈ P.exceptional ∧ p.2 ∈ P.crossList p.1 := by
    constructor
    · intro hp
      obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨he, hy⟩ := Finset.mem_product.mp hp
      have he' := Finset.mem_singleton.mp he
      exact ⟨he' ▸ hc, List.mem_toFinset.mp (he' ▸ hy)⟩
    · rintro ⟨hc, hy⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, hc, Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _, List.mem_toFinset.mpr hy⟩⟩
  have hc : P.crossTerms.card = T.card := by
    apply Finset.card_bij (fun p _ => ((p.2.1, p.1.2), p.2.2))
    · intro p hp
      have hl := column_mem_crossList_of_crossTerm hB hp
      exact (hT _).mpr ⟨(P.crossList_mem_iff _ _).mp hl |>.1, hl⟩
    · rintro ⟨c, d⟩ h ⟨c', d'⟩ h' e
      simp only [Prod.mk.injEq] at e
      exact partition_crossTerms_inj h h' (Prod.ext e.1.1 e.2) e.1.2
    · rintro ⟨c, z⟩ h
      obtain ⟨d, hd, ht⟩ := exists_crossTerm_of_mem_crossList ((hT _).mp h).2
      exact ⟨(d, (c.1, z)), ht, Prod.ext (Prod.ext rfl hd) rfl⟩
  rw [crossTerms_card] at hc
  change (∑ c ∈ P.exceptional, (P.crossList c).length) = _
  rw [hc]
  unfold T
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro c _
    simp [fibres, List.toFinset_card_of_nodup (P.crossList_nodup c)]
  · intro c _ d _ hne
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp hp1).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hp2).1))

end Obfuscation.Bilinear

end
