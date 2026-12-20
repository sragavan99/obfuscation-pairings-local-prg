module

public import Obfuscation.Statements.lem_cross_descent
public import Obfuscation.Lib.Bilinear.ChildShapeFacts
public import Obfuscation.Lib.Bilinear.LayerCounting
public import Obfuscation.Lib.Bilinear.PartitionTails
public import Obfuscation.Lib.Bilinear.RebucketFacts

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Group.Finset.Sigma (`Fintype.sum_prod_type`);
Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_subset`, `Finset.sum_filter`);
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`, `Real.rpow_two`).

Checks the exact subtraction-child cell count and the matching-cap and
padding estimates for that count.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m B B' r d : ℕ}

private theorem segmentCount_zero {P : Partition B} {c : GridCell B}
    (hc : P.crossList c = []) : P.segmentCount c B' = 0 := by
  simp [Partition.segmentCount, hc]

private theorem crossSegments_sum (P : Partition B) (B' : ℕ) :
    (∑ x : Fin B, crossBucketsPerOriginal P B' x) =
      ∑ c ∈ P.exceptional, P.segmentCount c B' := by
  unfold crossBucketsPerOriginal
  rw [← Fintype.sum_prod_type (fun c : GridCell B => P.segmentCount c B')]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  apply segmentCount_zero
  simp [Partition.crossList, hc]

theorem crossShape_cellCount (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B)
    (B' : ℕ) :
    (crossRawShape sh addr P B').reduce.cellCount B' =
      (grids sh addr B).card * B' * (∑ c ∈ P.exceptional, P.segmentCount c B') := by
  rw [Shape.cellCount_reduce, grids_card_sum, ← crossSegments_sum]
  let f := fun p : sh.History × Fin B =>
    (splitRows sh addr B p).card * (sh.buckets p.1 * crossBucketsPerOriginal P B' p.2)
  change B' * (∑ h : Fin (sh.historyCount * B), f (finProdFinEquiv.symm h)) = _
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [f, splitRows_card]
  ac_rfl

private theorem crossSegments_bound (hB : B = 2 ^ d) (hr : 0 < r) (B' : ℕ) :
    B' * (∑ c ∈ (partition B r).exceptional, (partition B r).segmentCount c B') ≤
      (r - 1) * B ^ 2 + (B' - 1) * (partition B r).crossPairs.card := by
  let P := partition B r
  change B' * (∑ c ∈ P.exceptional, P.segmentCount c B') ≤ (r - 1) * B ^ 2 + (B' - 1) * P.crossPairs.card
  have hfilter :
      P.exceptional.filter (· ∈ P.crossPairs) = P.crossPairs :=
    Finset.ext fun c => by
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hc => ⟨partition_crossPairs_subset hB hc, hc⟩⟩
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ c ∈ P.exceptional, ((P.crossList c).length + if c ∈ P.crossPairs then B' - 1 else 0) := by
      apply Finset.sum_le_sum
      intro c hc
      split
      · rw [Nat.mul_comm]
        exact ceilDiv_mul_le_add_pred _ _
      · rename_i hn
        have hL : P.crossList c = [] := by
          by_contra he
          exact hn ((partition_crossPairs_iff_list hB c).mpr ⟨hc, he⟩)
        simp [hL, segmentCount_zero hL]
    _ = (∑ c ∈ P.exceptional, (P.crossList c).length) + (B' - 1) * P.crossPairs.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_right ((partition_crossList_sum hB).trans_le (partition_orderedPairs_bound hr)) _

theorem crossCounts_actual (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round (s.B M ν.round)) : CrossCounts s ν a S := by
  let B := s.B M ν.round
  let B' := s.B M ν.next
  let r := s.r M ν
  let P := partition B r
  let G := (grids S.shape (a ν.round) B).card
  have hB : B = 2 ^ ⌊s.beta ν.round * Real.logb 2 M⌋₊ := rfl
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast s.B_pos M ν.round
  have hr : 0 < r := s.r_pos M ν
  have hexact : (crossChild s ν a S).cellCount =
      G * B' * (∑ c ∈ P.exceptional, P.segmentCount c B') :=
    crossShape_cellCount S.shape (a ν.round) P B'
  refine ⟨hexact, ?_, ?_⟩
  · change (crossChild s ν a S).cellCount ≤ G * ((r - 1) * B ^ 2 + (B' - 1) * P.crossPairs.card)
    rw [hexact, Nat.mul_assoc]
    exact Nat.mul_le_mul_left G (crossSegments_bound hB hr B')
  · change (↑(G * ((r - 1) * B ^ 2 + (B' - 1) * P.crossPairs.card) : ℕ) : ℝ) ≤
      ((r : ℝ) - 1 + (B' : ℝ) * (B : ℝ) ^ (-(1 : ℝ) / 64)) * S.cellCount
    have hGrid : (G : ℝ) * (B : ℝ) ^ (2 : ℕ) ≤ (S.cellCount : ℝ) := by
      exact_mod_cast gridCount_mul_sq_le s ν a S.shape
    have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hB' : ((B' - 1 : ℕ) : ℝ) ≤ B' := by exact_mod_cast Nat.sub_le B' 1
    have hPad := mul_le_mul hB' (partition_crossPairs_count hB (r := r))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hr, Nat.cast_one]
    calc
      _ ≤ (G : ℝ) * (((r : ℝ) - 1) * (B : ℝ) ^ (2 : ℕ) +
        (B' : ℝ) * (B : ℝ) ^ ((2 : ℝ) - 1 / 64)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hPad _) (Nat.cast_nonneg _)
      _ = ((r : ℝ) - 1 + (B' : ℝ) * (B : ℝ) ^ (-(1 : ℝ) / 64)) *
          ((G : ℝ) * (B : ℝ) ^ (2 : ℕ)) := by
        rw [show (2 : ℝ) - 1 / 64 = 2 + -(1 : ℝ) / 64 by ring,
          Real.rpow_add hBpos, Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGrid (by positivity)

end Obfuscation.Bilinear

end
