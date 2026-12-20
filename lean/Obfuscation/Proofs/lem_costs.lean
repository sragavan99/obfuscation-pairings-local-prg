module

public import Obfuscation.Statements.lem_costs
public import Obfuscation.Lib.Bilinear.LayerCounting
public import Obfuscation.Lib.Bilinear.PartitionTails
public import Obfuscation.Lib.Bilinear.PartitionKeyCount

/-!
Outside Lean: Mathlib.Analysis.SpecialFunctions.Pow.Real
(`Real.rpow_neg_one`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_add`).

Proof of `lem_costs`, the storage and private-sum estimates before and at the terminal round.
-/

@[expose] public section

namespace Obfuscation.Bilinear

theorem storageCount_partition {k M m : ℕ} (s : Schedule k) (v : Step k)
    (a : Addresses k M m) (sh : Shape M) :
    (exceptionalCount s v a sh : ℝ) ≤
      2 * (s.B M v.round : ℝ) ^ (-(1 / 128) : ℝ) * sh.cellCount (s.B M v.round) ∧
    (privateSumCount s v a sh : ℝ) ≤
      ((s.B M v.round : ℝ) ^ (-(7 / 128) : ℝ) + 1 / (s.r M v : ℝ)) * sh.cellCount (s.B M v.round) := by
  have hB : s.B M v.round = 2 ^ ⌊s.beta v.round * Real.logb 2 M⌋₊ := rfl
  exact storageCount_of_partition s v a sh (partition_exceptional_count hB)
    (partition_matching_count hB (s.r_pos M v))

theorem cost_volume_lt {k M : ℕ} (s : Schedule k) (hM : 0 < M) (v : Fin k) {sh : Shape M}
    (hN : 0 < sh.cellCount (s.B M v)) :
    (sh.cellCount (s.B M v) : ℝ) / s.B M v <
      2 * (M : ℝ) ^ (-s.beta v) * sh.cellCount (s.B M v) := by
  have hpow := floorInvPow_lt hM (s.B_bounds hM v).1 (d := 1) (by norm_num)
  rw [Real.rpow_neg_one, Real.rpow_one, mul_one] at hpow
  have hNp : (0 : ℝ) < sh.cellCount (s.B M v) := by exact_mod_cast hN
  simpa [div_eq_mul_inv, mul_comm] using mul_lt_mul_of_pos_right hpow hNp

private theorem betaBefore_le_next {k : ℕ} (s : Schedule k) (v : Step k) :
    s.betaBefore v.round ≤ s.betaBefore v.next := by
  unfold Schedule.betaBefore
  rw [Schedule.prefix_next v, Finset.sum_insert]
  · exact le_add_of_nonneg_left (s.beta_nonneg v.round)
  · simp

private theorem nonfinalCost {k M m : ℕ} {α : ℝ} (δ : Setup k M m α) (s : Schedule k)
    (a : Addresses k M m) (hR : s.Populated M m δ.rounds_pos)
    (hT : s.ChargeBound α δ.rounds_pos) (v : Step k)
    (S : State M m v.round (s.B M v.round)) (hPop : S.Pop s) (hN : 0 < S.cellCount)
    (D : ℝ) (hD : D ≤ 2 * (M : ℝ) ^ (s.rho v / 2)) :
    RoundCostBound s a v S.shape D := by
  let B : ℝ := s.B M v.round
  let r : ℝ := s.r M v
  let β := s.beta v.round
  let ρ := s.rho v
  let γ := s.gammaAt v.round
  let N : ℝ := S.cellCount
  have hM : (0 : ℝ) < M := by exact_mod_cast δ.rows_pos
  have hbase : (1 : ℝ) ≤ M := by exact_mod_cast δ.rows_pos
  have hB : 0 < B := by
    change 0 < (s.B M v.round : ℝ)
    exact_mod_cast s.B_pos M v.round
  have hNp : 0 < N := by
    change 0 < (S.cellCount : ℝ)
    exact_mod_cast hN
  have hγ := le_min_iff.mp (hT.1 v)
  have hγβ := (le_min_iff.mp hγ.2).1
  have hγρ := le_min_iff.mp (le_min_iff.mp hγ.2).2
  change γ ≤ β / 128 at hγβ
  have hβ_nonneg : 0 ≤ β := s.beta_nonneg v.round
  have hγβfull : γ ≤ β := by linarith only [hγβ, hβ_nonneg]
  have hcomp {x y : ℝ} (hle : x ≤ y) : (M : ℝ) ^ (-y) ≤ (M : ℝ) ^ (-x) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hvol := cost_volume_lt s δ.rows_pos v.round hN
  have hwidth : B ≤ N := by
    dsimp [B, N]
    exact_mod_cast cells_pos_width_le S.shape hN
  have hvol1 : 1 ≤ N / B := (le_div_iff₀ hB).2 (by linarith)
  have hvolume : N / B < 2 * (M : ℝ) ^ (-γ) * N := hvol.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcomp hγβfull) (by norm_num)) hNp.le)
  have hTprefix : γ ≤ α - s.betaBefore v.round := by
    have hmono := betaBefore_le_next s v
    linarith only [hγ.1, hmono]
  have hTables := tableCount_density δ s S hPop hR
  have hLeft := leftoverCount_density δ s a v S hPop hR
  have hcounts := storageCount_partition s v a S.shape
  have hEpow : B ^ (-(1 / 128) : ℝ) < (2 : ℝ) ^ (1 / 128 : ℝ) * (M : ℝ) ^ (-β / 128) := by
    have h := floorInvPow_lt δ.rows_pos (s.B_bounds δ.rows_pos v.round).1
      (d := 1 / 128) (by norm_num)
    rw [show -s.beta v.round * (1 / 128) = -β / 128 by dsimp [β]; ring] at h
    exact h
  have hPpow : B ^ (-(7 / 128) : ℝ) < (2 : ℝ) ^ (7 / 128 : ℝ) * (M : ℝ) ^ (-7 * β / 128) := by
    have h := floorInvPow_lt δ.rows_pos (s.B_bounds δ.rows_pos v.round).1
      (d := 7 / 128) (by norm_num)
    rw [show -s.beta v.round * (7 / 128) = -7 * β / 128 by dsimp [β]; ring] at h
    exact h
  have hrInv : 1 / r < 2 * (M : ℝ) ^ (-ρ) := by
    simpa only [Real.rpow_neg_one, Real.rpow_one, mul_one, one_div] using
      floorInvPow_lt δ.rows_pos (s.r_bounds δ.rows_pos v).1 (d := 1) (by norm_num)
  change (2 < 4 * ((M : ℝ) ^ (-γ) * N) ∧ _ ∧ _ ∧ _) ∧
    D * (privateSumCount s v a S.shape : ℝ) < privateSumCostBound s M v S.cellCount ∧ _
  refine ⟨⟨by linarith only [hvol1, hvolume], ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hTables.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hcomp hTprefix) hNp.le) (by positivity))
  · change (leftoverCount s v a S.shape : ℝ) ≤ 2 * ((M : ℝ) ^ (-γ) * N)
    rw [← mul_assoc]
    exact hLeft.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcomp hγ.1) (by norm_num)) hNp.le)
  · calc
      _ ≤ 2 * B ^ (-(1 / 128) : ℝ) * N := hcounts.1
      _ < (2 * ((2 : ℝ) ^ (1 / 128 : ℝ) * (M : ℝ) ^ (-β / 128))) * N :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hEpow (by norm_num)) hNp
      _ = (2 : ℝ) ^ (1 + 1 / 128 : ℝ) * ((M : ℝ) ^ (-(β / 128)) * N) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, neg_div]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hcomp hγβ) hNp.le) (by positivity)
  · have hZ := hcounts.2
    let U := 2 * (M : ℝ) ^ (ρ / 2)
    have hU : 0 < U := by dsimp [U]; positivity
    calc
      _ ≤ U * (privateSumCount s v a S.shape : ℝ) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      _ ≤ U * ((B ^ (-(7 / 128) : ℝ) + 1 / r) * N) :=
        mul_le_mul_of_nonneg_left hZ hU.le
      _ < U * (((2 : ℝ) ^ (7 / 128 : ℝ) * (M : ℝ) ^ (-7 * β / 128) +
        2 * (M : ℝ) ^ (-ρ)) * N) := mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right (add_lt_add hPpow hrInv) hNp) hU
      _ = _ := by
        unfold privateSumCostBound
        dsimp only [U]
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        rw [show ρ / 2 - 7 * β / 128 = ρ / 2 + (-7 * β / 128) by ring,
          show -ρ / 2 = ρ / 2 + (-ρ) by ring, Real.rpow_add hM, Real.rpow_add hM]
        ring
  · have hρ₁ : ρ / 2 - 7 * β / 128 ≤ -γ := by linarith only [hγρ.1]
    have hρ₂ : -ρ / 2 ≤ -γ := by linarith only [hγρ.2]
    unfold privateSumCostBound
    change ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) * (M : ℝ) ^ (ρ / 2 - 7 * β / 128) +
      4 * (M : ℝ) ^ (-ρ / 2)) * N ≤
        ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) + 4) * ((M : ℝ) ^ (-γ) * N)
    rw [← mul_assoc, add_mul ((2 : ℝ) ^ (1 + 7 / 128 : ℝ)) 4]
    apply mul_le_mul_of_nonneg_right _ hNp.le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hρ₁) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hρ₂) (by norm_num))

private theorem finalCost {k M m : ℕ} {α : ℝ} (δ : Setup k M m α) (s : Schedule k)
    (hR : s.Populated M m δ.rounds_pos) (hT : s.ChargeBound α δ.rounds_pos)
    (S : State M m (lastRound δ.rounds_pos) (s.B M (lastRound δ.rounds_pos)))
    (hPop : S.Pop s) (hN : 0 < S.cellCount) :
    LastRoundCostBound s δ.rounds_pos m S.shape := by
  let v := lastRound δ.rounds_pos
  let B : ℝ := s.B M v
  let N : ℝ := S.cellCount
  have hbase : (1 : ℝ) ≤ M := by exact_mod_cast δ.rows_pos
  have hB : 0 < B := by
    change (0 : ℝ) < (s.B M v : ℝ)
    exact_mod_cast s.B_pos M v
  have hγ := le_min_iff.mp hT.2
  have hNp : 0 < N := by
    change 0 < (S.cellCount : ℝ)
    exact_mod_cast hN
  have hwidth : B ≤ N := by
    dsimp [B, N]
    exact_mod_cast cells_pos_width_le S.shape hN
  have hvol1 : 1 ≤ N / B := (le_div_iff₀ hB).2 (by linarith)
  have hvol : N / B < 2 * (M : ℝ) ^ (-s.gammaAt v) * N :=
    (cost_volume_lt s δ.rows_pos v hN).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hγ.2)) (by norm_num)) hNp.le)
  change 2 + N / B < 6 * ((M : ℝ) ^ (-s.gammaAt v) * N) ∧ _
  refine ⟨by linarith only [hvol1, hvol], ?_⟩
  have ht := tableCount_density δ s S hPop hR
  have hlast : k - v.val = 1 := by
    have hk := δ.rounds_pos
    change k - (k - 1) = 1
    omega
  rw [hlast, Nat.cast_one, mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hγ.1)) hNp.le) (by norm_num))

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem lem_costs : Statements.lem_costs := by
  intro k M m α δ s a _ hR hT
  exact ⟨fun v S _ hPop hN D hD => nonfinalCost δ s a hR hT v S hPop hN D hD,
    fun S _ hPop hN => finalCost δ s hR hT S hPop hN⟩

end Obfuscation

end
