module

public import Obfuscation.Defs.Bilinear.LayerCounts
public import Obfuscation.Lib.Bilinear.Floors

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`Finset.card_biUnion_le`, `Finset.sum_card_fiberwise_eq_card_filter`),
Mathlib.Data.Fintype.BigOperators (`Fintype.sum_sigma`), and
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`, `Real.div_rpow`, `Real.rpow_lt_rpow_of_neg`).

Checks the shape and population estimates in lem:layer, lem:history-rows and lem:costs.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ}

theorem rowClass_card_sum (sh : Shape M) (a : Fin M → Fin m) (h : sh.History) :
    (∑ addr : Fin m, (rowClass sh a h addr).card) = (sh.rows h).card := by
  simpa [rowClass] using Finset.sum_card_fiberwise_eq_card_filter
    (sh.rows h) (Finset.univ : Finset (Fin m)) a

theorem rowGroups_card (sh : Shape M) (a : Fin M → Fin m) (B : ℕ) (h : sh.History) :
    (rowGroups sh a B h).card = ∑ addr : Fin m, (rowClass sh a h addr).card / B := by
  rw [rowGroups, Finset.card_univ, Fintype.card_sigma]
  simp

theorem rowGroups_card_mul_le (sh : Shape M) (a : Fin M → Fin m) (B : ℕ) (h : sh.History) :
    (rowGroups sh a B h).card * B ≤ (sh.rows h).card := by
  rw [rowGroups_card, Finset.sum_mul, ← rowClass_card_sum sh a h]
  exact Finset.sum_le_sum fun addr _ => Nat.div_mul_le_self _ _

theorem rowGroups_card_lower (sh : Shape M) (a : Fin M → Fin m) {B : ℕ} (hB : 0 < B)
    (h : sh.History) :
    (sh.rows h).card ≤ ((rowGroups sh a B h).card + m) * B := by
  rw [rowGroups_card, add_mul, Finset.sum_mul, ← rowClass_card_sum sh a h]
  have hterm (addr : Fin m) :
      (rowClass sh a h addr).card ≤ (rowClass sh a h addr).card / B * B + B := by
    have hmod := Nat.mod_lt (rowClass sh a h addr).card hB
    have hdiv := Nat.div_add_mod (rowClass sh a h addr).card B
    rw [Nat.mul_comm B] at hdiv
    omega
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum
      (fun addr (_ : addr ∈ (Finset.univ : Finset (Fin m))) => hterm addr)

theorem leftoverRows_card_le (sh : Shape M) (a : Fin M → Fin m) {B : ℕ} (hB : 0 < B)
    (h : sh.History) : (leftoverRows sh a B h).card ≤ m * B := by
  unfold leftoverRows
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _addr : Fin m, B := Finset.sum_le_sum fun addr _ => by
      let rows := rowClass sh a h addr
      calc
        (leftoverClass sh a B h addr).card ≤ (rows.sort (· ≤ ·) |>.drop (rows.card / B * B)).length := by
          unfold leftoverClass
          exact List.toFinset_card_le (rows.sort (· ≤ ·) |>.drop (rows.card / B * B))
        _ = rows.card % B := by
          rw [List.length_drop, Finset.length_sort]
          have hdiv := Nat.div_add_mod rows.card B
          rw [Nat.mul_comm B] at hdiv
          omega
        _ ≤ B := (Nat.mod_lt _ hB).le
    _ = _ := by simp

theorem gridCount_mul_sq_le (s : Schedule k) (v : Step k) (a : Addresses k M m)
    (sh : Shape M) : gridCount s v a sh * s.B M v.round ^ 2 ≤ sh.cellCount (s.B M v.round) := by
  let B := s.B M v.round
  let addr := a v.round
  have hgrid : gridCount s v a sh = ∑ h : sh.History, sh.buckets h * (rowGroups sh addr B h).card := by
    rw [gridCount, grids, Finset.card_univ, Fintype.card_sigma, Fintype.sum_sigma]
    simp [rowGroups, B, addr]
  rw [hgrid, Shape.cellCount, Shape.rowBucketCount, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have hmul := Nat.mul_le_mul_left (B * sh.buckets h) (rowGroups_card_mul_le sh addr B h)
  dsimp only [B, addr] at *
  convert hmul using 1 <;> ring

theorem rowBucketCount_eq_div (sh : Shape M) {B : ℕ} (hB : 0 < B) :
    sh.rowBucketCount = sh.cellCount B / B := by
  simp [Shape.cellCount, Nat.mul_div_cancel_left _ hB]

theorem Schedule.populationLoss_le (s : Schedule k) (hk : 0 < k) (v : Fin k) :
    s.populationLoss M m v ≤ k * m * s.pi M (lastRound hk) := by
  unfold Schedule.populationLoss
  calc
    _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Step k => u.round < v),
        m * s.pi M (lastRound hk) := by
      apply Finset.sum_le_sum
      intro u _
      apply Nat.mul_le_mul_left
      apply s.pi_mono
      change u.val + 1 ≤ k - 1
      have := u.isLt
      omega
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le _ _).trans (by simp)

theorem Schedule.populationHalf (s : Schedule k) (hk : 0 < k) (hR : s.Populated M m hk) (v : Fin k) :
    (M : ℝ) / 2 ≤ (M : ℝ) - (s.populationLoss M m v : ℝ) := by
  have h : (s.populationLoss M m v : ℝ) ≤ (k : ℝ) * m * s.pi M (lastRound hk) := by
    exact_mod_cast s.populationLoss_le hk v
  unfold Schedule.Populated at hR
  linarith

theorem Schedule.statePopulationHalf (s : Schedule k) (hk : 0 < k) (hR : s.Populated M m hk)
    {v : Fin k} (S : State M m v (s.B M v)) (hPop : S.Pop s) :
    ∀ h : S.shape.History, (M : ℝ) / 2 ≤ ((S.shape.rows h).card : ℝ) * s.pi M v := by
  have hhalf := s.populationHalf hk hR v
  have hloss : s.populationLoss M m v ≤ M := by
    exact_mod_cast (show (s.populationLoss M m v : ℝ) ≤ M by linarith)
  intro h
  have hv := hPop h
  have hc : ((M - s.populationLoss M m v : ℕ) : ℝ) ≤
      ((S.shape.rows h).card : ℝ) * s.pi M v := by exact_mod_cast hv
  rw [Nat.cast_sub hloss] at hc
  exact hhalf.trans hc

theorem populationRowGroups (s : Schedule k) (hk : 0 < k) (hm : 0 < m)
    (a : Addresses k M m) (v : Step k) (S : State M m v.round (s.B M v.round))
    (hPop : S.Pop s) (hR : s.Populated M m hk) :
    ∀ h : S.shape.History, (rowGroups S.shape (a v.round) (s.B M v.round) h).Nonempty := by
  intro h
  apply Finset.card_pos.mp
  have hp := s.statePopulationHalf hk hR S hPop h
  have hfinal : v.next ≤ lastRound hk := by
    change v.val + 1 ≤ k - 1
    have := v.isLt
    omega
  have hpnext : (s.pi M v.next : ℝ) ≤ s.pi M (lastRound hk) := by
    exact_mod_cast s.pi_mono hfinal
  have hpi : 0 < s.pi M v.next :=
    Finset.prod_pos fun u _ => s.B_pos M u
  have hpiRound : (0 : ℝ) < s.pi M v.round := by
    exact_mod_cast (Finset.prod_pos fun u (_ : u ∈ Finset.univ.filter
      (fun t : Fin k => t < v.round)) => s.B_pos M u)
  have hk2 : (2 : ℝ) ≤ k := by
    exact_mod_cast (show 2 ≤ k by have := v.isLt; omega)
  have hpos : (0 : ℝ) < m * s.pi M v.next := by positivity
  have hle : (m : ℝ) * s.pi M v.next ≤ m * s.pi M (lastRound hk) :=
    mul_le_mul_of_nonneg_left hpnext (by positivity)
  have htwice := mul_le_mul hk2 hle (by positivity) (by positivity : (0 : ℝ) ≤ k)
  have hgt : (m : ℝ) * s.pi M v.next < ((S.shape.rows h).card : ℝ) * s.pi M v.round := by
    unfold Schedule.Populated at hR
    nlinarith only [htwice, hpos, hR, hp]
  rw [s.pi_next v, Nat.cast_mul] at hgt
  have hrows : m * s.B M v.round < (S.shape.rows h).card := by
    have hgt' : ((m * s.B M v.round : ℕ) : ℝ) * s.pi M v.round <
        ((S.shape.rows h).card : ℝ) * s.pi M v.round := by
      push_cast
      nlinarith only [hgt]
    exact_mod_cast (lt_of_mul_lt_mul_right hgt' hpiRound.le)
  have hbound := rowGroups_card_lower S.shape (a v.round) (s.B_pos M v.round) h
  by_contra! hz
  have he : (rowGroups S.shape (a v.round) (s.B M v.round) h).card = 0 := by omega
  simp only [he, zero_add] at hbound
  exact (not_lt_of_ge hbound) hrows

private theorem populationBucketCount (sh : Shape M) (pi : ℕ)
    (hPop : ∀ h : sh.History, (M : ℝ) / 2 ≤ ((sh.rows h).card : ℝ) * pi) :
    (M : ℝ) / 2 * (sh.bucketCount : ℝ) ≤ (pi : ℝ) * sh.rowBucketCount := by
  unfold Shape.bucketCount Shape.rowBucketCount
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => by
    calc
      _ ≤ (((sh.rows h).card : ℝ) * pi) * sh.buckets h :=
        mul_le_mul_of_nonneg_right (hPop h) (by positivity)
      _ = _ := by ring

theorem tableCount_popBound (s : Schedule k) (hM : 0 < M) (hk : 0 < k)
    {v : Fin k} (S : State M m v (s.B M v)) (hPop : S.Pop s)
    (hR : s.Populated M m hk) :
    (tableCount S.shape v m (s.B M v) : ℝ) ≤
      (2 * (k - v.val : ℕ) * m * s.pi M v / (M : ℝ)) * S.cellCount := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hb := populationBucketCount S.shape (s.pi M v) (s.statePopulationHalf hk hR S hPop)
  have h := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤
    ((k - v.val : ℕ) : ℝ) * m * s.B M v by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hM').2
  simp only [tableCount, Shape.cellCount, Nat.cast_mul]
  linarith only [h]

theorem leftoverCount_popBound (s : Schedule k) (hM : 0 < M) (hk : 0 < k)
    (a : Addresses k M m) (v : Step k) (S : State M m v.round (s.B M v.round))
    (hPop : S.Pop s) (hR : s.Populated M m hk) :
    (leftoverCount s v a S.shape : ℝ) ≤
      (2 * m * s.pi M v.next / (M : ℝ)) * S.cellCount := by
  let B := s.B M v.round
  let sh := S.shape
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hb := populationBucketCount sh (s.pi M v.round) (s.statePopulationHalf hk hR S hPop)
  have hleft : leftoverCount s v a sh ≤ B * (m * B * sh.bucketCount) := by
    unfold leftoverCount leftoverCellCount Shape.bucketCount
    apply Nat.mul_le_mul_left B
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => Nat.mul_le_mul_right _
      (leftoverRows_card_le sh (a v.round) (s.B_pos M v.round) h)
  have hleft' : (leftoverCount s v a sh : ℝ) ≤
      (B : ℝ) * (m * (B : ℝ) * (sh.bucketCount : ℝ)) := by exact_mod_cast hleft
  have h := mul_le_mul_of_nonneg_left hb
    (show (0 : ℝ) ≤ 2 * m * (B : ℝ) * (B : ℝ) by positivity)
  rw [show S.cellCount = B * sh.rowBucketCount from rfl, Nat.cast_mul, s.pi_next v, Nat.cast_mul]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hM').2
  have hleftM := mul_le_mul_of_nonneg_right hleft' hM'.le
  linarith only [h, hleftM]

theorem density_mul_pi (s : Schedule k) {α : ℝ} (hM : 0 < M)
    (hdens : (m : ℝ) ≤ (M : ℝ) ^ (1 - α)) (v : Fin k) :
    (m : ℝ) * s.pi M v / (M : ℝ) ≤ (M : ℝ) ^ (-(α - s.betaBefore v)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  apply (div_le_iff₀ hM').2
  calc
    _ ≤ (M : ℝ) ^ (1 - α) * (M : ℝ) ^ s.betaBefore v :=
      mul_le_mul hdens (s.pi_le hM v) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hM', ← Real.rpow_add_one hM'.ne']
      congr 1
      ring

theorem tableCount_density {α : ℝ} (δ : Setup k M m α) (s : Schedule k)
    {v : Fin k} (S : State M m v (s.B M v)) (hPop : S.Pop s)
    (hR : s.Populated M m δ.rounds_pos) :
    (tableCount S.shape v m (s.B M v) : ℝ) ≤
      2 * (k - v.val : ℕ) * ((M : ℝ) ^ (-(α - s.betaBefore v)) * S.cellCount) := by
  have h := tableCount_popBound s δ.rows_pos δ.rounds_pos S hPop hR
  calc
    _ ≤ _ := h
    _ = 2 * (k - v.val : ℕ) * (((m : ℝ) * s.pi M v / (M : ℝ)) * S.cellCount) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (density_mul_pi s δ.rows_pos δ.density v) (by positivity))
      (by positivity)

theorem leftoverCount_density {α : ℝ} (δ : Setup k M m α) (s : Schedule k)
    (a : Addresses k M m) (v : Step k) (S : State M m v.round (s.B M v.round))
    (hPop : S.Pop s) (hR : s.Populated M m δ.rounds_pos) :
    (leftoverCount s v a S.shape : ℝ) ≤
      2 * (M : ℝ) ^ (-(α - s.betaBefore v.next)) * S.cellCount := by
  have h := leftoverCount_popBound s δ.rows_pos δ.rounds_pos a v S hPop hR
  calc
    _ ≤ _ := h
    _ = 2 * ((m : ℝ) * s.pi M v.next / (M : ℝ)) * S.cellCount := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density_mul_pi s δ.rows_pos δ.density v.next) (by norm_num))
      (by positivity)

theorem storageCount_of_partition (s : Schedule k) (v : Step k) (a : Addresses k M m)
    (sh : Shape M)
    (hE : ((roundPartition (M := M) s v).exceptional.card : ℝ) ≤
      2 * (s.B M v.round : ℝ) ^ ((2 : ℝ) - 1 / 128))
    (hP : (matchingCount s v M : ℝ) ≤
      (s.B M v.round : ℝ) ^ ((2 : ℝ) - 7 / 128) + (s.B M v.round : ℝ) ^ (2 : ℕ) / s.r M v) :
    (exceptionalCount s v a sh : ℝ) ≤
      2 * (s.B M v.round : ℝ) ^ (-(1 / 128) : ℝ) * sh.cellCount (s.B M v.round) ∧
    (privateSumCount s v a sh : ℝ) ≤
      ((s.B M v.round : ℝ) ^ (-(7 / 128) : ℝ) + 1 / (s.r M v : ℝ)) * sh.cellCount (s.B M v.round) := by
  let G : ℝ := gridCount s v a sh
  let B : ℝ := s.B M v.round
  have hB : 0 < B := by
    change 0 < (s.B M v.round : ℝ)
    exact_mod_cast s.B_pos M v.round
  have hG : G * B ^ (2 : ℕ) ≤ (sh.cellCount (s.B M v.round) : ℝ) := by
    dsimp [G, B]
    exact_mod_cast gridCount_mul_sq_le s v a sh
  constructor
  · unfold exceptionalCount
    rw [Nat.cast_mul]
    calc
      _ ≤ G * (2 * B ^ ((2 : ℝ) - 1 / 128)) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (2 * B ^ (-(1 / 128) : ℝ)) * (G * B ^ (2 : ℕ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hB, Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  · unfold privateSumCount
    rw [Nat.cast_mul]
    calc
      _ ≤ G * (B ^ ((2 : ℝ) - 7 / 128) + B ^ (2 : ℕ) / s.r M v) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (B ^ (-(7 / 128) : ℝ) + 1 / (s.r M v : ℝ)) * (G * B ^ (2 : ℕ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hB, Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

theorem cells_pos_width_le (sh : Shape M) {B : ℕ} (hN : 0 < sh.cellCount B) :
    B ≤ sh.cellCount B := by
  rw [Shape.cellCount]
  have hp : 1 ≤ sh.rowBucketCount := by
    by_contra! h
    have he : sh.rowBucketCount = 0 := by omega
    simp [Shape.cellCount, he] at hN
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left B hp

theorem floorInvPow_lt {M : ℕ} (hM : 0 < M) {E B d : ℝ}
    (hB : (M : ℝ) ^ E / 2 < B) (hd : 0 < d) :
    B ^ (-d) < (2 : ℝ) ^ d * (M : ℝ) ^ (-E * d) := by
  have hM' : (0 : ℝ) ≤ M := by positivity
  calc
    _ < ((M : ℝ) ^ E / 2) ^ (-d) :=
      Real.rpow_lt_rpow_of_neg (by positivity) hB (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, ← Real.rpow_mul hM']
      rw [show E * -d = -E * d by ring]
      ring

end Obfuscation.Bilinear

end
