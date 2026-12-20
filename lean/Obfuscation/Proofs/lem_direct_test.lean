module

public import Obfuscation.Statements.lem_direct_test
public import Obfuscation.Lib.Bilinear.ConstructionWeights

/-!
Outside Lean: Init.Data.Nat.Power2.Bitwise (`Nat.and_sub_one_eq_zero_iff_isPowerOfTwo`),
Mathlib.Analysis.SpecialFunctions.Log.Base (`Real.logb_lt_logb_iff`,
`Real.rpow_logb`), Mathlib.Data.Nat.Prime.Basic (`Nat.dvd_prime_pow`),
Mathlib.NumberTheory.Real.Irrational (`irrational_ratCast_mul_iff`), and
Mathlib.Algebra.Order.Floor.Div (`ceilDiv_le_iff_le_smul`).

Proof of `lem_direct_test`, including the power-of-two tie.
-/

@[expose] public section

namespace Obfuscation.Bilinear

private theorem powerOfTwo_eq_log2 {n : ℕ} (h : n.isPowerOfTwo) : n = 2 ^ n.log2 := by
  have hne := (Nat.pos_of_isPowerOfTwo h).ne'
  have hmask := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hne).mpr h
  by_contra hdiff
  obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff hne).mp rfl
  have hprev : n - 1 ≠ 0 := by
    have : 1 ≤ 2 ^ n.log2 := pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  have hlog : (n - 1).log2 = n.log2 := (Nat.log2_eq_iff hprev).mpr ⟨by omega, by omega⟩
  have hbit : (n &&& (n - 1)).testBit n.log2 = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨Nat.testBit_log2 hne, hlog ▸ Nat.testBit_log2 hprev⟩
  rw [hmask, Nat.zero_testBit] at hbit
  contradiction

private theorem logb_two_pow (e : ℕ) : Real.logb 2 ((2 : ℝ) ^ e) = e := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

private theorem logb_two_irrational {n : ℕ} (hn : 0 < n) (h : ¬ n.isPowerOfTwo) :
    Irrational (Real.logb 2 n) := by
  rintro ⟨q, hq⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) ≤ (q : ℝ) := hq ▸
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hqR)
  have hnumR : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hratio : Real.logb 2 n = (q.num.toNat : ℝ) / q.den := by
    rw [← hq, Rat.cast_def, hnumR]
  have hlog : Real.logb 2 ((n : ℝ) ^ q.den) = Real.logb 2 ((2 : ℝ) ^ q.num.toNat) := by
    rw [logb_two_pow, Real.logb_pow, hratio]
    have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
    field_simp
  have heq : (n : ℝ) ^ q.den = (2 : ℝ) ^ q.num.toNat := by
    have hpow := congrArg (fun x : ℝ => (2 : ℝ) ^ x) hlog
    simpa only [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (pow_pos hnR _), Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) (pow_pos (by norm_num : (0 : ℝ) < 2) _)] using hpow
  have hnat : n ^ q.den = 2 ^ q.num.toNat := by exact_mod_cast heq
  have hdvd : n ∣ 2 ^ q.num.toNat := hnat ▸ dvd_pow_self n q.den_pos.ne'
  obtain ⟨e, _, he⟩ := Nat.dvd_prime_pow Nat.prime_two |>.1 hdvd
  apply h
  rw [he, ← Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by positivity),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

private theorem ceil_nat_div (n d : ℕ) (hd : 0 < d) :
    ⌈(n : ℝ) / (d : ℝ)⌉ = ((n ⌈/⌉ d : ℕ) : ℤ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Int.natCast_ceil_eq_ceil (div_nonneg (Nat.cast_nonneg n) hdR.le)]
  congr 1
  apply eq_of_forall_ge_iff
  intro z
  rw [Nat.ceil_le, div_le_iff₀ hdR, ceilDiv_le_iff_le_smul hd, smul_eq_mul]
  norm_cast
  rw [mul_comm]

private theorem threshold_scale {k a : ℕ} {α : ℝ} (hα : 0 < α) (ha : 1 / α = (a : ℝ)) :
    directThresholdScale k α =
      (↑(constructionWeightTotal k * a) : ℝ) / (↑(3 ^ (k - 1) : ℕ) : ℝ) := by
  unfold directThresholdScale
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← ha]
  have hp : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
  field_simp

private theorem threshold_power_of_two {k a e : ℕ} {α : ℝ} (hα : 0 < α)
    (ha : 1 / α = (a : ℝ)) (he : 2 * k = 2 ^ e) :
    directThreshold k α = directThresholdPowerOfTwo k a e := by
  have heR : (2 : ℝ) * k = (2 : ℝ) ^ e := by exact_mod_cast he
  unfold directThreshold directThresholdPowerOfTwo
  rw [threshold_scale hα ha, heR, logb_two_pow, div_mul_eq_mul_div, ← Nat.cast_mul,
    ceil_nat_div _ _ (by positivity)]

private theorem threshold_iff_lt (M k : ℕ) (α : ℝ) (hM : M.isPowerOfTwo) :
    Real.logb 2 M < directThresholdScale k α * Real.logb 2 (2 * k) ↔
      Real.logb 2 M ≤ (directThreshold k α : ℝ) := by
  let e := M.log2
  have he : M = 2 ^ e := powerOfTwo_eq_log2 hM
  have heR : (M : ℝ) = (2 : ℝ) ^ e := by exact_mod_cast he
  rw [heR, logb_two_pow, directThreshold]
  rw [← Int.cast_natCast (R := ℝ) e, ← Int.lt_ceil, Int.cast_le]
  omega

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem lem_direct_test : Statements.lem_direct_test := by
  constructor
  · intro M k a α hk hα _ ha hM
    let p := (3 : ℕ) ^ (k - 1)
    let q := constructionWeightTotal k * a
    have hM₀ := Nat.pos_of_isPowerOfTwo hM
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM₀
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hbase : (0 : ℝ) < 2 * k := by positivity
    have haR : (0 : ℝ) < a := ha ▸ (div_pos (by norm_num) hα)
    have hU : (0 : ℝ) < constructionWeightTotal k := by exact_mod_cast constructionWeightTotal_pos hk
    have hp : (0 : ℝ) < p := by
      change (0 : ℝ) < ↑(3 ^ (k - 1) : ℕ)
      positivity
    have hq : (0 : ℝ) < q := by
      change (0 : ℝ) < ↑(constructionWeightTotal k * a)
      rw [Nat.cast_mul]
      exact mul_pos hU haR
    have hscale : directThresholdScale k α = (q : ℝ) / (p : ℝ) := threshold_scale hα ha
    have hexp : (3 : ℝ) ^ (k - 1) * (constructionSchedule hk hα).gamma = (p : ℝ) / (q : ℝ) := by
      change (3 : ℝ) ^ (k - 1) * (α / (constructionWeightTotal k : ℝ)) =
        (↑(3 ^ (k - 1) : ℕ) : ℝ) / (↑(constructionWeightTotal k * a) : ℝ)
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, ← ha]
      field_simp
    have htest : Direct M hk hα ↔ (M : ℝ) ^ ((p : ℝ) / (q : ℝ)) < (2 : ℝ) * k := by
      have h := construction_notDirect_iff hk hα hM₀
      rw [hexp] at h
      simpa only [not_not, not_le] using not_congr h
    have hinteger : M ^ p < (2 * k) ^ q ↔
        (p : ℝ) * Real.logb 2 M < (q : ℝ) * Real.logb 2 (2 * k) := calc
      _ ↔ (M : ℝ) ^ p < ((2 : ℝ) * k) ^ q := by norm_cast
      _ ↔ _ := by
        rw [← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (pow_pos hMR _) (pow_pos hbase _),
          Real.logb_pow, Real.logb_pow]
    refine ⟨?_, ?_, fun e he => threshold_power_of_two hα ha he, ?_⟩
    · change Direct M hk hα ↔ M ^ p < (2 * k) ^ q
      rw [htest, hinteger,
        ← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hMR _) hbase,
        Real.logb_rpow_eq_mul_logb_of_pos hMR, div_mul_eq_mul_div, div_lt_iff₀ hq]
      rw [mul_comm (Real.logb 2 (2 * k))]
    · change M ^ p < (2 * k) ^ q ↔ Real.logb 2 M ≤ (directThreshold k α : ℝ)
      rw [hinteger, ← threshold_iff_lt M k α hM, hscale, div_mul_eq_mul_div, lt_div_iff₀ hp,
        mul_comm (Real.logb 2 M)]
    · intro hnot
      refine ⟨?_, ?_⟩
      · change Irrational (directThresholdScale k α * Real.logb 2 (2 * k))
        have hrat : directThresholdScale k α = ((↑q / ↑p : ℚ) : ℝ) := by
          rw [hscale, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
        rw [hrat, irrational_ratCast_mul_iff]
        refine ⟨div_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast hp.ne'), ?_⟩
        simpa using (logb_two_irrational (show 0 < 2 * k by omega) hnot)
      · intro lo hi hlo hhi hgap
        let scale := directThresholdScale k α
        have hpos : 0 < scale := by rw [show scale = (q : ℝ) / (p : ℝ) from hscale]; exact div_pos hq hp
        have hl := mul_le_mul_of_nonneg_left hlo hpos.le
        have hh := mul_le_mul_of_nonneg_left hhi hpos.le
        have hlc := Int.ceil_mono hl
        have hhc := Int.ceil_mono hh
        have hends : ⌈scale * (hi : ℝ)⌉ ≤ ⌈scale * (lo : ℝ)⌉ := by
          rw [Int.ceil_le]
          by_contra! he
          exact hgap _ ⟨Int.le_ceil _, he.le⟩
        change ⌈scale * Real.logb 2 (2 * k)⌉ - 1 = ⌈scale * (lo : ℝ)⌉ - 1 ∧
          ⌈scale * Real.logb 2 (2 * k)⌉ - 1 = ⌈scale * (hi : ℝ)⌉ - 1
        omega
  · rw [threshold_power_of_two (k := 8) (a := 3) (e := 4) (by norm_num) (by norm_num) (by decide)]
    decide

end Obfuscation

end
