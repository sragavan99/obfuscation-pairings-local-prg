module

public import Obfuscation.Lib.LFN.Regimes

/-!
Outside Lean: `Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_add`,
`Real.rpow_mul`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`),
and `Mathlib.Algebra.Order.Floor.Semiring` (`Nat.le_ceil`, `Nat.floor_mono`,
`Nat.floor_le`, `Nat.le_floor`).

A strict difference in real powers absorbs a fixed coefficient. The
family comparisons also use the resulting room for a polynomial circuit
reserve inside an integer sub-exponential test cap.
-/

@[expose] public section

namespace Obfuscation.SPRG

open Obfuscation.Statements (subexponentialTestSize)

/-- Past an onset, a higher power bounds the lower power times any fixed positive factor. -/
theorem eventualPowerFactor {factor p q : ℝ} (hf : 0 < factor) (hpq : p < q) :
    ∃ onset : ℕ, ∀ n : ℕ, 0 < n → onset ≤ n → factor * (n : ℝ)^p ≤ (n : ℝ)^q := by
  let root := factor ^ (q - p)⁻¹
  refine ⟨Nat.ceil root, fun n hn hnOn => ?_⟩
  have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < q - p := sub_pos.mpr hpq
  have hnRoot : root ≤ (n : ℝ) := (Nat.le_ceil root).trans (by exact_mod_cast hnOn)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hf.le _) hnRoot hd.le
  change (factor ^ (q - p)⁻¹) ^ (q - p) ≤ (n : ℝ) ^ (q - p) at hpow
  rw [← Real.rpow_mul hf.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at hpow
  calc
    factor * (n : ℝ)^p ≤ (n : ℝ)^(q - p) * (n : ℝ)^p :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hnPos.le _)
    _ = (n : ℝ)^q := by rw [← Real.rpow_add hnPos, sub_add_cancel]

/-- At a strictly larger power, the integer cap accommodates both the smaller cap
and one fixed polynomial reserve. -/
theorem eventualSubexpReserve (b : ℕ) {c' c : ℝ} (hc' : 0 < c') (hlt : c' < c) :
    ∃ onset : ℕ, ∀ n : ℕ, 0 < n → onset ≤ n →
      subexponentialTestSize n c' + (n + 1)^b ≤ subexponentialTestSize n c := by
  obtain ⟨cutoff, hcutoff⟩ := eventualPowerFactor (factor := 2) (by norm_num) hlt
  obtain ⟨polyOnset, hpoly⟩ := LFN.eventualPolynomialCap b (lt_min hc' zero_lt_one)
    (min_le_right c' 1)
  refine ⟨max cutoff polyOnset, fun n hn hnOn => ?_⟩
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : subexponentialTestSize n (min c' 1) ≤ subexponentialTestSize n c' :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le hnOne (min_le_left c' 1)))
  have hp : (n + 1)^b ≤ subexponentialTestSize n c' :=
    (hpoly n hn ((le_max_right _ _).trans hnOn)).trans hsmall
  have hpower := hcutoff n hn ((le_max_left _ _).trans hnOn)
  have hunit : (1 : ℝ) ≤ (n : ℝ)^c' := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hnOne hc'.le
  have hexp : (n : ℝ)^c' + 1 ≤ (n : ℝ)^c := by linarith
  have hdouble := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hdouble
  have hfloor : (subexponentialTestSize n c' : ℝ) ≤ (2 : ℝ)^((n : ℝ)^c') :=
    Nat.floor_le (by positivity)
  have hpolyr : (((n + 1)^b : ℕ) : ℝ) ≤ (subexponentialTestSize n c' : ℝ) := by
    exact_mod_cast hp
  apply Nat.le_floor
  rw [Nat.cast_add]
  linarith

end Obfuscation.SPRG

end
