module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
Outside Lean: `Mathlib.Data.Nat.Sqrt` (`Nat.le_sqrt'`),
`Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb_le_iff_le_rpow`) and
`Mathlib.Algebra.Order.Floor.Semiring` (`Nat.le_ceil`, `Nat.floor_le_of_le`).
-/

@[expose] public section

namespace Obfuscation.Theorem

/-- The polynomial test cap fits the size-2^λ cap.
The coefficient and the power of λ+1 each use at most half the exponent λ. -/
theorem polynomialCap_le_two_pow {coefficient : ℝ} {degree lambda : ℕ}
    (hCoefficient : 1 ≤ coefficient)
    (hLog : 2 * Nat.ceil (Real.logb 2 coefficient) ≤ lambda)
    (hDegree : 16 * degree ^ 2 ≤ lambda) :
    Nat.floor (coefficient * ((lambda + 1 : ℕ) : ℝ) ^ degree) ≤ 2 ^ lambda := by
  let root := Nat.sqrt lambda
  have hDegreeRoot : 4 * degree ≤ root := by
    apply Nat.le_sqrt'.mpr
    rw [mul_pow, show (4 : ℕ) ^ 2 = 16 from rfl]
    exact hDegree
  have hRootBound : lambda + 1 ≤ 2 ^ (2 * root) := calc
    lambda + 1 ≤ (root + 1) ^ 2 := by
      simpa only [Nat.succ_eq_add_one, pow_two, root] using
        Nat.succ_le_of_lt (Nat.lt_succ_sqrt lambda)
    _ ≤ (2 ^ root) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hPower : 2 * (2 * root * degree) ≤ lambda := calc
    2 * (2 * root * degree) = (4 * degree) * root := by ring
    _ ≤ root * root := Nat.mul_le_mul_right root hDegreeRoot
    _ ≤ lambda := Nat.sqrt_le lambda
  have hExponent : Nat.ceil (Real.logb 2 coefficient) + 2 * root * degree ≤ lambda := by omega
  have hCoeffBound : coefficient ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 coefficient) := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le hCoefficient)).mp
      (Nat.le_ceil _)
  have hPolyBound : ((lambda + 1 : ℕ) : ℝ) ^ degree ≤ ((2 : ℝ) ^ (2 * root)) ^ degree := by
    exact_mod_cast Nat.pow_le_pow_left hRootBound degree
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    coefficient * ((lambda + 1 : ℕ) : ℝ) ^ degree ≤
        (2 : ℝ) ^ Nat.ceil (Real.logb 2 coefficient) * ((2 : ℝ) ^ (2 * root)) ^ degree :=
      mul_le_mul hCoeffBound hPolyBound (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 coefficient) + 2 * root * degree) := by
      rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hExponent

end Obfuscation.Theorem

end
