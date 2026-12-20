module

public import Obfuscation.Statements.lem_xor_generator
import Obfuscation.Lib.SPRG.GeneratorPrefixSecurity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-!
Checks the polynomial reserve and weighted XOR security of `lem:xor-generator`.
Outside Lean: `Mathlib.Data.Nat.Log` (`Nat.clog_le_of_le_pow`),
`Mathlib.Algebra.Order.Floor.Semiring` (`Nat.le_ceil`, `Nat.floor_le_of_le`),
`Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_natCast`,
`Real.rpow_le_rpow_of_exponent_le`), `Mathlib.Algebra.Ring.GeomSum` (`geom_sum_mul_neg`),
and `Mathlib.Algebra.Polynomial.Eval.Defs` (evaluation of powers, sums and products).
-/

@[expose] public section

namespace Obfuscation

open FE1 Theorem Trees
open scoped NNReal

theorem lem_xor_generator : Statements.lem_xor_generator := by
  intro B e valid _cost
  have xorGeometricWeight_le (h : ℕ) (theta : unitInterval)
      (positive : 0 < (theta : ℝ)) : geometricWeight h theta ≤ min (h : ℝ) (1 / (theta : ℝ)) := by
    have baseNonneg := sub_nonneg.mpr (unitInterval.le_one theta)
    apply le_min
    · calc
        geometricWeight h theta ≤ ∑ _ : Fin h, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => pow_le_one₀ baseNonneg (sub_le_self _ positive.le)
        _ = _ := by simp
    · have hSum : geometricWeight h theta = (1 - (1 - (theta : ℝ)) ^ h) / (theta : ℝ) := by
        apply (eq_div_iff positive.ne').2
        simpa only [geometricWeight, Fin.sum_univ_eq_sum_range, sub_sub_cancel] using
          geom_sum_mul_neg (1 - (theta : ℝ)) h
      rw [hSum]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg baseNonneg _)) positive.le
  have xorOutputLength_le_pow (m : ℕ) :
      SPRG.outputLength m B.stretch ≤ m ^ Nat.ceil (1 + B.stretch) := by
    by_cases hm : m = 0
    · subst m
      unfold SPRG.outputLength
      rw [Nat.cast_zero, Real.zero_rpow (by linarith only [valid.2.1]), Nat.floor_zero]
      exact Nat.zero_le _
    · unfold SPRG.outputLength
      apply Nat.floor_le_of_le
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
        (Nat.le_ceil _)
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨3 * X * X * X * (X + 1) ^ e + X ^ Nat.ceil (1 + B.stretch), ?_, ?_⟩
  · intro m h r
    let x := m + h + r + 1
    have hx : m ≤ x := by dsimp [x]; omega
    have hLog : SPRG.logLength m ≤ x + 1 :=
      (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m + 2)).le).trans (by dsimp [x]; omega)
    change xorReserve B e m h r ≤ _
    simp only [xorReserve, X, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat]
    apply Nat.add_le_add
    · rw [SPRG.tapeLength]
      calc
        3 * (r * h * (m * SPRG.logLength m ^ e)) =
            3 * r * h * m * SPRG.logLength m ^ e := by ring
        _ ≤ 3 * x * x * x * (x + 1) ^ e := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 3 (by dsimp [x]; omega)) (by dsimp [x]; omega)) hx)
            (Nat.pow_le_pow_left hLog _)
    · exact (xorOutputLength_le_pow m).trans (Nat.pow_le_pow_left hx _)
  · intro m h r _hm _hh _hr _hCopies
    dsimp only
    intro hq fit t eps theta _eps positive secure
    let out := SPRG.outputLength m B.stretch
    let a := r * h * SPRG.tapeLength m e
    let D := B.atLength m
    have hSecure : D.Secure theta (t + out + 2 * a) eps := by
      obtain ⟨g, mass, controls⟩ := secure
      exact ⟨g, mass, fun C hC => controls C (hC.trans (by unfold xorReserve out a; omega))⟩
    intro C hC
    refine (xorPrefix_security (h := h) D hq fit theta t eps hSecure C hC).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_right (Real.toNNReal_mono
      (xorGeometricWeight_le h theta positive)) zero_le) _

end Obfuscation

end
