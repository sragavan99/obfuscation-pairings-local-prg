module

public import Obfuscation.Proofs.lem_lfn_mono
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Outside Lean: `Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`
(`isLittleO_log_rpow_atTop`), `Mathlib.Analysis.SpecialFunctions.Pow.Real`
(`Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.mul_rpow`, `Real.rpow_def_of_pos`),
and `Mathlib.Algebra.Order.Floor.Defs` (`Nat.le_floor`).
The simultaneous cap eventually dominates each polynomial cap with the original gap at rate 1.
-/

@[expose] public section

namespace Obfuscation.LFN

open Filter Asymptotics Statements

/-- At every fixed polynomial degree, the simultaneous sub-exponential cap dominates it
past a length cutoff. -/
theorem eventualPolynomialCap (b : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ cutoff : ℕ, ∀ n : ℕ, 0 < n → cutoff ≤ n → (n + 1) ^ b ≤ subexponentialTestSize n c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < 2 * ((b : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop hc).def (div_pos hlog2 hB))
  refine ⟨Nat.ceil N, fun n hn hcut => ?_⟩
  have hcast : (Nat.ceil N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcut
  have hlarge : N ≤ (n : ℝ) + 1 := (Nat.le_ceil N).trans (hcast.trans (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h := hN ((n : ℝ) + 1) hlarge
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hB] at h
  have hcPow : ((n : ℝ) + 1) ^ c ≤ 2 * (n : ℝ) ^ c := calc
    _ ≤ (2 * (n : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) (by linarith) hc.le
    _ = (2 : ℝ) ^ c * (n : ℝ) ^ c := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc1
  have hExponent : (b : ℝ) * Real.log ((n : ℝ) + 1) ≤ Real.log 2 * (n : ℝ) ^ c := by
    have hUpper := mul_le_mul_of_nonneg_left hcPow hlog2.le
    nlinarith
  apply Nat.le_floor
  push_cast
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hExponent)

/-- For each polynomial cap, use rate 1 and take the maximum of the original onset and the
onset of cap domination. -/
theorem lfnSubexp_to_lfnPoly {d : ℕ} {tau : ℝ} {S : LFNSamplerFamily d tau}
    {delta : Set.Ioo (0 : ℝ) 1} {mu0 : unitInterval} {c : ℝ} {onset : ℕ}
    (h : LFNSubexp S delta mu0 c onset) : LFNPoly S delta mu0 c := by
  obtain ⟨hd, htau, hmu, hc, hc1, hSecure⟩ := h
  refine ⟨hd, htau, hmu, hc, hc1, fun b => ?_⟩
  obtain ⟨cutoff, hcut⟩ := eventualPolynomialCap b hc hc1
  refine ⟨1, max onset cutoff, one_pos, le_rfl, fun n hn hnOn => ?_⟩
  have hTest := hSecure n hn ((le_max_left _ _).trans hnOn)
  have hCap := hcut n hn ((le_max_right _ _).trans hnOn)
  exact (lem_lfn_mono hn (lfnSamplerLaw (S n hn)) (lfnNoiseRate n hn delta) mu0
    (subexponentialTestSize n c) (subexponentialGap n c 1)).1 _ _ hCap le_rfl hTest

end Obfuscation.LFN

end
