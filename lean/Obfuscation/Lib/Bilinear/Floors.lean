module

public import Obfuscation.Defs.Bilinear.Schedule

/-!
Outside Lean: Mathlib.Analysis.SpecialFunctions.Log.Base (`Real.rpow_logb`),
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_sum_of_pos`).

Floor and prefix bounds for the schedules of paper §6.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem logb_nat_nonneg {M : ℕ} (hM : 0 < M) : 0 ≤ Real.logb 2 M :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)

private theorem pow_logb_mul {M : ℕ} (hM : 0 < M) (x : ℝ) :
    (2 : ℝ) ^ (x * Real.logb 2 M) = (M : ℝ) ^ x := by
  rw [mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hM)]

private theorem floorPowerBounds {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x) :
    (M : ℝ) ^ x / 2 < (↑((2 : ℕ) ^ ⌊x * Real.logb 2 M⌋₊) : ℝ) ∧
    (↑((2 : ℕ) ^ ⌊x * Real.logb 2 M⌋₊) : ℝ) ≤ (M : ℝ) ^ x := by
  rw [← pow_logb_mul hM x, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  constructor
  · have h := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
      (Nat.lt_floor_add_one (x * Real.logb 2 M))
    rw [Real.rpow_add_one (by norm_num)] at h
    linarith
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Nat.floor_le (mul_nonneg hx (logb_nat_nonneg hM)))

namespace Schedule

variable {k M : ℕ} (s : Schedule k)

theorem B_bounds (hM : 0 < M) (ν : Fin k) :
    (M : ℝ) ^ s.beta ν / 2 < s.B M ν ∧ (s.B M ν : ℝ) ≤ (M : ℝ) ^ s.beta ν :=
  floorPowerBounds hM (s.beta_nonneg ν)

theorem r_bounds (hM : 0 < M) (ν : Step k) :
    (M : ℝ) ^ s.rho ν / 2 < s.r M ν ∧ (s.r M ν : ℝ) ≤ (M : ℝ) ^ s.rho ν :=
  floorPowerBounds hM (s.rho_nonneg ν)

theorem r_le (hM : 0 < M) (hA : s.Admissible) (ν : Step k) : s.r M ν ≤ M := by
  have hbase : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h := (s.r_bounds hM ν).2.trans
    (Real.rpow_le_rpow_of_exponent_le hbase (hA.2 ν).2)
  rw [Real.rpow_one] at h
  exact_mod_cast h

theorem prefix_next (ν : Step k) :
    Finset.univ.filter (fun u : Fin k => u < ν.next) =
      insert ν.round (Finset.univ.filter (fun u : Fin k => u < ν.round)) := by
  ext u
  simp [Fin.lt_def, Fin.ext_iff, Step.next, Step.round]
  omega

theorem pi_next (ν : Step k) : s.pi M ν.next = s.pi M ν.round * s.B M ν.round := by
  rw [pi, prefix_next, Finset.prod_insert, pi, mul_comm]
  simp

theorem pi_mono : Monotone (s.pi M) := by
  intro u v huv
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq.trans_le huv
  · intro q _ _
    exact s.B_pos M q

theorem pi_le (hM : 0 < M) (ν : Fin k) :
    (s.pi M ν : ℝ) ≤ (M : ℝ) ^ s.betaBefore ν := by
  unfold pi betaBefore
  rw [Nat.cast_prod, Real.rpow_sum_of_pos (by exact_mod_cast hM)]
  exact Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg _) fun q _ => (s.B_bounds hM q).2

theorem B_crossing (hM : 0 < M) (ν : Step k) :
    (s.B M ν.next : ℝ) * (s.B M ν.round : ℝ) ^ (-(1 / 64 : ℝ)) <
      (2 : ℝ) ^ (1 / 64 : ℝ) * (M : ℝ) ^ s.rhoBar ν := by
  unfold B
  rw [← pow_logb_mul hM (s.rhoBar ν)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num), ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hlog := logb_nat_nonneg hM
  have hnext := Nat.floor_le (mul_nonneg (s.beta_nonneg ν.next) hlog)
  have hround := Nat.lt_floor_add_one (s.beta ν.round * Real.logb 2 M)
  have hbar := mul_le_mul_of_nonneg_right
    (le_max_right (s.rho ν) (s.beta ν.next - s.beta ν.round / 64)) hlog
  change _ ≤ s.rhoBar ν * Real.logb 2 M at hbar
  linarith [hbar]

end Schedule

end Obfuscation.Bilinear

end
