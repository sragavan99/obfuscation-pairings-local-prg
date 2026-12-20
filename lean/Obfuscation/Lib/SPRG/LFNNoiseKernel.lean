module

public import Obfuscation.Lib.SPRG.LFNBuckets
public import Obfuscation.Lib.SPRG.LFNSignedNoisePoisson
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
Outside Lean: `CslibFrontier.Probability.Product` (`Probability.PMF.pi`) and
`CslibFrontier.Probability.BitString.BinarySymmetricChannel` (`BitString.bscNoise`)
express the product channels. `Mathlib.Data.Nat.Factorial.Basic`
(`Nat.factorial_dvd_factorial`), `Mathlib.Data.Nat.Cast.Field` (`Nat.cast_div_charZero`),
`Mathlib.Algebra.Order.Floor.Semifield` (`Nat.floor_div_eq_div`),
`Mathlib.Data.Fintype.BigOperators` (`Fin.sum_univ_eq_sum_range`),
`Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_natCast_mul`,
`Real.rpow_le_rpow_of_exponent_le`), and `Mathlib.Analysis.Complex.Exponential`
(`Real.one_sub_le_exp_neg`, `Real.add_one_le_exp`) give the estimates.

The sampler's integer threshold ratios are the
finite cumulative Poisson probabilities rounded down to the tape grid. At
active lengths the source noise rate is at most the Poisson parity rate and
the product of the bucket count and the bucket error satisfies the estimate
needed for the signed correction. The resulting correction has mass 1 and
norm at most exp(1/2).
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Obfuscation.Theorem LFNSeed SignedNoise

private def lfnPoissonIntensity (A m : ℕ) : ℝ := ((lfnScaleBase A m : ℝ) ^ 8)⁻¹

private theorem scale_pos (A m : ℕ) : 0 < (lfnScaleBase A m : ℝ) := by
  exact_mod_cast Nat.two_pow_pos (scaleLog A m)

private theorem lfnPoissonIntensity_pos (A m : ℕ) : 0 < lfnPoissonIntensity A m :=
  inv_pos.mpr (pow_pos (scale_pos A m) _)

private def thresholdFactor (A m : ℕ) : ℝ :=
  Real.exp (lfnPoissonIntensity A m) * (A.factorial : ℝ) *
    ((lfnScaleBase A m : ℝ) ^ 8) ^ A

private theorem thresholdFactor_pos (A m : ℕ) : 0 < thresholdFactor A m := by
  have hz : 0 < (lfnScaleBase A m : ℝ) := scale_pos A m
  have hf : 0 < (A.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos A
  unfold thresholdFactor
  positivity

private theorem cast_thresholdWeight {A j : ℕ} (m : ℕ) (hj : j ≤ A) :
    (thresholdWeight A m j : ℝ) =
      thresholdFactor A m * poissonWeight (lfnPoissonIntensity A m) j := by
  let v := (lfnScaleBase A m : ℝ) ^ 8
  have hv : v ≠ 0 := pow_ne_zero _ (scale_pos A m).ne'
  have hExp : Real.exp (lfnPoissonIntensity A m) * Real.exp (-lfnPoissonIntensity A m) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [thresholdWeight, Nat.cast_mul, Nat.cast_div_charZero (Nat.factorial_dvd_factorial hj),
    Nat.cast_pow, pow_mul, thresholdFactor, poissonWeight]
  change (A.factorial : ℝ) / (j.factorial : ℝ) * v ^ (A - j) =
    Real.exp (lfnPoissonIntensity A m) * (A.factorial : ℝ) * v ^ A *
      (Real.exp (-lfnPoissonIntensity A m) * (v⁻¹) ^ j / (j.factorial : ℝ))
  have hSplit : v ^ A = v ^ (A - j) * v ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hSplit, inv_pow]
  calc
    _ = (Real.exp (lfnPoissonIntensity A m) * Real.exp (-lfnPoissonIntensity A m)) *
        ((A.factorial : ℝ) / (j.factorial : ℝ) * v ^ (A - j)) := by rw [hExp, one_mul]
    _ = _ := by field_simp [pow_ne_zero j hv]

private theorem initialMass_eq_sum_range {A k : ℕ} (hk : k ≤ A + 1) (f : ℕ → ℝ) :
    initialMass (fun i : Fin (A + 1) => f i.val) k = ∑ j ∈ Finset.range k, f j := by
  rw [initialMass, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < k then f j else 0),
    ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem cast_thresholdSum {A j : ℕ} (m : ℕ) (hj : j ≤ A) :
    (thresholdSum A m j : ℝ) = thresholdFactor A m *
      initialMass (fun i : Fin (A + 1) => poissonWeight (lfnPoissonIntensity A m) i.val) (j + 1) := by
  rw [thresholdSum, Nat.cast_sum, initialMass_eq_sum_range (Nat.succ_le_succ hj), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi =>
    cast_thresholdWeight m ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)

private theorem ratio_thresholdSum {A j : ℕ} (m : ℕ) (hj : j ≤ A) :
    initialMass (truncatedPoissonWeight (A := A) (lfnPoissonIntensity A m)) (j + 1) =
      (thresholdSum A m j : ℝ) / (thresholdSum A m A : ℝ) := by
  rw [cast_thresholdSum m hj, cast_thresholdSum m (Nat.le_refl A)]
  have hFull : initialMass (fun i : Fin (A + 1) => poissonWeight (lfnPoissonIntensity A m) i.val)
      (A + 1) = truncatedMass A (lfnPoissonIntensity A m) := by
    rw [initialMass_eq_sum_range (Nat.le_refl (A + 1)), truncatedMass, Fin.sum_univ_eq_sum_range]
  rw [hFull, mul_div_mul_left _ _ (thresholdFactor_pos A m).ne']
  simp only [initialMass, truncatedPoissonWeight, Finset.sum_div]

private theorem lfnBucketCountLaw_rounded (A m : ℕ) :
    RoundedCount (lfnPoissonIntensity A m) (thresholdLength A m) (lfnBucketCountLaw A m) := by
  apply roundedCount_of_floor (lfnPoissonIntensity_pos A m).le
  intro k hk
  cases k with
  | zero => simp [initialMass]
  | succ j =>
    let i : Fin (A + 1) := ⟨j, by omega⟩
    have hActual : initialMass (realMass (lfnBucketCountLaw A m)) (j + 1) =
        (LFNSeed.threshold A m j : ℝ) / (2 : ℝ) ^ thresholdLength A m := by
      have h := lfnBucketCountLaw_cdf A m i
      rw [initialMass, Finset.sum_filter]
      simpa only [realMass, Nat.lt_succ_iff, i, Nat.cast_pow, Nat.cast_ofNat] using h
    rw [hActual, ratio_thresholdSum m (by omega : j ≤ A)]
    have hThreshold : LFNSeed.threshold A m j =
        Nat.floor ((2 : ℝ) ^ thresholdLength A m *
          ((thresholdSum A m j : ℝ) / (thresholdSum A m A : ℝ))) := by
      rw [LFNSeed.threshold, ← Nat.floor_div_eq_div (K := ℝ)]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
    rw [hThreshold]

private theorem scale_ge_two {A m : ℕ} (ha : lfnActivityOnset A ≤ m) :
    2 ≤ (lfnScaleBase A m : ℝ) := by
  have h : 2 ^ 1 ≤ 2 ^ scaleLog A m := by
    apply Nat.pow_le_pow_right (by decide)
    have := activeLog ha
    omega
  exact_mod_cast h

private theorem inv_pow_le_two {z : ℝ} (hz : 2 ≤ z) {k n : ℕ} (hkn : k ≤ n) :
    (z ^ n)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
  inv_anti₀ (by positivity)
    ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn).trans
      (pow_le_pow_left₀ (by norm_num) hz n))

private theorem exp_le_two_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) : Real.exp y ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-y) := (by linarith : (1 / 2 : ℝ) ≤ 1 - y).trans
    (Real.one_sub_le_exp_neg y)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

private theorem half_le_parityRate {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    x / 2 ≤ (1 - Real.exp (-(2 * x))) / 2 := by
  have hPos : 0 < 2 * x + 1 := by linarith
  have hExp : Real.exp (-(2 * x)) ≤ (2 * x + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hPos (Real.add_one_le_exp _)
  have hInv : (2 * x + 1)⁻¹ ≤ 1 - x := by
    rw [← one_div, div_le_iff₀ hPos]
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  linarith [hExp.trans hInv]

private theorem sourceNoise_le_poissonRate {A m : ℕ} (delta : Set.Ioo (0 : ℝ) 1)
    (hA : Nat.ceil (13 / (delta : ℝ)) ≤ A) (ha : lfnActivityOnset A ≤ m) :
    (lfnNoiseRate (lfnDimension A m) (lfnDimension_pos A m) delta : ℝ) ≤
      poissonRate (lfnPoissonIntensity A m) (bucketSize A m) := by
  let z : ℝ := lfnScaleBase A m
  have hz : 2 ≤ z := scale_ge_two ha
  have hz0 : 0 < z := by linarith
  have hδ : 13 ≤ (A : ℝ) * (delta : ℝ) :=
    (div_le_iff₀ delta.property.1).1 ((Nat.le_ceil _).trans (by exact_mod_cast hA))
  have hSize : (bucketSize A m : ℝ) = z ^ 4 := by
    rw [bucketSize, side_eq, Nat.cast_mul, Nat.cast_pow, ← pow_add]
  have hx : lfnPoissonIntensity A m / (bucketSize A m : ℝ) = (z ^ 12)⁻¹ := by
    rw [hSize]
    change (z ^ 8)⁻¹ / z ^ 4 = _
    rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
  have hPoisson : poissonRate (lfnPoissonIntensity A m) (bucketSize A m) =
      (1 - Real.exp (-(2 * (z ^ 12)⁻¹))) / 2 := by
    rw [poissonRate, mul_div_assoc, hx]
  have hXSmall : (z ^ 12)⁻¹ ≤ 1 / 2 :=
    (inv_pow_le_two hz (by decide : 1 ≤ 12)).trans (by norm_num)
  simp only [lfnNoiseRate, lfnDimension, Nat.cast_pow]
  change (z ^ A) ^ (-(delta : ℝ)) ≤ _
  calc
    _ = z ^ (-((A : ℝ) * (delta : ℝ))) := by
      rw [← Real.rpow_natCast_mul hz0.le, mul_neg]
    _ ≤ z ^ (-(13 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (z ^ 13)⁻¹ := by rw [Real.rpow_neg hz0.le, Real.rpow_ofNat]
    _ ≤ (z ^ 12)⁻¹ / 2 := by
      rw [pow_succ z 12, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hz) (by positivity)
    _ ≤ _ := by
      rw [hPoisson]
      exact half_le_parityRate (by positivity) hXSmall

private theorem pow_mul_inv_pow {z : ℝ} (hz : z ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    z ^ a * (z ^ b)⁻¹ = (z ^ (b - a))⁻¹ := by
  have hSplit : z ^ b = z ^ a * z ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  rw [hSplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul]

private theorem lfnErrorBudget {A m : ℕ} (hA : 2 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    2 * (bucketCount A m : ℝ) * (4 * lfnPoissonIntensity A m ^ (A + 1) +
      2 * (A : ℝ) * ((2 : ℝ) ^ thresholdLength A m)⁻¹) ≤ 1 / 2 := by
  let z : ℝ := lfnScaleBase A m
  have hz : 2 ≤ z := scale_ge_two ha
  have hz0 : 0 < z := by linarith
  have hK : (bucketCount A m : ℝ) = z ^ (A - 2) := by simp [bucketCount, z]
  have hU : (2 : ℝ) ^ thresholdLength A m = z ^ (4 * A) := by
    rw [show z = (2 : ℝ) ^ scaleLog A m by simp [z, lfnScaleBase, scaleLog]]
    rw [← pow_mul, thresholdLength, Nat.mul_comm (scaleLog A m)]
  have hXi : lfnPoissonIntensity A m ^ (A + 1) = (z ^ (8 * (A + 1)))⁻¹ := by
    change ((z ^ 8)⁻¹) ^ (A + 1) = _
    rw [inv_pow, ← pow_mul]
  have hFirst : 8 * (z ^ (7 * A + 10))⁻¹ ≤ 8 * ((2 : ℝ) ^ 17)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_pow_le_two hz (by omega)) (by norm_num)
  have hAReal : (A : ℝ) ≤ z ^ (A - 1) := by
    have h : A ≤ 2 ^ (A - 1) := by
      have := (A - 1).lt_two_pow_self
      omega
    exact (by exact_mod_cast h : (A : ℝ) ≤ (2 : ℝ) ^ (A - 1)).trans
      (pow_le_pow_left₀ (by norm_num) hz _)
  have hSecond : 4 * (A : ℝ) * (z ^ (3 * A + 2))⁻¹ ≤ 1 / 8 := by
    calc
      _ ≤ 4 * z ^ (A - 1) * (z ^ (3 * A + 2))⁻¹ := by gcongr
      _ = 4 * (z ^ (2 * A + 3))⁻¹ := by
        rw [mul_assoc, pow_mul_inv_pow hz0.ne' (by omega), show 3 * A + 2 - (A - 1) = 2 * A + 3 by omega]
      _ ≤ 4 * ((2 : ℝ) ^ 5)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_pow_le_two hz (by omega)) (by norm_num)
      _ = _ := by norm_num
  rw [hK, hU, hXi]
  calc
    _ = 8 * (z ^ (A - 2) * (z ^ (8 * (A + 1)))⁻¹) +
        4 * (A : ℝ) * (z ^ (A - 2) * (z ^ (4 * A))⁻¹) := by ring
    _ = 8 * (z ^ (7 * A + 10))⁻¹ + 4 * (A : ℝ) * (z ^ (3 * A + 2))⁻¹ := by
      rw [pow_mul_inv_pow hz0.ne' (by omega : A - 2 ≤ 8 * (A + 1)),
        pow_mul_inv_pow hz0.ne' (by omega : A - 2 ≤ 4 * A),
        show 8 * (A + 1) - (A - 2) = 7 * A + 10 by omega,
        show 4 * A - (A - 2) = 3 * A + 2 by omega]
    _ ≤ _ := by linarith [hFirst, hSecond]

/-- The signed correction from the exact LFN source channel to the product of bucket laws. -/
theorem lfnBucketNoiseKernel {A m : ℕ} (delta : Set.Ioo (0 : ℝ) 1)
    (hA : Nat.ceil (13 / (delta : ℝ)) ≤ A) (ha : lfnActivityOnset A ≤ m) :
    ∃ S : (Fin (bucketCount A m) → def_bits (bucketSize A m)) → ℝ,
      (∑ w, S w) = 1 ∧
      (∑ w, |S w|) ≤ Real.exp (1 / 2) ∧
      ∀ y, (Probability.PMF.pi (fun _ : Fin (bucketCount A m) => lfnBucketNoiseLaw A m) y).toReal =
        ∑ w, S w * (Probability.PMF.pi (fun _ : Fin (bucketCount A m) =>
          BitString.bscNoise (ι := Fin (bucketSize A m))
            (lfnNoiseRate (lfnDimension A m) (lfnDimension_pos A m) delta)) (y + w)).toReal := by
  have hXi : lfnPoissonIntensity A m ≤ 1 / 4 :=
    (inv_pow_le_two (scale_ge_two ha) (by decide : 8 ≤ 8)).trans (by norm_num)
  exact exists_kernel_of_distance (lfnBucketSize_pos A m) (lfnBucketNoiseLaw A m)
    (lfnNoiseRate (lfnDimension A m) (lfnDimension_pos A m) delta)
    (sourceNoise_le_poissonRate delta hA ha) (exp_le_two_of_le_half (by linarith))
    (variation_bucket_le (lfnBucketSize_pos A m) (lfnPoissonIntensity_pos A m).le
      (hXi.trans (by norm_num)) (lfnBucketCountLaw A m) (lfnBucketCountLaw_rounded A m))
    (lfnErrorBudget (by have := exponent_ge delta hA; omega) ha)

end Obfuscation.SPRG

end
