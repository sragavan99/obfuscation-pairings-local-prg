module

public import Obfuscation.Statements.rem_prg_from_hypothesis
public import Obfuscation.Lib.SPRG.GeneratorLengths
import Obfuscation.Lib.CompilerProof.TwoStageSecurity
import Mathlib.Algebra.Ring.GeomSum

/-!
Outside Lean: `Mathlib.Algebra.Ring.GeomSum` (`geom_sum_mul_neg`),
`Mathlib.Data.Fintype.BigOperators` (`Fin.sum_univ_eq_sum_range`),
`Mathlib.Analysis.Complex.Exponential` (`Real.add_one_le_exp`, `Real.exp_natCast_mul`),
`Mathlib.Analysis.SpecialFunctions.Log.Basic` (`Real.log_le_sub_one_of_pos`),
`Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_le_rpow_of_exponent_le`,
`Real.rpow_def_of_pos`), and `Mathlib.Analysis.SpecialFunctions.Pow.NNReal`
(`NNReal.rpow_add`, `NNReal.rpow_le_rpow_of_exponent_le`).

This file checks the security transfer at every length in `rem:prg-from-hypothesis`.
-/

@[expose] public section

namespace Obfuscation.Theorem

open Obfuscation.SPRG Obfuscation.Statements
open scoped NNReal

private theorem generatorOverhead_le_pow {B : Family} (hStretch : 0 < B.stretch)
    {compression : ℚ} (hCompression : 0 ≤ (compression : ℝ))
    (e : ℕ) (indexBound : Polynomial ℕ) :
    ∃ a : ℕ, ∀ k : ℕ, 2 ≤ k →
      generatorTapeCount e compression k * indexBound.eval (k + 1) + 4 * k +
        outputLength (generatorNativeSeed compression k) B.stretch ≤ (k + 1) ^ a := by
  let widthDegree := Nat.ceil (1 + B.stretch)
  let x : Polynomial ℕ := Polynomial.X
  let overhead := x * indexBound + Polynomial.C 4 * x + x ^ widthDegree
  obtain ⟨a, hSize⟩ := poly_eval_le_pow overhead
  refine ⟨a, fun k hk => le_trans ?_ (hSize (k + 1) (by omega))⟩
  have hk₀ : 0 < k := by omega
  have hWidth : outputLength (generatorNativeSeed compression k) B.stretch ≤ (k + 1) ^ widthDegree := by
    unfold outputLength
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    have hm : (generatorNativeSeed compression k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (generatorNativeSeed_le hCompression hk₀).trans (Nat.le_succ _)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k + 1 by omega)) (Nat.le_ceil _))
  simp only [overhead, x, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_pow]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ((generatorTapeCount_le e compression k).trans (Nat.le_succ _)))
    (Nat.mul_le_mul_left _ (Nat.le_succ _))) hWidth

private theorem generatorPolyCap {compression : ℚ} (hCompression : (compression : ℝ) < 1)
    (a b : ℕ) : ∃ nativeDegree : ℕ, ∀ k : ℕ, 2 ≤ k →
      (k + 1) ^ b + (k + 1) ^ a ≤ (generatorNativeSeed compression k + 1) ^ nativeDegree := by
  let degree := Nat.ceil (1 / (1 - (compression : ℝ)))
  refine ⟨degree * (max a b + 1), fun k hk => ?_⟩
  let m := generatorNativeSeed compression k
  have hk₀ : 0 < k := by omega
  have hDegree : 0 < degree := Nat.one_le_ceil_iff.2 (by positivity)
  have hExponent : 1 ≤ (1 - (compression : ℝ)) * (degree : ℝ) := by
    have h := (div_le_iff₀ (sub_pos.mpr hCompression)).1
      (show 1 / (1 - (compression : ℝ)) ≤ (degree : ℝ) from Nat.le_ceil _)
    simpa only [mul_comm] using h
  have hFit : k ≤ m ^ degree := by
    have hReal : (k : ℝ) ≤ (m : ℝ) ^ degree := calc
      _ = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (k : ℝ) ^ ((1 - (compression : ℝ)) * (degree : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk₀) hExponent
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact generatorNativeSeed_pow_lower compression k (Nat.cast_nonneg _)
    exact_mod_cast hReal
  have hFitSucc : k + 1 ≤ (m + 1) ^ degree :=
    Nat.succ_le_of_lt (hFit.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hDegree.ne'))
  calc
    _ ≤ (k + 1) ^ max a b + (k + 1) ^ max a b :=
      Nat.add_le_add (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    _ ≤ (k + 1) ^ (max a b + 1) := by
      rw [pow_succ, ← mul_two]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ ((m + 1) ^ degree) ^ (max a b + 1) := Nat.pow_le_pow_left hFitSucc _
    _ = _ := (pow_mul _ _ _).symm

private theorem geometricWeight_le_two_pow {theta : unitInterval} (hTheta : 0 < (theta : ℝ))
    (h : ℕ) :
    Real.toNNReal (Trees.geometricWeight h theta) ≤ (2 : ℝ≥0) ^ Nat.ceil (1 / (theta : ℝ)) := by
  have hBase : 0 ≤ 1 - (theta : ℝ) := sub_nonneg.mpr theta.property.2
  have hGeoNonneg : 0 ≤ Trees.geometricWeight h theta :=
    Finset.sum_nonneg fun i _ => pow_nonneg hBase i.val
  have hGeo : Trees.geometricWeight h theta ≤ 1 / (theta : ℝ) := by
    rw [Trees.geometricWeight, Fin.sum_univ_eq_sum_range]
    apply (le_div_iff₀ hTheta).2
    have hSum := geom_sum_mul_neg (1 - (theta : ℝ)) h
    rw [sub_sub_cancel] at hSum
    rw [hSum]
    exact sub_le_self _ (pow_nonneg hBase _)
  have hPow : (1 : ℝ) / (theta : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (1 / (theta : ℝ)) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self :
      Nat.ceil (1 / (theta : ℝ)) ≤ 2 ^ Nat.ceil (1 / (theta : ℝ))))
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ hGeoNonneg, NNReal.coe_pow, NNReal.coe_ofNat]
  exact hGeo.trans hPow

private theorem badMass_le_two_rpow {theta : unitInterval} {h : ℕ} {power : ℝ}
    (hPower : 0 ≤ power) (hMass : power ≤ (theta : ℝ) * (h : ℝ)) :
    MainConstruction.badMass theta h ≤ (2 : ℝ≥0) ^ (-power) := by
  have hBase := sub_nonneg.mpr theta.property.2
  have hExp : 1 - (theta : ℝ) ≤ Real.exp (-(theta : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(theta : ℝ))]
  have hLog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  apply NNReal.coe_le_coe.mp
  unfold MainConstruction.badMass
  rw [NNReal.coe_pow, Real.coe_toNNReal _ hBase, NNReal.coe_rpow, NNReal.coe_ofNat]
  calc
    _ ≤ Real.exp (-(theta : ℝ)) ^ h := pow_le_pow_left₀ hBase hExp _
    _ = Real.exp ((h : ℝ) * -(theta : ℝ)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-power) := Real.exp_le_exp.mpr (by linarith only [hMass])
    _ ≤ (2 : ℝ) ^ (-power) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hLog (neg_nonpos.mpr hPower)

/-- Past an onset, both the source gap after geometric loss and the probability of
missing the good component fit into the target rate-one gap. -/
theorem eventual_generatorGap {compression : ℚ} (hCompression : (compression : ℝ) < 1)
    (e : ℕ) {cS cG rate : ℝ} (hcS : 0 < cS) (hcG : 0 < cG)
    (hcGap : cG < min (compression : ℝ) (cS * (1 - (compression : ℝ)))) (hRate : 0 < rate)
    {theta : unitInterval} (hTheta : 0 < (theta : ℝ)) :
    ∃ onset : ℕ, ∀ k ≥ onset, 2 ≤ k →
      let h := generatorTapeCount e compression k
      Real.toNNReal (Trees.geometricWeight h theta) *
          subexponentialGap (generatorNativeSeed compression k) cS rate +
        MainConstruction.badMass theta h ≤ subexponentialGap k cG 1 := by
  let mid := (cG + (compression : ℝ)) / 2
  let charge := Nat.ceil (1 / (theta : ℝ))
  have hComp := hcGap.trans_le (min_le_left _ _)
  have hNative := hcGap.trans_le (min_le_right _ _)
  have hLtMid : cG < mid := by dsimp only [mid]; linarith
  obtain ⟨nTape, hTape⟩ := eventual_generatorTapeCount hCompression e
    (power := mid) (hcG.trans hLtMid) (by dsimp only [mid]; linarith)
  obtain ⟨nMass, hMass⟩ := eventualPowerFactor (factor := 2 / (theta : ℝ)) (by positivity) hLtMid
  obtain ⟨nHard, hHard⟩ := eventualPowerFactor (factor := ((charge : ℝ) + 2) / rate)
    (by positivity) (show cG < (1 - (compression : ℝ)) * cS by simpa only [mul_comm] using hNative)
  refine ⟨max nTape (max nMass nHard), fun k hOn hk => ?_⟩
  simp only [max_le_iff] at hOn
  let m := generatorNativeSeed compression k
  let h := generatorTapeCount e compression k
  let z := (k : ℝ) ^ cG
  have hk₀ : 0 < k := by omega
  have hz : 1 ≤ z := by
    simpa only [Real.rpow_zero, z] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk₀ : (1 : ℝ) ≤ k) hcG.le
  have hEnough : z + 1 ≤ (theta : ℝ) * (h : ℝ) := by
    have hCompare := (hMass k hk₀ hOn.2.1).trans (hTape k hOn.1 hk₀)
    have hCompare' : 2 * z ≤ (theta : ℝ) * (h : ℝ) := by
      have hMul := mul_le_mul_of_nonneg_right hCompare hTheta.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hTheta.ne'] at hMul
      simpa only [z, mul_comm] using hMul
    linarith only [hz, hCompare']
  have hHardness : (charge : ℝ) + (z + 1) ≤ rate * (m : ℝ) ^ cS := by
    have hCompare := (hHard k hk₀ hOn.2.2).trans
      (generatorNativeSeed_pow_lower compression k hcS.le)
    have hCompare' : ((charge : ℝ) + 2) * z ≤ rate * (m : ℝ) ^ cS := by
      have h := mul_le_mul_of_nonneg_right hCompare hRate.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hRate.ne'] at h
      simpa only [z, mul_comm] using h
    have hExtra := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg charge : 0 ≤ (charge : ℝ))
    nlinarith only [hz, hCompare', hExtra]
  have hWeighted : Real.toNNReal (Trees.geometricWeight h theta) * subexponentialGap m cS rate ≤
      (2 : ℝ≥0) ^ (-(z + 1)) := calc
    _ ≤ (2 : ℝ≥0) ^ charge * subexponentialGap m cS rate :=
      mul_le_mul_of_nonneg_right (geometricWeight_le_two_pow hTheta h) (by positivity)
    _ ≤ _ := by
      rw [subexponentialGap, ← NNReal.rpow_natCast, ← NNReal.rpow_add (by norm_num)]
      apply NNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [hHardness]
  have hBad := badMass_le_two_rpow (by linarith only [hz] : 0 ≤ z + 1) hEnough
  calc
    _ ≤ (2 : ℝ≥0) ^ (-(z + 1)) + (2 : ℝ≥0) ^ (-(z + 1)) := add_le_add hWeighted hBad
    _ = (2 : ℝ≥0) ^ (1 : ℝ) * (2 : ℝ≥0) ^ (-(z + 1)) := by rw [NNReal.rpow_one, two_mul]
    _ = _ := by
      rw [← NNReal.rpow_add (by norm_num), show 1 + -(z + 1) = -z by ring]
      simp only [subexponentialGap, one_mul, z]

/-- The compiled-wiring concrete transfer at active lengths implies both asymptotic
security clauses of the generator statement. -/
theorem generatorRegimeTransfer {B : Family} (hStretch : 0 < B.stretch) {e : ℕ}
    {cS : ℝ} {cG compression : ℚ} {G : GenFamily} {activityOnset : ℕ} {indexBound : Polynomial ℕ}
    (hcS : 0 < cS) (hcG : 0 < cG) (hCompression : 0 < compression)
    (hCompressionLt : (compression : ℝ) < B.stretch / (1 + B.stretch))
    (hGapSlack : (cG : ℝ) < min (compression : ℝ) (cS * (1 - (compression : ℝ))))
    (hConcrete : ∀ k ≥ 2, ∀ active : generatorIsActive B e compression k,
      let m := generatorNativeSeed compression k
      let h := generatorTapeCount e compression k
      let D := B.atLength m
      ∃ compile : def_circuit D.indexWidth (tapeWiringLength m B.arity e (2 * k)),
        (∀ I ∈ D.indexLaw.support, evalCircuit compile I = D.tapeWiring B.arity e I active.2) ∧
        circuitSize compile ≤ indexBound.eval (k + 1) ∧
        ∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ (t : ℕ) (eps : ℝ≥0),
          D.Secure theta (t + h * circuitSize compile + 4 * k + outputLength m B.stretch) eps →
          def_gen_secure (G k) t (Real.toNNReal (Trees.geometricWeight h theta) * eps +
            MainConstruction.badMass theta h))
    (hActive : ∀ k ≥ activityOnset, 2 ≤ k → generatorIsActive B e compression k) :
    (∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ onsetS, PRGSubexp B theta cS onsetS →
      ∃ onsetG, ∀ k ≥ onsetG, 2 ≤ k →
        def_gen_secure (G k) (subexponentialTestSize k (cG : ℝ)) (subexponentialGap k (cG : ℝ) 1)) ∧
    (∀ (theta : unitInterval), 0 < (theta : ℝ) → PRGPoly B theta cS →
      ∀ b : ℕ, ∃ (rate : ℝ) (onsetG : ℕ), 0 < rate ∧ rate ≤ 1 ∧
        ∀ k ≥ onsetG, 2 ≤ k → def_gen_secure (G k) ((k + 1) ^ b) (subexponentialGap k (cG : ℝ) rate)) := by
  have hcG₀ : 0 < (cG : ℝ) := by exact_mod_cast hcG
  have hComp₀ : 0 < (compression : ℝ) := by exact_mod_cast hCompression
  have hComp₁ := generatorCompression_lt_one hStretch hCompressionLt
  obtain ⟨a, hOverhead⟩ := generatorOverhead_le_pow hStretch hComp₀.le e indexBound
  have transfer {k t tSource : ℕ} (hk : 2 ≤ k) (hkOn : activityOnset ≤ k)
      {theta : unitInterval} (hTheta : 0 < (theta : ℝ)) {rate : ℝ}
      (hSource : (B.atLength (generatorNativeSeed compression k)).Secure theta tSource
        (subexponentialGap (generatorNativeSeed compression k) cS rate))
      (hFit : t + (k + 1) ^ a ≤ tSource)
      (hGap : Real.toNNReal (Trees.geometricWeight (generatorTapeCount e compression k) theta) *
          subexponentialGap (generatorNativeSeed compression k) cS rate +
        MainConstruction.badMass theta (generatorTapeCount e compression k) ≤ subexponentialGap k (cG : ℝ) 1) :
      def_gen_secure (G k) t (subexponentialGap k (cG : ℝ) 1) := by
    obtain ⟨compile, _, hSize, hSecure⟩ := hConcrete k hk (hActive k hkOn hk)
    have hCompile := Nat.mul_le_mul_left (generatorTapeCount e compression k) hSize
    have hReserve := hOverhead k hk
    have hCap : t + generatorTapeCount e compression k * circuitSize compile + 4 * k +
        outputLength (generatorNativeSeed compression k) B.stretch ≤ tSource := by
      omega
    obtain ⟨g, hMean, hTest⟩ := hSource
    have h := hSecure theta hTheta t _ ⟨g, hMean, fun A hA => hTest A (hA.trans hCap)⟩
    exact fun A hA => (h A hA).trans hGap
  constructor
  · intro theta hTheta onsetS hSource
    have hSlack : (cG : ℝ) < (1 - (compression : ℝ)) * cS := by
      simpa only [mul_comm] using (hGapSlack.trans_le (min_le_right _ _))
    obtain ⟨nCap, hCap⟩ := eventualSubexpReserve a hcG₀ hSlack
    obtain ⟨nSeed, hSeed⟩ := eventual_generatorNativeSeed_ge hComp₁ onsetS
    obtain ⟨nGap, hGap⟩ := eventual_generatorGap hComp₁ e hcS hcG₀ hGapSlack one_pos hTheta
    refine ⟨max activityOnset (max nCap (max nSeed nGap)), fun k hOn hk => ?_⟩
    simp only [max_le_iff] at hOn
    have hk₀ : 0 < k := by omega
    have hCap' := (hCap k hk₀ hOn.2.1).trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (generatorNativeSeed_pow_lower compression k hcS.le)))
    exact transfer hk hOn.1 hTheta
      (hSource _ (generatorNativeSeed_pos compression hk₀) (hSeed k hOn.2.2.1 hk₀))
      hCap' (hGap k hOn.2.2.2 hk)
  · intro theta hTheta hSource b
    obtain ⟨degree, hCap⟩ := generatorPolyCap hComp₁ a b
    obtain ⟨rate, onsetS, hRate, _, hSource⟩ := hSource degree
    obtain ⟨nSeed, hSeed⟩ := eventual_generatorNativeSeed_ge hComp₁ onsetS
    obtain ⟨nGap, hGap⟩ := eventual_generatorGap hComp₁ e hcS hcG₀ hGapSlack hRate hTheta
    refine ⟨1, max activityOnset (max nSeed nGap), one_pos, le_rfl, fun k hOn hk => ?_⟩
    simp only [max_le_iff] at hOn
    have hk₀ : 0 < k := by omega
    exact transfer hk hOn.1 hTheta
      (hSource _ (generatorNativeSeed_pos compression hk₀) (hSeed k hOn.2.1 hk₀))
      (hCap k hk) (hGap k hOn.2.2 hk)

end Obfuscation.Theorem

end
