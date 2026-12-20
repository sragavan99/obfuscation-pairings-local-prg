module

public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Lib.SPRG.TwoStageSecurity
import Obfuscation.Lib.CompilerProof.HybridCount
import Obfuscation.Lib.CompilerProof.TwoStageSecurity
import Obfuscation.Lib.SPRG.PolynomialCap

/-!
Outside Lean: Mathlib's nonnegative real powers (`NNReal.rpow_add`,
`NNReal.rpow_le_rpow_of_exponent_le`), real exponentials and logarithms
(`Real.add_one_le_exp`, `Real.exp_natCast_mul`, `Real.log_le_sub_one_of_pos`),
floor and ceiling inequalities, finite suprema and natural polynomial evaluation.

The regime estimates for `cor:main-subexp` and `cor:main-poly` apply to any fixed Theorem 1
construction with its concrete security guarantee. The width-based gap
bounds the primitive gaps and the per-comparison statistical terms.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainConstruction

open scoped NNReal
open Obfuscation.Statements (asm_bilateral subexponentialGap subexponentialTestSize)

private def widthGap (w : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ (-((w : ℝ) ^ (4 : ℕ)))

private theorem width_bounds (C : MainConstruction) (s : PublicShape) :
    32 ≤ C.width s ∧ s.security ≤ C.width s ∧ s.inputs ≤ C.width s := by
  change 32 ≤ C.scale.width s.security s.inputs s.size s.outputs ∧
    s.security ≤ C.scale.width s.security s.inputs s.size s.outputs ∧
    s.inputs ≤ C.scale.width s.security s.inputs s.size s.outputs
  unfold CompilerScale.width
  omega

private theorem le_innerY {C : MainConstruction} {s : PublicShape}
    (securityPower : 0 < C.scale.securityExponent) (B : SPRG.Family) (c : ℚ) (i : ℕ) :
    C.width s ≤ C.innerY s B c i := by
  have hMu : C.width s ≤ (C.dimensions s).mu := Nat.le_pow securityPower
  unfold innerY nextPowerOfTwo
  exact hMu.trans ((show (C.dimensions s).mu ≤ _ by omega).trans (Nat.le_pow_clog (by decide) _))

private theorem badMass_le_widthGap {theta : unitInterval} {w : ℕ}
    (hTheta : 0 < (theta : ℝ)) (hOnset : Nat.ceil (1 / (theta : ℝ)) ≤ w) :
    badMass theta (w ^ 5) ≤ widthGap w := by
  have hInv : 1 / (theta : ℝ) ≤ (w : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hOnset)
  have hMass := (div_le_iff₀ hTheta).mp hInv
  have hPower := mul_le_mul_of_nonneg_right hMass
    (pow_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w) 4)
  have hBase := sub_nonneg.mpr theta.property.2
  have hExp : 1 - (theta : ℝ) ≤ Real.exp (-(theta : ℝ)) := by
    linarith [Real.add_one_le_exp (-(theta : ℝ))]
  have hLog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  apply NNReal.coe_le_coe.mp
  unfold badMass widthGap
  rw [NNReal.coe_pow, Real.coe_toNNReal _ hBase, NNReal.coe_rpow]
  change (1 - (theta : ℝ)) ^ (w ^ 5) ≤ (2 : ℝ) ^ (-((w : ℝ) ^ (4 : ℕ)))
  calc
    _ ≤ Real.exp (-(theta : ℝ)) ^ (w ^ 5) := pow_le_pow_left₀ hBase hExp _
    _ = Real.exp (((w ^ 5 : ℕ) : ℝ) * -(theta : ℝ)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-((w : ℝ) ^ (4 : ℕ))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [hPower]
    _ ≤ (2 : ℝ) ^ (-((w : ℝ) ^ (4 : ℕ))) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have hNonpos : -((w : ℝ) ^ (4 : ℕ)) ≤ 0 := neg_nonpos.mpr (by positivity)
      simpa using mul_le_mul_of_nonpos_right hLog hNonpos

private theorem statistics_le_widthGap {C : MainConstruction} {B : SPRG.Family}
    {F : def_pairing} {P : PairingImplementation F} {c : ℚ} {jP : ℕ}
    (hFixed : C.FixedParameters B P c jP) {s : PublicShape} (hs : 0 < s.security)
    (ho : 0 < s.outputs) (hn : 2 ≤ s.inputs) {theta : unitInterval}
    (hBad : badMass theta (C.width s ^ 5) ≤ widthGap (C.width s)) :
    C.statistics s B c theta ≤
      2 * (compilerHybridLoss s.inputs : ℝ≥0) *
        ((C.statisticsMajorant.eval (C.width s) : ℕ) : ℝ≥0) * widthGap (C.width s) := by
  obtain ⟨_, hExponent, _, _, _, _, _, _, _, _, _, _, _, hShapes⟩ := hFixed
  obtain ⟨_, hRecord, _, _, _, hGenNat⟩ := hShapes s hs ho hn
  let p : ℝ≥0 := (C.statisticsMajorant.eval (C.width s) : ℕ)
  let e := widthGap (C.width s)
  have hSup : (Finset.Icc 2 s.inputs).sup (C.feStatistics s B c theta) ≤ p * e := by
    apply Finset.sup_le_iff.mpr
    intro i hi
    have hInner : C.width s ≤ C.innerY s B c i := le_innerY (by omega) B c i
    have hGroupWidth : C.width s ≤ C.groupW s B c i := hInner.trans (Nat.le_add_right _ _)
    have hCopy := Nat.pow_le_pow_left hInner 5
    have hBadInner : badMass theta (C.innerY s B c i ^ 5) ≤ e := by
      refine le_trans ?_ hBad
      apply pow_le_pow_right_of_le_one' ?_ hCopy
      exact Real.toNNReal_le_iff_le_coe.mpr (by
        rw [NNReal.coe_one]
        linarith [theta.property.1])
    have hField : (2 : ℝ≥0) ^ (-(2 * (C.groupW s B c i : ℝ) ^ (4 : ℕ))) ≤ e := by
      have hWidth : (C.width s : ℝ) ≤ C.groupW s B c i := by exact_mod_cast hGroupWidth
      have hPower := pow_le_pow_left₀ (Nat.cast_nonneg (C.width s) : (0 : ℝ) ≤ _) hWidth 4
      apply NNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      apply neg_le_neg
      linarith [pow_nonneg (Nat.cast_nonneg (C.groupW s B c i) : (0 : ℝ) ≤ _) 4]
    have hRecordNat := (hRecord i hi).2.2.2
    have hCountNat : 1 + C.fieldCharge s B c i ≤
        C.statisticsMajorant.eval (C.width s) := by omega
    have hCount : 1 + (C.fieldCharge s B c i : ℝ≥0) ≤ p := by
      dsimp only [p]
      exact_mod_cast hCountNat
    unfold feStatistics
    calc
      _ ≤ e + (C.fieldCharge s B c i : ℝ≥0) * e := by gcongr
      _ = (1 + (C.fieldCharge s B c i : ℝ≥0)) * e := by rw [add_mul, one_mul]
      _ ≤ p * e := by gcongr
  have hCounts := compiler_count_le_loss s.inputs
  have hFE : (compilerFECount s.inputs : ℝ≥0) ≤ (compilerHybridLoss s.inputs : ℝ≥0) := by
    exact_mod_cast (show compilerFECount s.inputs ≤ compilerHybridLoss s.inputs by omega)
  have hGen : (C.generatorComparisons s : ℝ≥0) ≤ (compilerHybridLoss s.inputs : ℝ≥0) * p := by
    dsimp only [p]
    exact_mod_cast hGenNat
  unfold statistics
  calc
    _ ≤ (compilerHybridLoss s.inputs : ℝ≥0) * (p * e) +
        ((compilerHybridLoss s.inputs : ℝ≥0) * p) * e := by gcongr
    _ = _ := by ring

private theorem gap_le_eventually {C : MainConstruction} {B : SPRG.Family}
    {F : def_pairing} {P : PairingImplementation F} {c : ℚ} {jP : ℕ}
    (hFixed : C.FixedParameters B P c jP) {theta : unitInterval} (hTheta : 0 < (theta : ℝ)) :
    ∃ onset ≥ 1, ∀ s : PublicShape, onset ≤ s.security →
      0 < s.outputs → 2 ≤ s.inputs →
      C.gap s B c theta (widthGap (C.width s)) (widthGap (C.width s)) ≤
        subexponentialGap s.security 1 1 := by
  let bound := Polynomial.C 2 *
    (C.lossMajorant + (Polynomial.X + Polynomial.C 2) ^ 2 * C.statisticsMajorant)
  obtain ⟨degree, hDegree⟩ := poly_eval_le_pow bound
  obtain ⟨powerOnset, hPowerOnset⟩ := eventually_pow_succ_le_two_pow degree
  refine ⟨max 1 (max powerOnset (Nat.ceil (1 / (theta : ℝ)))), by omega, ?_⟩
  intro s hs hOut hIn
  let w := C.width s
  let e := widthGap w
  obtain ⟨hw, hSec, hInputs⟩ := width_bounds C s
  have hwOnset : powerOnset ≤ w := by dsimp only [w]; omega
  have hMassOnset : Nat.ceil (1 / (theta : ℝ)) ≤ w := by dsimp only [w]; omega
  have hBad := badMass_le_widthGap hTheta hMassOnset
  have hStat := statistics_le_widthGap hFixed (by omega) hOut hIn hBad
  have hCount : (2 : ℝ≥0) ^ (s.inputs ^ 2 : ℕ) ≤ (2 : ℝ≥0) ^ (w ^ 2 : ℕ) := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hInputs 2)
  have hPoly : ((bound.eval w : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ w := by
    exact_mod_cast (hDegree w (by omega)).trans
      ((Nat.pow_le_pow_left (Nat.le_succ w) degree).trans (hPowerOnset w hwOnset))
  have hBase : (w : ℝ) ≥ 2 := by exact_mod_cast (show 2 ≤ w by omega)
  have hSecurity : (s.security : ℝ) ≤ w := by exact_mod_cast hSec
  unfold gap
  push_cast
  calc
    _ ≤ (2 : ℝ≥0) ^ (s.inputs ^ 2 : ℕ) * ((C.lossMajorant.eval w : ℕ) : ℝ≥0) * (e + e) +
        2 * (compilerHybridLoss s.inputs : ℝ≥0) * ((C.statisticsMajorant.eval w : ℕ) : ℝ≥0) * e := by
      gcongr
    _ ≤ (2 : ℝ≥0) ^ (w ^ 2 : ℕ) * ((C.lossMajorant.eval w : ℕ) : ℝ≥0) * (e + e) +
        2 * (((w : ℝ≥0) + 2) ^ (2 : ℕ) * (2 : ℝ≥0) ^ (w ^ 2 : ℕ)) *
          ((C.statisticsMajorant.eval w : ℕ) : ℝ≥0) * e := by
      unfold compilerHybridLoss
      push_cast
      gcongr
    _ = (2 : ℝ≥0) ^ (w ^ 2 : ℕ) * ((bound.eval w : ℕ) : ℝ≥0) * e := by
      simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      push_cast
      ring
    _ ≤ (2 : ℝ≥0) ^ (w ^ 2 : ℕ) * (2 : ℝ≥0) ^ w * e := by gcongr
    _ ≤ _ := by
      unfold subexponentialGap e widthGap
      rw [Real.rpow_one, one_mul, ← NNReal.rpow_natCast, ← NNReal.rpow_natCast,
        ← NNReal.rpow_add (by norm_num), ← NNReal.rpow_add (by norm_num)]
      push_cast
      apply NNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      have hSquare : (2 : ℝ) ≤ (w : ℝ)^2 := by nlinarith
      have hFourth := mul_le_mul_of_nonneg_right hSquare (sq_nonneg (w : ℝ))
      nlinarith only [hFourth, hSecurity, hBase, sq_nonneg ((w : ℝ) - 1)]

private theorem hardness_of_scale {w k power degree : ℕ} {c : ℝ}
    (hw : 1 ≤ w) (hPower : 0 < power) (hNative : w ^ power ≤ k)
    (hc : 0 ≤ c) (hDegree : (degree : ℝ) ≤ (power : ℝ) * c) :
    w ≤ k ∧ (w : ℝ) ^ degree ≤ (k : ℝ) ^ c := by
  have hwReal : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hNativeReal : (w : ℝ) ^ power ≤ k := by exact_mod_cast hNative
  refine ⟨(Nat.le_pow hPower).trans hNative, ?_⟩
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (w : ℝ) ^ ((power : ℝ) * c) := Real.rpow_le_rpow_of_exponent_le hwReal hDegree
    _ = ((w : ℝ) ^ power) ^ c := by
      rw [Real.rpow_mul (Nat.cast_nonneg w), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hNativeReal hc

private theorem nativeHardness {C : MainConstruction} {B : SPRG.Family} {c : ℚ} {cS : ℝ}
    {s : PublicShape} (hc : 0 < c) (hFit : (c : ℝ) ≤ cS)
    (hLengths : ∀ m ∈ C.nativeLengths s B c,
      C.width s ^ (5 * constructionExponent B c) ≤ m) :
    ∀ m ∈ C.nativeLengths s B c, C.width s ≤ m ∧
      (C.width s : ℝ) ^ (40 : ℕ) ≤ (m : ℝ) ^ cS := by
  have hcReal : 0 < (c : ℝ) := by exact_mod_cast hc
  have hJ : 1 / (c : ℝ) ≤ (powerDenominator c : ℝ) := by
    unfold powerDenominator
    push_cast
    linarith only [Nat.lt_floor_add_one (1 / (c : ℝ))]
  have hJcS := ((div_le_iff₀ hcReal).mp hJ).trans
    (mul_le_mul_of_nonneg_left hFit (Nat.cast_nonneg (powerDenominator c)))
  have hB : (2 : ℝ) ≤ (stretchDenominator B : ℝ) := by
    exact_mod_cast (show 2 ≤ stretchDenominator B by unfold stretchDenominator; omega)
  have hPowerPos : 0 < 5 * constructionExponent B c := by
    unfold constructionExponent powerDenominator stretchDenominator
    positivity
  have hDegree : (40 : ℝ) ≤ ((5 * constructionExponent B c : ℕ) : ℝ) * cS := calc
    _ ≤ (20 : ℝ) * ((powerDenominator c : ℝ) * cS) * (stretchDenominator B : ℝ) := by
      have hLower := mul_le_mul_of_nonneg_right hJcS (Nat.cast_nonneg (stretchDenominator B))
      linarith
    _ = _ := by unfold constructionExponent; push_cast; ring
  intro m hm
  exact hardness_of_scale (by have := (width_bounds C s).1; omega) hPowerPos
    (hLengths m hm) (hcReal.le.trans hFit) (by simpa only [Nat.cast_ofNat] using hDegree)

private theorem pairingHardness {C : MainConstruction} {B : SPRG.Family}
    {F : def_pairing} {P : PairingImplementation F} {c : ℚ} {jP : ℕ} {cP : ℝ}
    {s : PublicShape} (hjP : 6 ≤ jP) (hFit : (1 : ℝ) / jP ≤ cP)
    (hParameters : ∀ κ ∈ C.groupParameters s P B c jP, C.width s ^ (64 * jP) ≤ κ) :
    ∀ κ ∈ C.groupParameters s P B c jP, C.width s ≤ κ ∧
      (C.width s : ℝ) ^ (64 : ℕ) ≤ (κ : ℝ) ^ cP := by
  have hjPReal : 0 < (jP : ℝ) := by exact_mod_cast (show 0 < jP by omega)
  have hJcP := (div_le_iff₀ hjPReal).mp hFit
  have hcP : 0 ≤ cP := (div_nonneg (by norm_num) hjPReal.le).trans hFit
  have hDegree : (64 : ℝ) ≤ ((64 * jP : ℕ) : ℝ) * cP := by
    push_cast
    linarith
  intro κ hκ
  exact hardness_of_scale (by have := (width_bounds C s).1; omega) (by omega)
    (hParameters κ hκ) hcP (by simpa only [Nat.cast_ofNat] using hDegree)

private theorem sourceGap_le_widthGap {k w : ℕ} {c rate : ℝ}
    (hHard : (w : ℝ) ^ (4 : ℕ) ≤ rate * (k : ℝ) ^ c) :
    subexponentialGap k c rate ≤ widthGap w :=
  NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hHard)

private theorem sourceGap_le_widthGap_of_rate {k w degree : ℕ} {c rate : ℝ}
    (hw : 1 ≤ w) (hRate : 0 < rate) (hRateOnset : Nat.ceil (1 / rate) ≤ w) (hDegree : 5 ≤ degree)
    (hHard : (w : ℝ) ^ degree ≤ (k : ℝ) ^ c) :
    subexponentialGap k c rate ≤ widthGap w := by
  have hInv : (1 : ℝ) / rate ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hRateOnset)
  have hLower := (div_le_iff₀ hRate).mp hInv
  have hPower : (w : ℝ) ^ (5 : ℕ) ≤ (w : ℝ) ^ degree := by
    exact pow_le_pow_right₀ (by exact_mod_cast hw) hDegree
  have hAbsorb := mul_le_mul_of_nonneg_right hLower (pow_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w) 4)
  apply sourceGap_le_widthGap
  calc
    _ ≤ rate * (w : ℝ) ^ (5 : ℕ) := by nlinarith only [hAbsorb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPower.trans hHard) hRate.le

private theorem native_expCap {lambda w overhead k degree : ℕ} {c : ℝ}
    (hw : 2 ≤ w) (hSec : lambda ≤ w) (hOverhead : overhead ≤ 2 ^ w) (hDegree : 2 ≤ degree)
    (hHard : (w : ℝ) ^ degree ≤ (k : ℝ) ^ c) :
    2 ^ lambda + overhead ≤ subexponentialTestSize k c := by
  have hCap : 2 ^ lambda + overhead ≤ 2 ^ (w + 1) := by
    rw [pow_succ]
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) hSec
    omega
  have hPower : w + 1 ≤ w ^ degree := by
    have hSquare : w + 1 ≤ w ^ 2 := by nlinarith
    exact hSquare.trans (Nat.pow_le_pow_right (by omega) hDegree)
  apply hCap.trans
  apply Nat.le_floor
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact (show ((w + 1 : ℕ) : ℝ) ≤ (w : ℝ) ^ degree by exact_mod_cast hPower).trans hHard

private theorem native_polyCap {lambda w k overhead capDegree reserveDegree : ℕ}
    (hk : 0 < k) (hSec : lambda ≤ w) (hWidth : w ≤ k)
    (hOverhead : overhead ≤ w ^ reserveDegree) :
    (lambda + 1) ^ capDegree + overhead ≤ (k + 1) ^ (max capDegree reserveDegree + 1) := by
  have hCap : (lambda + 1) ^ capDegree ≤ (k + 1) ^ max capDegree reserveDegree :=
    (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hReserve : overhead ≤ (k + 1) ^ max capDegree reserveDegree :=
    hOverhead.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  calc
    _ ≤ (k + 1) ^ max capDegree reserveDegree + (k + 1) ^ max capDegree reserveDegree :=
      Nat.add_le_add hCap hReserve
    _ ≤ _ := by
      rw [pow_succ, ← mul_two]
      exact Nat.mul_le_mul_left _ (by omega)

private theorem prgSecure_mono {m out t t' : ℕ} {A : SPRG.AtLength m out}
    {theta : unitInterval} {eps eps' : ℝ≥0} (h : A.Secure theta t eps)
    (hTest : t' ≤ t) (hGap : eps ≤ eps') :
    A.Secure theta t' eps' := by
  obtain ⟨g, hMean, hControl⟩ := h
  exact ⟨g, hMean, fun D hD => (hControl D (hD.trans hTest)).trans (NNReal.coe_le_coe.mpr hGap)⟩

private theorem pairingOverhead_le_prgOverhead (C : MainConstruction) (w : ℕ) :
    C.pairingOverhead.eval w ≤ C.prgOverhead.eval w := by
  simp [prgOverhead, Polynomial.eval_add]

/-- Substitute a pointwise reduction at each native PRG length. -/
theorem SecureFrom.ofReduction {C : MainConstruction} {B : SPRG.Family} {F : def_pairing}
    {P : PairingImplementation F} {c : ℚ} {jP : ℕ} {theta : unitInterval}
    {source : ℕ → ℕ → ℝ≥0 → Prop} {factor : ℝ≥0}
    (h : C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1)
    (reduction : ∀ m t eps, source m t eps → (B.atLength m).Secure theta t (factor * eps)) :
    C.SecureFrom B P c jP theta source factor := by
  intro s hs ho
  obtain ⟨hSmall, hFixed⟩ := h s hs ho
  refine ⟨hSmall, fun t epsS epsP assumptions => ?_⟩
  have hNative := fun m hm => reduction m _ _ (assumptions.1 m hm)
  simpa only [one_mul] using hFixed t (factor * epsS) epsP ⟨hNative, assumptions.2⟩

private theorem ioSecurityAt_of_native {C : MainConstruction} {B : SPRG.Family}
    {F : def_pairing} {P : PairingImplementation F} {c : ℚ} {jP lambda t : ℕ} {theta : unitInterval}
    (hSecure : C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1)
    (hPositive : 0 < lambda)
    (h : ∀ n size o, 0 < o → 2 ≤ n →
      let s : PublicShape := ⟨lambda, n, size, o⟩
      let eps := widthGap (C.width s)
      C.gap s B c theta eps eps ≤ subexponentialGap lambda 1 1 ∧
      (∀ m ∈ C.nativeLengths s B c, (B.atLength m).Secure theta
        (t + C.prgOverhead.eval (C.width s)) eps) ∧
      (∀ κ ∈ C.groupParameters s P B c jP,
        asm_bilateral F κ 2 3 1 (t + C.pairingOverhead.eval (C.width s)) eps)) :
    IOSecurityAt C.obfuscator lambda t (subexponentialGap lambda 1 1) := by
  apply ioSecurityAt_of_fixedPair
  intro size n o ho
  let s : PublicShape := ⟨lambda, n, size, o⟩
  have hShape := hSecure s hPositive ho
  by_cases hSmall : n ≤ 1
  · intro pair D hD
    exact ((hShape.1 t hSmall) pair D hD).trans zero_le
  · obtain ⟨hGap, hPRG, hPairing⟩ := h n size o ho (by omega)
    let eps := widthGap (C.width s)
    have hIO := hShape.2 t eps eps ⟨hPRG, hPairing⟩
    rw [one_mul] at hIO
    exact fun pair D hD => (hIO pair D hD).trans hGap

private theorem hardnessAtShape {C : MainConstruction} {B : SPRG.Family} {F : def_pairing}
    {P : PairingImplementation F} {c : ℚ} {jP : ℕ} {s : PublicShape} {cS cP : ℝ}
    (hFixed : C.FixedParameters B P c jP) (hc : 0 < c) (hjP : 6 ≤ jP)
    (hFit : (c : ℝ) ≤ cS) (hFitP : (1 : ℝ) / jP ≤ cP)
    (hSec : 0 < s.security) (hOut : 0 < s.outputs) (hIn : 2 ≤ s.inputs) :
    (∀ m ∈ C.nativeLengths s B c, C.width s ≤ m ∧ (C.width s : ℝ) ^ (40 : ℕ) ≤ (m : ℝ) ^ cS) ∧
    (∀ κ ∈ C.groupParameters s P B c jP,
      C.width s ≤ κ ∧ (C.width s : ℝ) ^ (64 : ℕ) ≤ (κ : ℝ) ^ cP) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hShapes⟩ := hFixed
  obtain ⟨_, _, hLengths, hGroups, _, _⟩ := hShapes s hSec hOut hIn
  exact ⟨nativeHardness hc hFit hLengths, pairingHardness hjP hFitP hGroups⟩

/-- The subexponential security bound for the obfuscator supplied by the concrete theorem. -/
theorem subexpSecurity {C : MainConstruction} {B : SPRG.Family} {F : def_pairing}
    {P : PairingImplementation F} {c : ℚ} {jP : ℕ} {theta : unitInterval}
    {cS cP : ℝ} {onsetS onsetP : ℕ}
    (hFixed : C.FixedParameters B P c jP)
    (hSecure : C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1)
    (hc : 0 < c) (hjP : 6 ≤ jP) (hTheta : 0 < (theta : ℝ))
    (hFit : (c : ℝ) ≤ cS) (hFitP : (1 : ℝ) / jP ≤ cP)
    (hPRG : PRGSubexp B theta cS onsetS) (hPairing : PairingSubexp F cP onsetP) :
    MainSubexpConclusion C.obfuscator := by
  obtain ⟨gapOnset, hGapOnset, hGap⟩ := gap_le_eventually hFixed hTheta
  obtain ⟨reserveDegree, hReserve⟩ := poly_eval_le_pow C.prgOverhead
  obtain ⟨reserveOnset, hReserveOnset⟩ := eventually_pow_succ_le_two_pow reserveDegree
  let onset := max gapOnset (max reserveOnset (max onsetS onsetP))
  have hAtSize (lambda : ℕ) (hOnset : onset ≤ lambda) :
      IOSecurityAt C.obfuscator lambda (2 ^ lambda) (subexponentialGap lambda 1 1) := by
    have hLambda : 0 < lambda := by dsimp only [onset] at hOnset; omega
    apply ioSecurityAt_of_native hSecure hLambda
    intro n size o ho hn
    let s : PublicShape := ⟨lambda, n, size, o⟩
    let w := C.width s
    obtain ⟨hw, hSec, _⟩ := width_bounds C s
    obtain ⟨hS, hP⟩ := hardnessAtShape (s := s) hFixed hc hjP hFit hFitP hLambda ho hn
    have hOnWidth : onset ≤ w := hOnset.trans hSec
    have hBudget : C.prgOverhead.eval w ≤ 2 ^ w :=
      (hReserve w (by omega)).trans ((Nat.pow_le_pow_left (Nat.le_succ w) reserveDegree).trans
        (hReserveOnset w (by dsimp only [onset] at hOnWidth; omega)))
    have hGapAtShape : gapOnset ≤ lambda := by dsimp only [onset] at hOnset; omega
    refine ⟨hGap s hGapAtShape ho hn, ?_, ?_⟩
    · intro m hm
      obtain ⟨hWidth, hHard⟩ := hS m hm
      have hSource := hPRG m (by omega) (by dsimp only [onset] at hOnWidth; omega)
      have hCap := native_expCap (by omega) hSec hBudget (by decide) hHard
      have hExp : (w : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) ^ cS :=
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega)) (by decide : 4 ≤ 40)).trans hHard
      exact prgSecure_mono hSource hCap (sourceGap_le_widthGap (by simpa only [one_mul] using hExp))
    · intro κ hκ
      obtain ⟨hWidth, hHard⟩ := hP κ hκ
      have hSource := hPairing κ (by omega) (by dsimp only [onset] at hOnWidth; omega)
      have hCap := native_expCap (by omega) hSec
        ((pairingOverhead_le_prgOverhead C w).trans hBudget) (by decide) hHard
      have hExp : (w : ℝ) ^ (4 : ℕ) ≤ (κ : ℝ) ^ cP :=
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega)) (by decide : 4 ≤ 64)).trans hHard
      intro D hD
      exact (hSource D (hD.trans hCap)).trans (sourceGap_le_widthGap (by simpa only [one_mul] using hExp))
  refine ⟨onset, by dsimp only [onset]; omega, hAtSize, ?_⟩
  intro coefficient degree hCoefficient lambda hOnset
  exact (hAtSize lambda (by omega)).mono
    (polynomialCap_le_two_pow hCoefficient (by omega) (by omega))

/-- The polynomial security bound for the same obfuscator. The rate for each cap is
absorbed into the onset for that cap. -/
theorem polySecurity {C : MainConstruction} {B : SPRG.Family} {F : def_pairing}
    {P : PairingImplementation F} {c : ℚ} {jP : ℕ} {theta : unitInterval} {cS cP : ℝ}
    (hFixed : C.FixedParameters B P c jP)
    (hSecure : C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1)
    (hc : 0 < c) (hjP : 6 ≤ jP) (hTheta : 0 < (theta : ℝ))
    (hFit : (c : ℝ) ≤ cS) (hFitP : (1 : ℝ) / jP ≤ cP)
    (hPRG : PRGPoly B theta cS) (hPairing : PairingPoly F cP) :
    MainPolyConclusion C.obfuscator := by
  obtain ⟨gapOnset, hGapOnset, hGap⟩ := gap_le_eventually hFixed hTheta
  obtain ⟨reserveDegree, hReserve⟩ := poly_eval_le_pow C.prgOverhead
  intro capDegree
  obtain ⟨rateS, onsetS, hRateS, _, hSourceS⟩ := hPRG (max capDegree reserveDegree + 1)
  obtain ⟨rateP, onsetP, hRateP, _, hSourceP⟩ := hPairing (max capDegree reserveDegree + 1)
  let onset := max gapOnset (max onsetS (max onsetP
    (max (Nat.ceil (1 / rateS)) (Nat.ceil (1 / rateP)))))
  refine ⟨onset, by dsimp only [onset]; omega, fun lambda hOnset => ?_⟩
  have hLambda : 0 < lambda := by dsimp only [onset] at hOnset; omega
  apply ioSecurityAt_of_native hSecure hLambda
  intro n size o ho hn
  let s : PublicShape := ⟨lambda, n, size, o⟩
  let w := C.width s
  obtain ⟨hw, hSec, _⟩ := width_bounds C s
  obtain ⟨hS, hP⟩ := hardnessAtShape (s := s) hFixed hc hjP hFit hFitP hLambda ho hn
  have hOnWidth : onset ≤ w := hOnset.trans hSec
  have hBudget := hReserve w (by omega)
  have hGapAtShape : gapOnset ≤ lambda := by dsimp only [onset] at hOnset; omega
  refine ⟨hGap s hGapAtShape ho hn, ?_, ?_⟩
  · intro m hm
    obtain ⟨hWidth, hHard⟩ := hS m hm
    have hmPos : 0 < m := by omega
    have hSource := hSourceS m hmPos (by dsimp only [onset] at hOnWidth; omega)
    have hCap := native_polyCap (capDegree := capDegree) hmPos hSec hWidth hBudget
    have hSourceGap := sourceGap_le_widthGap_of_rate (by omega) hRateS
      (by dsimp only [onset] at hOnWidth; omega) (by decide) hHard
    exact prgSecure_mono hSource hCap hSourceGap
  · intro κ hκ
    obtain ⟨hWidth, hHard⟩ := hP κ hκ
    have hκPos : 0 < κ := by omega
    have hSource := hSourceP κ hκPos (by dsimp only [onset] at hOnWidth; omega)
    have hCap := native_polyCap (capDegree := capDegree) hκPos hSec hWidth
      ((pairingOverhead_le_prgOverhead C w).trans hBudget)
    have hSourceGap := sourceGap_le_widthGap_of_rate (by omega) hRateP
      (by dsimp only [onset] at hOnWidth; omega) (by decide) hHard
    intro D hD
    exact (hSource D (hD.trans hCap)).trans hSourceGap

end Obfuscation.Theorem.MainConstruction

end
