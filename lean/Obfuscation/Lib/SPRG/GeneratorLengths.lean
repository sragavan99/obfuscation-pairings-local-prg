module

public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Lib.SPRG.SubexponentialReserve

/-!
Outside Lean: `Mathlib.Algebra.Order.Archimedean.Basic` (`exists_rat_btwn`),
`Mathlib.Algebra.Order.Floor.Semiring` (`Nat.ceil_le`, `Nat.ceil_lt_add_one`,
`Nat.le_ceil`, `Nat.le_floor`), `Mathlib.Data.Nat.Log` (`Nat.clog_pos`,
`Nat.clog_le_iff_le_pow`), and `Mathlib.Analysis.SpecialFunctions.Pow.Real`
(`Real.rpow_add`, `Real.rpow_mul`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`).

These lemmas check the choice of compression, the tape count and the activity
onset in `rem:prg-from-hypothesis`.
-/

@[expose] public section

namespace Obfuscation.Theorem

open Obfuscation.SPRG Obfuscation.Statements

theorem generatorCompression_lt_one {compression : ℚ} {stretch : ℝ}
    (hStretch : 0 < stretch) (hCompression : (compression : ℝ) < stretch / (1 + stretch)) :
    (compression : ℝ) < 1 :=
  hCompression.trans ((div_lt_iff₀ (by positivity)).2 (by linarith))

/-- Every generator exponent in the stated range admits rational compression with
strict slack for both the stretch and the native security exponent. -/
theorem exists_generatorCompression {cS stretch : ℝ} {cG : ℚ}
    (hcS : 0 < cS) (hStretch : 0 < stretch) (hcG : 0 < cG)
    (hRange : (cG : ℝ) < min cS stretch / (1 + min cS stretch)) :
    ∃ compression : ℚ, 0 < compression ∧ (compression : ℝ) < stretch / (1 + stretch) ∧
      (cG : ℝ) < min (compression : ℝ) (cS * (1 - (compression : ℝ))) := by
  let nu := min cS stretch
  have hnu : 0 < nu := lt_min hcS hStretch
  have hCompare {x : ℝ} (h : nu ≤ x) : nu / (1 + nu) ≤ x / (1 + x) := by
    apply (div_le_div_iff₀ (by positivity) (by linarith)).2
    nlinarith only [h]
  have hStretchRange := hRange.trans_le (hCompare (min_le_right cS stretch))
  have hSourceRange := hRange.trans_le (hCompare (min_le_left cS stretch))
  have hSourceRoom : (cG : ℝ) < 1 - (cG : ℝ) / cS := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1 + cS)).1 hSourceRange
    apply (lt_sub_iff_add_lt).2
    have hBound : (cG : ℝ) / cS < 1 - (cG : ℝ) := by
      apply (div_lt_iff₀ hcS).2
      nlinarith only [h]
    linarith
  obtain ⟨compression, hLower, hUpper⟩ := exists_rat_btwn (lt_min hStretchRange hSourceRoom)
  have hPos : (0 : ℝ) < compression := (show 0 < (cG : ℝ) by exact_mod_cast hcG).trans hLower
  have hSec : (cG : ℝ) / cS < 1 - (compression : ℝ) := by
    linarith [hUpper.trans_le (min_le_right (stretch / (1 + stretch)) (1 - (cG : ℝ) / cS))]
  exact ⟨compression, by exact_mod_cast hPos, hUpper.trans_le (min_le_left _ _),
    lt_min hLower (by rw [mul_comm cS]; exact (div_lt_iff₀ hcS).1 hSec)⟩

/-- At every positive generator length the native length is positive. -/
theorem generatorNativeSeed_pos (compression : ℚ) {k : ℕ} (hk : 0 < k) :
    0 < generatorNativeSeed compression k := by
  unfold generatorNativeSeed
  exact Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)

/-- Nonnegative compression gives a native length at most the supplied seed length. -/
theorem generatorNativeSeed_le {compression : ℚ} (hCompression : 0 ≤ (compression : ℝ))
    {k : ℕ} (hk : 0 < k) : generatorNativeSeed compression k ≤ k := by
  apply Nat.ceil_le.2
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hk₁ (show 1 - (compression : ℝ) ≤ 1 by linarith)

/-- Taking the native power after rounding the length up keeps the real lower bound. -/
theorem generatorNativeSeed_pow_lower (compression : ℚ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (k : ℝ) ^ ((1 - (compression : ℝ)) * r) ≤ (generatorNativeSeed compression k : ℝ) ^ r := by
  rw [Real.rpow_mul (Nat.cast_nonneg k)]
  exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hr

/-- The tape width at positive native lengths is positive. -/
theorem nativeTapeLength_pos {compression : ℚ} {k : ℕ} (hk : 0 < k) (e : ℕ) :
    0 < tapeLength (generatorNativeSeed compression k) e := by
  unfold tapeLength logLength
  exact Nat.mul_pos (generatorNativeSeed_pos compression hk)
    (pow_pos (Nat.clog_pos (by decide) (by omega)) _)

/-- Whole packed tapes fit into the compiler's seed. -/
theorem generatorTapeCount_mul_le (e : ℕ) (compression : ℚ) (k : ℕ) :
    generatorTapeCount e compression k * tapeLength (generatorNativeSeed compression k) e ≤ k :=
  Nat.div_mul_le_self _ _

theorem generatorTapeCount_le (e : ℕ) (compression : ℚ) (k : ℕ) :
    generatorTapeCount e compression k ≤ k :=
  Nat.div_le_self _ _

private theorem ceil_rpow_le_double {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    (Nat.ceil ((k : ℝ) ^ r) : ℝ) ≤ 2 * (k : ℝ) ^ r := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hPow : (1 : ℝ) ≤ (k : ℝ) ^ r := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hk₁ hr
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ (k : ℝ) ^ r by positivity)
  linarith

private theorem eventual_tapeLength_le {compression : ℚ} (h0 : 0 ≤ (compression : ℝ))
    (h1 : (compression : ℝ) ≤ 1) (e : ℕ) {slack : ℝ} (hSlack : 0 < slack) :
    ∃ onset : ℕ, ∀ k ≥ onset, 0 < k →
      (tapeLength (generatorNativeSeed compression k) e : ℝ) ≤
        (2 : ℝ) ^ (e + 1 : ℕ) * (k : ℝ) ^ (1 - (compression : ℝ) + slack) := by
  let q := min (slack / ((e : ℝ) + 1)) 1
  have hq : 0 < q := lt_min (by positivity) zero_lt_one
  have hq₁ : q ≤ 1 := min_le_right _ _
  have hExponent : q * (e : ℝ) ≤ slack := by
    have h := (le_div_iff₀ (by positivity : 0 < (e : ℝ) + 1)).1 (min_le_left (slack / ((e : ℝ) + 1)) 1)
    change q * ((e : ℝ) + 1) ≤ slack at h
    linarith
  obtain ⟨onset, hOnset⟩ := LFN.eventualPolynomialCap 2 hq hq₁
  refine ⟨onset, fun k hkOn hk => ?_⟩
  let m := generatorNativeSeed compression k
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (m : ℝ) ≤ 2 * (k : ℝ) ^ (1 - (compression : ℝ)) :=
    ceil_rpow_le_double hk (sub_nonneg.mpr h1)
  have hCap : m + 2 ≤ 2 ^ Nat.ceil ((k : ℝ) ^ q) := calc
    _ ≤ k + 2 := Nat.add_le_add_right (generatorNativeSeed_le h0 hk) _
    _ ≤ (k + 1) ^ 2 := by nlinarith only [show 1 ≤ k by omega]
    _ ≤ subexponentialTestSize k q := hOnset k hk hkOn
    _ ≤ _ := by
      unfold subexponentialTestSize
      apply Nat.floor_le_of_le
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hLog : (logLength m : ℝ) ≤ 2 * (k : ℝ) ^ q :=
    (show (logLength m : ℝ) ≤ (Nat.ceil ((k : ℝ) ^ q) : ℝ) by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hCap).trans
      (ceil_rpow_le_double hk hq.le)
  unfold tapeLength
  push_cast
  change (m : ℝ) * (logLength m : ℝ) ^ e ≤ _
  calc
    _ ≤ (2 * (k : ℝ) ^ (1 - (compression : ℝ))) * (2 * (k : ℝ) ^ q) ^ e :=
      mul_le_mul hm (pow_le_pow_left₀ (by positivity) hLog _) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (e + 1 : ℕ) * (k : ℝ) ^ (1 - (compression : ℝ) + q * (e : ℝ)) := by
      rw [mul_pow, pow_succ, Real.rpow_add (by exact_mod_cast hk),
        Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk₁ (by linarith)) (by positivity)

/-- The packed tape count eventually dominates each positive power strictly below
the compression exponent. Flooring the quotient is handled by rounding the lower
bound up before comparing the tape count. -/
theorem eventual_generatorTapeCount {compression : ℚ} (hCompression₁ : (compression : ℝ) < 1)
    (e : ℕ) {power : ℝ} (hPower : 0 < power) (hLt : power < (compression : ℝ)) :
    ∃ onset : ℕ, ∀ k ≥ onset, 0 < k → (k : ℝ) ^ power ≤ (generatorTapeCount e compression k : ℝ) := by
  let slack := ((compression : ℝ) - power) / 2
  let p := 1 - (compression : ℝ) + slack
  let factor : ℝ := (2 : ℝ) ^ (e + 1 : ℕ)
  have hSlack : 0 < slack := by dsimp only [slack]; linarith
  obtain ⟨nTape, hTape⟩ := eventual_tapeLength_le (hPower.le.trans hLt.le) hCompression₁.le e hSlack
  have hSum : p + power < 1 := by dsimp only [p, slack]; linarith
  obtain ⟨nPower, hCompare⟩ :=
    eventualPowerFactor (factor := 2 * factor) (by dsimp only [factor]; positivity) hSum
  refine ⟨max nTape nPower, fun k hOn hk => ?_⟩
  simp only [max_le_iff] at hOn
  let width := tapeLength (generatorNativeSeed compression k) e
  have hBound : (Nat.ceil ((k : ℝ) ^ power) : ℝ) * (width : ℝ) ≤ k := calc
    _ ≤ (2 * (k : ℝ) ^ power) * (factor * (k : ℝ) ^ p) :=
      mul_le_mul (ceil_rpow_le_double hk hPower.le) (hTape k hOn.1 hk)
        (by positivity) (by positivity)
    _ = (2 * factor) * (k : ℝ) ^ (p + power) := by
      rw [Real.rpow_add (by exact_mod_cast hk : (0 : ℝ) < k) p power]
      ring
    _ ≤ _ := by simpa only [Real.rpow_one] using hCompare k hk hOn.2
  have hCount : Nat.ceil ((k : ℝ) ^ power) ≤ generatorTapeCount e compression k :=
    (Nat.le_div_iff_mul_le (nativeTapeLength_pos hk e)).2 (by exact_mod_cast hBound)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hCount)

/-- Every fixed native onset is eventually exceeded at compressed lengths. -/
theorem eventual_generatorNativeSeed_ge {compression : ℚ} (hCompression₁ : (compression : ℝ) < 1)
    (onset : ℕ) : ∃ cutoff : ℕ, ∀ k ≥ cutoff, 0 < k → onset ≤ generatorNativeSeed compression k := by
  obtain ⟨cutoff, hCutoff⟩ := eventualPowerFactor (factor := (onset : ℝ) + 1) (p := 0)
    (by positivity) (sub_pos.mpr hCompression₁)
  refine ⟨cutoff, fun k hkOn hk => ?_⟩
  have h := hCutoff k hk hkOn
  rw [Real.rpow_zero, mul_one] at h
  have hm : (onset : ℝ) ≤ (generatorNativeSeed compression k : ℝ) :=
    (by linarith : (onset : ℝ) ≤ (k : ℝ) ^ (1 - (compression : ℝ))).trans (Nat.le_ceil _)
  exact_mod_cast hm

/-- Beyond one onset both the packed tape count and the available prefix suffice. -/
theorem eventual_generatorIsActive {B : Family} (hStretch : 0 < B.stretch)
    (e : ℕ) {compression : ℚ} (hCompression : 0 < compression)
    (hLt : (compression : ℝ) < B.stretch / (1 + B.stretch)) :
    ∃ onset : ℕ, ∀ k ≥ onset, 2 ≤ k → generatorIsActive B e compression k := by
  have h0 : 0 < (compression : ℝ) := by exact_mod_cast hCompression
  have h1 := generatorCompression_lt_one hStretch hLt
  obtain ⟨nTape, hTape⟩ := eventual_generatorTapeCount h1 e
    (power := (compression : ℝ) / 2) (by linarith) (by linarith)
  have hStretchSlack : 1 < (1 - (compression : ℝ)) * (1 + B.stretch) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1 + B.stretch)).1 hLt
    nlinarith only [h]
  obtain ⟨nStretch, hStretchCut⟩ := eventualPowerFactor (factor := 2) (by norm_num) hStretchSlack
  refine ⟨max nTape nStretch, fun k hOn hk => ?_⟩
  simp only [max_le_iff] at hOn
  have hk₀ : 0 < k := by omega
  refine ⟨?_, ?_⟩
  · have h : 0 < (generatorTapeCount e compression k : ℝ) :=
      (Real.rpow_pos_of_pos (by exact_mod_cast hk₀) _).trans_le (hTape k hOn.1 hk₀)
    exact_mod_cast h
  · unfold outputLength
    apply Nat.le_floor
    push_cast
    have h := (hStretchCut k hk₀ hOn.2).trans
      (generatorNativeSeed_pow_lower compression k (r := 1 + B.stretch) (by positivity))
    simpa only [Real.rpow_one] using h

end Obfuscation.Theorem

end
