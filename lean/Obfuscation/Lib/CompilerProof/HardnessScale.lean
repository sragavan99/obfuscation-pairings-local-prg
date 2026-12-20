module

public import Obfuscation.Statements.Compiler.Asymptotic
public import Obfuscation.Lib.CompilerDimensionBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open scoped NNReal

/-- Substitute the scaled security parameter into the primitive hardness power. -/
theorem scaledHardness {w : ℕ} (hw : 1 ≤ w) {c : ℝ} (hc : 0 < c) :
    (w : ℝ) ^ (4 : ℕ) ≤ ((w ^ (4 * Nat.ceil (1 / c)) : ℕ) : ℝ) ^ c := by
  have hc' : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
  have h := (div_le_iff₀ hc).mp hc'
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw)
  push_cast
  linarith

/-- The rounded root is the least integer at which the primitive onset is reached. -/
theorem rootCeil_le_iff {den onset w : ℕ} (hden : den ≠ 0) :
    compilerRootCeil den onset ≤ w ↔ onset ≤ w ^ den := by
  by_cases h : onset = 0
  · simp [compilerRootCeil, h]
  · rw [compilerRootCeil, ite_eq_right h, Nat.add_comm 1]
    change Nat.nthRoot den (onset - 1) < w ↔ onset ≤ w ^ den
    rw [Nat.nthRoot_lt_iff hden]
    omega

private theorem two_rpow_mono {x y : ℝ} (h : x ≤ y) :
    (2 : ℝ≥0) ^ x ≤ (2 : ℝ≥0) ^ y := by
  exact NNReal.coe_le_coe.mp (by
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h)

/-- Compare a scaled primitive gap to one with the common rate at the public width. -/
theorem scaledGap {k w : ℕ} {rate primitiveRate c : ℝ} (hrate : 0 ≤ rate)
    (hRate : rate ≤ primitiveRate) (hardness : (w : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) ^ c) :
    Statements.subexponentialGap k c primitiveRate ≤
      (2 : ℝ≥0) ^ (-(rate * (w : ℝ) ^ (4 : ℕ))) := by
  apply two_rpow_mono
  exact neg_le_neg (mul_le_mul hRate hardness (by positivity) (hrate.trans hRate))

/-- The exponential test and the polynomial reduction overhead fit the floored budget. -/
theorem subexponential_test_le {a : CompilerScale} {w lambda k : ℕ} {c : ℝ}
    (hw : 32 ≤ w) (hlambda : lambda ≤ w) (hred : a.reductionExponent ≤ w)
    (hardness : (w : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) ^ c) :
    2 ^ lambda + a.reductionOverhead w ≤ Statements.subexponentialTestSize k c := by
  have htest : 2 ^ lambda ≤ 2 ^ (w ^ 2) := by
    apply Nat.pow_le_pow_right (by decide)
    exact hlambda.trans (Nat.le_pow (by decide))
  have hoverhead : a.reductionOverhead w ≤ 2 ^ (w ^ 2) := by
    unfold CompilerScale.reductionOverhead
    calc
      _ ≤ w ^ w := Nat.pow_le_pow_right (by omega) hred
      _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
      _ = _ := by rw [← pow_mul, pow_two]
  have hsum : 2 ^ lambda + a.reductionOverhead w ≤ 2 ^ (w ^ 4) := calc
    _ ≤ 2 ^ (w ^ 2) + 2 ^ (w ^ 2) := Nat.add_le_add htest hoverhead
    _ = 2 ^ (w ^ 2 + 1) := by rw [pow_succ]; omega
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h : 2 ≤ w ^ 2 := (show 2 ≤ w by omega).trans (Nat.le_pow (by decide))
      calc
        _ ≤ w ^ 2 + w ^ 2 := Nat.add_le_add_left (by omega) _
        _ = 2 * w ^ 2 := by omega
        _ ≤ w ^ 2 * w ^ 2 := Nat.mul_le_mul_right _ h
        _ = _ := by ring
  unfold Statements.subexponentialTestSize
  apply Nat.le_floor
  refine (show ((2 ^ lambda + a.reductionOverhead w : ℕ) : ℝ) ≤ ((2 ^ (w ^ 4) : ℕ) : ℝ)
    from by exact_mod_cast hsum).trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_pow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hardness

/-- Widths are bounded by positive powers at every shape. -/
theorem primitiveParameterBounds (a : CompilerScale) (lambda n s o : ℕ)
    (hmu : 0 < a.securityExponent) (hk : 0 < a.seedExponent) :
    let d := compilerDimensions a lambda n s o
    d.w ≤ d.mu ∧ d.w ≤ d.d := by
  exact ⟨Nat.le_pow hmu, Nat.le_pow hk⟩

private theorem compiler_loss_factor_le (a : CompilerScale) (lambda n s o : ℕ)
    (hcap : a.dimensionExponent + 2 ≤ a.width lambda n s o) :
    let d := compilerDimensions a lambda n s o
    compilerHybridLoss n * (1 + d.stepLoss) ≤ 2 ^ (3 * d.w ^ 2) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let w := d.w
  let b := a.dimensionExponent
  change compilerHybridLoss n * (1 + d.stepLoss) ≤ 2 ^ (3 * w ^ 2)
  have hw : 32 ≤ w := by change 32 ≤ a.width lambda n s o; unfold CompilerScale.width; omega
  have hw0 : 0 < w := by omega
  have hn : n + 2 ≤ w := by change n + 2 ≤ a.width lambda n s o; unfold CompilerScale.width; omega
  have hcap' : b + 2 ≤ w := hcap
  obtain ⟨hR, _, hP, hT⟩ := compilerDimensions_circuitCaps a lambda n s o
  have hS : d.S ≤ w ^ b := by
    change w ^ a.circuitExponent ≤ w ^ a.dimensionExponent
    exact Nat.pow_le_pow_right hw0 (by unfold CompilerScale.dimensionExponent; omega)
  have hR' : d.R ≤ w ^ b := by
    refine le_trans ?_ hS
    refine le_trans ?_ hR
    exact le_mul_of_one_le_left' (Nat.one_le_pow _ _ hw0)
  have hP' : d.P ≤ w ^ b := hP.trans hT
  have hpow : 1 ≤ w ^ b := Nat.one_le_pow _ _ hw0
  have hstep : 1 + d.stepLoss ≤ w ^ (b + 1) := by
    unfold CompilerDimensions.stepLoss
    rw [pow_succ, Nat.mul_comm (w ^ b) w]
    have hsum : 1 + (2 * d.P + 2 * d.R + 1) ≤ 6 * (w ^ b) := by omega
    exact hsum.trans (Nat.mul_le_mul_right (w ^ b) (show 6 ≤ w by omega))
  have hwPow : w ≤ 2 ^ w := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hnSq : n ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (by omega) _
  unfold compilerHybridLoss
  calc
    _ ≤ (2 ^ w) ^ 2 * 2 ^ (w ^ 2) * (2 ^ w) ^ (b + 1) := by
      have hN : n + 2 ≤ 2 ^ w := hn.trans hwPow
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (Nat.pow_le_pow_right (by decide) hnSq))
        (hstep.trans (Nat.pow_le_pow_left hwPow _))
    _ = 2 ^ (w * 2 + w ^ 2 + w * (b + 1)) := by simp [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have h := Nat.mul_le_mul_left w (show b + 1 ≤ w by omega)
      have h' := Nat.mul_le_mul_left w (show 2 ≤ w by omega)
      rw [← pow_two] at h h'
      omega)

/-- Absorb the compiler's comparison count and its per-level loss into a width-dependent bound. -/
theorem gap_le_rpow (a : CompilerScale) (lambda n s o : ℕ)
    (hcap : a.dimensionExponent + 2 ≤ a.width lambda n s o)
    (rate : ℝ) (epsF epsG : ℝ≥0)
    (hF : epsF ≤ (2 : ℝ≥0) ^ (-(rate * (a.width lambda n s o : ℝ) ^ (4 : ℕ))))
    (hG : epsG ≤ (2 : ℝ≥0) ^ (-(rate * (a.width lambda n s o : ℝ) ^ (4 : ℕ)))) :
    let d := compilerDimensions a lambda n s o
    (compilerHybridLoss n : ℝ≥0) * (epsF + (d.stepLoss : ℝ≥0) * epsG) ≤
      (2 : ℝ≥0) ^ (3 * (d.w : ℝ) ^ (2 : ℕ) - rate * (d.w : ℝ) ^ (4 : ℕ)) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let u : ℝ≥0 := (2 : ℝ≥0) ^ (-(rate * (d.w : ℝ) ^ (4 : ℕ)))
  have hcount := compiler_loss_factor_le a lambda n s o hcap
  have hcount' : (compilerHybridLoss n : ℝ≥0) * (1 + (d.stepLoss : ℝ≥0)) ≤
      (2 : ℝ≥0) ^ (3 * d.w ^ 2 : ℕ) := by exact_mod_cast hcount
  calc
    _ ≤ (compilerHybridLoss n : ℝ≥0) * (u + (d.stepLoss : ℝ≥0) * u) := by
      gcongr
      · exact hF
      · exact hG
    _ = ((compilerHybridLoss n : ℝ≥0) * (1 + (d.stepLoss : ℝ≥0))) * u := by ring
    _ ≤ (2 : ℝ≥0) ^ (3 * d.w ^ 2 : ℕ) * u := mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = _ := by
      dsimp [u]
      rw [← NNReal.rpow_natCast, ← NNReal.rpow_add (by norm_num)]
      push_cast
      rw [sub_eq_add_neg]

/-- Once the width exceeds the inverse rate by this margin, the compiler gap has
the required exponential decay at the outer security parameter. -/
theorem gap_rpow_cut {w lambda : ℕ} {rate : ℝ} (hw : 32 ≤ w) (hlambda : lambda ≤ w)
    (hlarge : 8 ≤ rate * (w : ℝ) ^ (2 : ℕ)) :
    (2 : ℝ≥0) ^ (3 * (w : ℝ) ^ (2 : ℕ) - rate * (w : ℝ) ^ (4 : ℕ)) ≤
      (2 : ℝ≥0) ^ (-(lambda : ℝ)) := by
  have h1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have h2 : (lambda : ℝ) ≤ w := by exact_mod_cast hlambda
  have h := mul_le_mul_of_nonneg_right hlarge (sq_nonneg (w : ℝ))
  apply two_rpow_mono
  nlinarith only [h, h1, h2]

/-- The explicit width in the exponential-test corollary suffices for both advertised gaps. -/
theorem subexponential_gap_cut {w lambda : ℕ} (hw : 32 ≤ w) (hlambda : lambda ≤ w) :
    ((2 : ℝ≥0) ^ (3 * (w : ℝ) ^ (2 : ℕ) - (w : ℝ) ^ (4 : ℕ)) ≤
      (2 : ℝ≥0) ^ (-((w : ℝ) ^ (4 : ℕ) / 2))) ∧
    (2 : ℝ≥0) ^ (-((w : ℝ) ^ (4 : ℕ) / 2)) ≤ (2 : ℝ≥0) ^ (-(lambda : ℝ)) := by
  have h1 : (32 : ℝ) ≤ w := by exact_mod_cast hw
  have h2 : (lambda : ℝ) ≤ w := by exact_mod_cast hlambda
  have hs : (6 : ℝ) ≤ (w : ℝ) ^ (2 : ℕ) := by nlinarith only [h1]
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (w : ℝ))
  constructor
  · exact two_rpow_mono (by nlinarith only [ht])
  · exact two_rpow_mono (by nlinarith only [ht, hs, h1, h2])

end Obfuscation.Compiler
