module

public import Obfuscation.Defs.FE1.Parameters
import Obfuscation.Lib.CompilerProof.HardnessScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Outside Lean: Mathlib's ceiling, `Nat.clog`, `Nat.log2_two_pow`, and `Real.rpow` lemmas.

At the compiler tuple, both interfaces use the same ceiling root and power-of-two
ceiling. They share the count k = 6d.
The dimensions agree outright at every compiler tier.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem

theorem compiler_dimensions (main : MainConstruction) (shape : PublicShape)
    (i : ℕ) (B : SPRG.Family) (c : ℚ) {F : def_pairing} (P : PairingImplementation F) (jP : ℕ) :
    let I := Instance.ofCompiler (main.dimensions shape) i
    let C := Constants.ofMain main
    I.innerY B c C = main.innerY shape B c i ∧
    I.outputBase B c C = main.outputBase shape B c i ∧
    I.matrixWidth B c C = main.matrixWidth shape B c i ∧
    I.nativeLength B c C = main.outputNativeLength shape B c i ∧
    I.groupW B c C = main.groupW shape B c i ∧
    I.groupParameter B c C P jP = main.groupParameter shape P B c jP i :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Instance.log2_matrixWidth (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants) :
    Nat.log2 (I.matrixWidth B c C) = I.gridLog B c C := by
  rw [← I.routingWidth_eq B c C]
  exact Nat.log2_two_pow

theorem constructionSchedule_gamma (B : SPRG.Family)
    (hk : 0 < levelCount B) (hα : 0 < alpha B) :
    (Bilinear.constructionSchedule hk hα).gamma = gamma B := rfl

theorem feRootDegree_eq_ceil_saving (B : SPRG.Family) (c : ℚ) (E₁ : ℕ) :
    feRootDegree B c E₁ = max (minimumRootDegree B c)
      (Nat.ceil ((feWorkExponent B c E₁ : ℝ) / saving B)) := by
  have h : (feWorkExponent B c E₁ : ℝ) / saving B =
      4 * (feWorkExponent B c E₁ : ℝ) / gamma B := by
    change (feWorkExponent B c E₁ : ℝ) / (gamma B / 4) = _
    rw [div_div_eq_mul_div, mul_comm (feWorkExponent B c E₁ : ℝ) 4]
  rw [h]
  rfl

private theorem rpow_inv_le_nat_iff {x n degree : ℕ} (degreePos : 0 < degree) :
    (x : ℝ) ^ (1 / (degree : ℝ)) ≤ (n : ℝ) ↔ x ≤ n ^ degree := by
  have degreePosReal : (0 : ℝ) < degree := Nat.cast_pos.mpr degreePos
  have expEq : 1 / (degree : ℝ) * degree = 1 := by field_simp
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg x) _) (Nat.cast_nonneg n)
    degreePosReal, ← Real.rpow_mul (Nat.cast_nonneg x), expEq, Real.rpow_one, Real.rpow_natCast]
  norm_cast

theorem compilerRootCeil_eq_natCeil (x degree : ℕ) (degreePos : 0 < degree) :
    compilerRootCeil degree x = Nat.ceil ((x : ℝ) ^ (1 / (degree : ℝ))) := by
  have rootIff (w : ℕ) := Compiler.rootCeil_le_iff (onset := x) (w := w) (Nat.ne_of_gt degreePos)
  apply le_antisymm
  · apply (rootIff _).mpr
    exact (rpow_inv_le_nat_iff degreePos).mp (Nat.le_ceil _)
  · apply Nat.ceil_le.mpr
    exact (rpow_inv_le_nat_iff degreePos).mpr ((rootIff _).mp le_rfl)

theorem nextPowerOfTwo_natCeil_lt {x : ℝ} (oneLt : 1 < x) :
    (nextPowerOfTwo (Nat.ceil x) : ℝ) < 2 * x := by
  have ceilGt : 1 < Nat.ceil x := Nat.lt_ceil.mpr (by simpa using oneLt)
  let k := Nat.clog 2 (Nat.ceil x)
  have kPos : 0 < k := by
    have h : Nat.ceil x ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
    by_contra! hk
    rw [Nat.eq_zero_of_le_zero hk, pow_zero] at h
    omega
  have prevLt : (2 : ℕ) ^ (k - 1) < Nat.ceil x := Nat.pow_pred_clog_lt_self 2 ceilGt
  have prevCastLt : ((2 : ℝ) ^ (k - 1)) < x := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Nat.lt_ceil.mp prevLt
  change ((2 ^ k : ℕ) : ℝ) < 2 * x
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_add_cancel kPos, pow_succ]
  nlinarith only [prevCastLt]

theorem gamma_bounds (B : SPRG.Family) (arityPos : 0 < B.arity) :
    0 < gamma B ∧ gamma B ≤ alpha B ∧ alpha B < 1 := by
  have depthPos : 0 < levelCount B := Nat.mul_pos (by decide) arityPos
  have totalGeOne : (1 : ℝ) ≤ (descentWeights (levelCount B) (levelCount B)).sum := by
    exact_mod_cast Bilinear.constructionWeightTotal_pos depthPos
  have alphaPos : 0 < alpha B := by
    change 0 < (1 : ℝ) / ((stretchDenominator B : ℝ) + 1)
    positivity
  have stretchGeTwo : (2 : ℝ) ≤ stretchDenominator B := by
    exact_mod_cast (show 2 ≤ stretchDenominator B by
      unfold FE1.stretchDenominator Theorem.stretchDenominator
      omega)
  refine ⟨div_pos alphaPos (by linarith), div_le_self alphaPos.le totalGeOne, ?_⟩
  change (1 : ℝ) / ((stretchDenominator B : ℝ) + 1) < 1
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

end Obfuscation.FE1

end
