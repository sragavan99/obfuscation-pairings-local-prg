module

public import Obfuscation.Lib.FE1.PublicWorkMachine
public import Obfuscation.Lib.Bilinear.ConstructionWeights
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Algebra.Order.Floor.Semifield

/-!
Checks exact polynomial-time evaluation of the schedule widths and direct
branch test on the power-of-two grid used by setup.
Outside Lean: Mathlib's `Nat.floor_div_natCast`, `Real.logb_pow`, `Real.rpow_mul`,
and `Real.rpow_lt_rpow_iff`, and cslib-frontier's unary arithmetic,
`binary_two_pow`, `binary_to_unary_bounded`, and `binary_lt'`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Bilinear Turing.MultiTapeTM ComputableInPolyTime

private def jointScheduleDenominator (C : Configuration) : ℕ :=
  (stretchDenominator C.generator + 1) * constructionWeightTotal C.levels

private theorem jointScheduleDenominator_pos (C : Configuration) (hk : 0 < C.levels) :
    0 < jointScheduleDenominator C :=
  Nat.mul_pos (Nat.succ_pos _) (constructionWeightTotal_pos hk)

private theorem jointScheduleGamma_eq (C : Configuration) (hk : 0 < C.levels) :
    (constructionSchedule hk C.alpha_pos).gamma = (1 : ℝ) / jointScheduleDenominator C := by
  unfold constructionSchedule alpha Theorem.feAlpha jointScheduleDenominator
  push_cast
  rw [div_div]

private def jointScheduleWidth (C : Configuration) (numerator : ℕ) (p : Shape) : ℕ :=
  2 ^ ((numerator * C.gridLog (instanceOfShape p)) / jointScheduleDenominator C)

private theorem jointScheduleWidth_polyTime (C : Configuration) (numerator : ℕ) :
    ComputableInPolyTime (jointScheduleWidth C numerator) shapeEncoding encUnary := by
  have exponent := unary_div' (unary_mul' (const numerator) (computable_gridLog C))
    (const (jointScheduleDenominator C))
  apply binary_to_unary_bounded (binary_two_pow.comp exponent)
    ((unary_pow numerator).comp (computable_matrixSide C))
  intro p
  change (2 : ℕ) ^ (numerator * C.gridLog (instanceOfShape p) / jointScheduleDenominator C) ≤
    (2 ^ C.gridLog (instanceOfShape p)) ^ numerator
  rw [← pow_mul, Nat.mul_comm (C.gridLog (instanceOfShape p))]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)

private theorem jointGridLog_eq (C : Configuration) (I : Instance) :
    Real.logb 2 (C.matrixSide I) = (C.gridLog I : ℝ) := by
  change Real.logb 2 ((2 ^ C.gridLog I : ℕ) : ℝ) = _
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem jointScheduleWidth_eq (C : Configuration) (numerator : ℕ) (I : Instance) (x : ℝ)
    (hx : x = (numerator : ℝ) / jointScheduleDenominator C) :
    2 ^ ⌊x * Real.logb 2 (C.matrixSide I)⌋₊ =
      jointScheduleWidth C numerator (I.security, I.messageWidth, I.functionCap) := by
  rw [hx, jointGridLog_eq, div_mul_eq_mul_div, Nat.floor_div_natCast, ← Nat.cast_mul, Nat.floor_natCast]
  cases I
  rfl

theorem jointBucketWidth_polyTime (C : Configuration) (hk : 0 < C.levels) (round : Fin C.levels) :
    ComputableInPolyTime
      (fun p => (constructionSchedule hk C.alpha_pos).B (C.matrixSide (instanceOfShape p)) round)
      shapeEncoding encUnary := by
  apply (jointScheduleWidth_polyTime C (constructionWeight round)).of_enc_eq
  intro p
  congr 1
  change 2 ^ ⌊(constructionSchedule hk C.alpha_pos).gamma * (constructionWeight round : ℝ) *
      Real.logb 2 (C.matrixSide (instanceOfShape p))⌋₊ = _
  apply jointScheduleWidth_eq
  rw [jointScheduleGamma_eq, div_mul_eq_mul_div, one_mul]

theorem jointMatchingWidth_polyTime (C : Configuration) (hk : 0 < C.levels) (round : Step C.levels) :
    ComputableInPolyTime
      (fun p => (constructionSchedule hk C.alpha_pos).r (C.matrixSide (instanceOfShape p)) round)
      shapeEncoding encUnary := by
  apply (jointScheduleWidth_polyTime C (2 * 3 ^ round.val)).of_enc_eq
  intro p
  congr 1
  change 2 ^ ⌊(2 * (constructionSchedule hk C.alpha_pos).gamma * (3 : ℝ) ^ round.val) *
      Real.logb 2 (C.matrixSide (instanceOfShape p))⌋₊ = _
  apply jointScheduleWidth_eq
  rw [jointScheduleGamma_eq]
  push_cast
  ring

private theorem jointDirect_iff (C : Configuration) (hk : 0 < C.levels) (I : Instance) :
    Direct (C.matrixSide I) hk C.alpha_pos ↔
      2 ^ (3 ^ (C.levels - 1) * C.gridLog I) < (2 * C.levels) ^ jointScheduleDenominator C := by
  have sidePos : 0 < C.matrixSide I := Nat.pow_pos (by decide)
  have hneg := construction_notDirect_iff hk C.alpha_pos sidePos
  let d := jointScheduleDenominator C
  let z := (3 : ℝ) ^ (C.levels - 1) * (constructionSchedule hk C.alpha_pos).gamma
  change ¬ Direct (C.matrixSide I) hk C.alpha_pos ↔
    (2 : ℝ) * C.levels ≤ (C.matrixSide I : ℝ) ^ z at hneg
  classical
  rw [← not_iff_not, hneg, not_lt]
  have nonneg : 0 ≤ (2 : ℝ) * C.levels := by positivity
  have pos : 0 < ((d : ℕ) : ℝ) := by exact_mod_cast jointScheduleDenominator_pos C hk
  have zMul : z * (d : ℝ) = (3 : ℝ) ^ (C.levels - 1) := by
    rw [show z = (3 : ℝ) ^ (C.levels - 1) * (constructionSchedule hk C.alpha_pos).gamma from rfl,
      jointScheduleGamma_eq, mul_assoc, div_mul_cancel₀ _ pos.ne', mul_one]
  rw [← Real.rpow_le_rpow_iff nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) pos,
    ← Real.rpow_mul (Nat.cast_nonneg _), zMul]
  have exponentCast : (3 : ℝ) ^ (C.levels - 1) = ((3 ^ (C.levels - 1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [exponentCast, Real.rpow_natCast, Real.rpow_natCast]
  change (2 * (C.levels : ℝ)) ^ d ≤ ((2 ^ C.gridLog I : ℕ) : ℝ) ^ (3 ^ (C.levels - 1)) ↔ _
  norm_cast
  rw [← pow_mul, Nat.mul_comm (C.gridLog I)]

theorem jointDirect_polyTime (C : Configuration) (hk : 0 < C.levels) :
    letI := Classical.propDecidable
    ComputableInPolyTime
      (fun p => decide (Direct (C.matrixSide (instanceOfShape p)) hk C.alpha_pos))
      shapeEncoding encBool := by
  classical
  have lhs := binary_two_pow.comp (unary_mul' (const (3 ^ (C.levels - 1))) (computable_gridLog C))
  apply (binary_lt' lhs (const ((2 * C.levels) ^ jointScheduleDenominator C))).of_enc_eq
  intro p
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, jointDirect_iff]
  rfl

end Obfuscation.FE1

end
