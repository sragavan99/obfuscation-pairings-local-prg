module

public import Obfuscation.Lib.FE1.Dimensions
public import Obfuscation.Defs.FE1.Padded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
Checks an integer-root machine for the exact public budget widths.
Outside Lean: Mathlib's `Real.rpow_mul_natCast`, natural floor and
`Nat.nthRoot_eq_of_le_of_lt`; cslib-frontier's `unary_nthRoot'` and
fixed-degree unary arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Turing.MultiTapeTM ComputableInPolyTime

/-- The saving is the reciprocal of a fixed positive integer. -/
def paddedSavingDenominator (B : SPRG.Family) : ℕ :=
  4 * (stretchDenominator B + 1) * (Theorem.descentWeights (levelCount B) (levelCount B)).sum

theorem paddedSavingDenominator_pos (B : SPRG.Family) (hB : B.Valid) :
    0 < paddedSavingDenominator B := by
  have depthPos : 0 < levelCount B := Nat.mul_pos (by decide) hB.1
  unfold paddedSavingDenominator
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Bilinear.constructionWeightTotal_pos depthPos)

theorem saving_eq_inv_paddedSavingDenominator (B : SPRG.Family) (hB : B.Valid) :
    saving B = ((paddedSavingDenominator B : ℕ) : ℝ)⁻¹ := by
  have hd : (paddedSavingDenominator B : ℝ) ≠ 0 := by exact_mod_cast (paddedSavingDenominator_pos B hB).ne'
  unfold saving Theorem.succinctnessSaving Theorem.feGamma Theorem.feAlpha paddedSavingDenominator at *
  push_cast at *
  field_simp

/-- Compute the floor after multiplying the real budget by a public constant. -/
def paddedBudgetWidth (B : SPRG.Family) (A k : ℕ) (p : FEParameters) : ℕ :=
  let d := paddedSavingDenominator B
  Nat.nthRoot d ((k * (p.1 + p.2.1 + 2) ^ A) ^ d * p.2.2.1 ^ (d - 1))

theorem paddedBudgetWidth_eq (B : SPRG.Family) (valid : B.Valid) (A k : ℕ) (p : FEParameters) :
    paddedBudgetWidth B A k p = Nat.floor ((k : ℝ) * FEBudget p.1 p.2.1 p.2.2.1 A (saving B)) := by
  let d := paddedSavingDenominator B
  let budget := (k : ℝ) * FEBudget p.1 p.2.1 p.2.2.1 A (saving B)
  let radicand := (k * (p.1 + p.2.1 + 2) ^ A) ^ d * p.2.2.1 ^ (d - 1)
  have hd : 0 < d := paddedSavingDenominator_pos B valid
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hNonneg : 0 ≤ budget := by unfold budget FEBudget; positivity
  have hPower : budget ^ d = (radicand : ℝ) := by
    have exponent : (1 - (d : ℝ)⁻¹) * d = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]
      field_simp
    unfold budget radicand FEBudget
    rw [saving_eq_inv_paddedSavingDenominator B valid, ← mul_assoc, mul_pow, ← Real.rpow_mul_natCast (by positivity),
      exponent, Real.rpow_natCast]
    push_cast
    rfl
  have below := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.floor budget : ℝ)) (Nat.floor_le hNonneg) d
  have above := pow_lt_pow_left₀ (Nat.lt_floor_add_one budget) hNonneg hd.ne'
  rw [hPower] at below above
  change Nat.nthRoot d radicand = Nat.floor budget
  exact Nat.nthRoot_eq_of_le_of_lt (by exact_mod_cast below) (by exact_mod_cast above)

theorem paddedBudgetWidth_polyTime (B : SPRG.Family) (A k : ℕ) :
    ComputableInPolyTime (paddedBudgetWidth B A k) feParameterEncoding encUnary := by
  let p := id' (encIn := feParameterEncoding)
  let base := unary_add' (unary_add' p.fst' p.snd'.fst') (const 2)
  let d := paddedSavingDenominator B
  let left := (unary_pow d).comp (unary_mul' (const k) ((unary_pow A).comp base))
  let right := (unary_pow (d - 1)).comp p.snd'.snd'.fst'
  exact unary_nthRoot' (const d) (unary_mul' left right)

end Obfuscation.FE1

end
