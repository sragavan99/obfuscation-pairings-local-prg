module

public import Obfuscation.Statements.thm_compiler

@[expose] public section

namespace Obfuscation

open scoped NNReal

private theorem compiler_count_step (i : ℕ) :
    compilerFECount (i + 2) + compilerTreeCount (i + 2) ≤
      2 ^ (i + 3) * (compilerFECount (i + 1) + compilerTreeCount (i + 1) + (i + 2) + 2) := by
  rw [compilerFECount, compilerTreeCount, show i + 3 = (i + 2) + 1 by omega, pow_succ]
  have h : (2 : ℕ) ^ 2 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at h
  generalize (2 : ℕ) ^ (i + 2) = p at *
  nlinarith

theorem compiler_count_le_loss (n : ℕ) :
    compilerFECount n + compilerTreeCount n ≤ compilerHybridLoss n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | i + 3 =>
      have prev := ih (i + 2) (by omega)
      rw [compilerHybridLoss] at prev ⊢
      have he : (i + 4) + (i + 2) ^ 2 ≤ (i + 3) ^ 2 := by nlinarith
      have hp : (2 : ℕ) ^ ((i + 4) + (i + 2) ^ 2) ≤ 2 ^ ((i + 3) ^ 2) :=
        Nat.pow_le_pow_right (by decide) he
      have hbase : 1 ≤ (2 : ℕ) ^ ((i + 2) ^ 2) := Nat.one_le_two_pow
      have hquad : (i + 2 + 2) ^ 2 + (i + 1 + 2) + 2 ≤ (i + 3 + 2) ^ 2 := by
        nlinarith
      calc
        _ ≤ 2 ^ (i + 4) *
            (compilerFECount (i + 2) + compilerTreeCount (i + 2) + (i + 1 + 2) + 2) :=
          compiler_count_step (i + 1)
        _ ≤ 2 ^ (i + 4) * ((i + 2 + 2) ^ 2 * 2 ^ ((i + 2) ^ 2) + (i + 1 + 2) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ (i + 4) * (((i + 2 + 2) ^ 2 + (i + 1 + 2) + 2) * 2 ^ ((i + 2) ^ 2)) := by
          apply Nat.mul_le_mul_left
          rw [Nat.add_mul, Nat.add_mul]
          have h₁ := Nat.mul_le_mul_left (i + 1 + 2) hbase
          have h₂ := Nat.mul_le_mul_left 2 hbase
          omega
        _ = ((i + 2 + 2) ^ 2 + (i + 1 + 2) + 2) * 2 ^ ((i + 4) + (i + 2) ^ 2) := by
          rw [pow_add (2 : ℕ) (i + 4) ((i + 2) ^ 2)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul hquad hp

/-- The exact FE and generator counts imply the common hybrid loss envelope. -/
theorem compiler_gap_le_loss (d : CompilerDimensions) (n : ℕ) (epsF epsG : ℝ≥0) :
    Statements.compilerGap d n epsF epsG ≤
      (compilerHybridLoss n : ℝ≥0) * (epsF + (d.stepLoss : ℝ≥0) * epsG) := by
  have h := compiler_count_le_loss n
  have hf : (compilerFECount n : ℝ≥0) ≤ (compilerHybridLoss n : ℝ≥0) := by
    exact_mod_cast (show compilerFECount n ≤ compilerHybridLoss n by omega)
  have hg : (compilerTreeCount n : ℝ≥0) ≤ (compilerHybridLoss n : ℝ≥0) := by
    exact_mod_cast (show compilerTreeCount n ≤ compilerHybridLoss n by omega)
  unfold Statements.compilerGap
  rw [mul_add, ← mul_assoc, mul_comm (compilerHybridLoss n : ℝ≥0) (d.stepLoss : ℝ≥0)]
  gcongr

/-- The gap recurrence pays two recursive comparisons, two tape comparisons and one FE
comparison per cut, and two pad comparisons at each endpoint. -/
theorem compiler_gap_succ (d : CompilerDimensions) (i : ℕ) (epsF epsG : ℝ≥0) :
    Statements.compilerGap d (i + 2) epsF epsG =
      4 * ((d.stepLoss : ℝ≥0) * epsG) + (2 : ℝ≥0) ^ (i + 2) *
        (2 * Statements.compilerGap d (i + 1) epsF epsG +
          (2 * ((i : ℝ≥0) + 2) + 2) * ((d.stepLoss : ℝ≥0) * epsG) + epsF) := by
  unfold Statements.compilerGap
  rw [compilerFECount, compilerTreeCount]
  push_cast
  rw [show i + 3 = (i + 2) + 1 by omega, pow_succ (2 : ℝ≥0) (i + 2)]
  ring

end Obfuscation

end
