module

public import Obfuscation.Defs.Bilinear.Schedule
public import Obfuscation.Defs.Theorem.MainConstruction
public import Mathlib.Algebra.Order.Floor.Div

/-!
Provenance: new-here — `def:schedule` and the digit parameters of `sec:bd-descents`.

The weights come from `Obfuscation.Theorem.descentWeights`, which uses the
paper's recurrence. At the construction's α and k, γ is four times the
succinctness saving. The schedule inequalities are in `lem:schedule`.
The digit exponent uses the library's least natural exponent `Nat.clog`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- The weight (u_ν) is read from the list in round order. -/
def constructionWeight {k : ℕ} (ν : Fin k) : ℕ :=
  ((Theorem.descentWeights k k)[ν.val]?).getD 0

def constructionWeightTotal (k : ℕ) : ℕ :=
  (Theorem.descentWeights k k).sum

theorem constructionWeightTotal_pos {k : ℕ} (hk : 0 < k) :
    0 < constructionWeightTotal k := by
  unfold constructionWeightTotal
  match k with
  | 0 => omega
  | 1 => simp [Theorem.descentWeights]
  | k + 2 =>
    rw [Theorem.descentWeights, List.sum_cons]
    exact Nat.add_pos_left
      ((Nat.mul_pos (by decide) (pow_pos (by decide) _)).trans_le (le_max_left _ _)) _

def constructionSchedule {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) : Schedule k :=
  let γ := α / constructionWeightTotal k
  have hγ : 0 < γ := div_pos hα (by exact_mod_cast constructionWeightTotal_pos hk)
  { beta := fun ν => γ * constructionWeight ν
    rho := fun ν => 2 * γ * (3 : ℝ) ^ ν.val
    gamma := γ
    beta_nonneg := fun _ => mul_nonneg hγ.le (Nat.cast_nonneg _)
    rho_nonneg := fun _ => mul_nonneg (mul_nonneg (by norm_num) hγ.le) (by positivity)
    gamma_pos := hγ }

/-- The public branch test uses the unfloored sum of the grid exponents. -/
def Direct (M : ℕ) {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) : Prop :=
  (1 : ℝ) / 2 <
    k * (M : ℝ) ^ (-(α - (constructionSchedule hk hα).betaBefore (lastRound hk)))

def directThresholdScale (k : ℕ) (α : ℝ) : ℝ :=
  constructionWeightTotal k / (α * (3 : ℝ) ^ (k - 1))

def directThreshold (k : ℕ) (α : ℝ) : ℤ :=
  ⌈directThresholdScale k α * Real.logb 2 (2 * k)⌉ - 1

/-- Integer evaluation of the threshold when `2 * k = 2 ^ e` and `1 / α = a`. -/
def directThresholdPowerOfTwo (k a e : ℕ) : ℤ :=
  (((constructionWeightTotal k * a * e) ⌈/⌉ (3 ^ (k - 1)) : ℕ) : ℤ) - 1

end Obfuscation.Bilinear

end
