module

public import Obfuscation.Statements.lem_capacity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith

/-!
Outside Lean: `Mathlib.Analysis.SpecificLimits.Normed`
(`tendsto_pow_const_div_const_pow_of_one_lt`), `Mathlib.Algebra.Order.Ring.Pow`
(`one_add_mul_sub_le_pow`), `Mathlib.Data.Nat.Log` (`Nat.clog_le_of_le_pow`,
`Nat.lt_pow_succ_log_self`), and `Mathlib.Analysis.SpecialFunctions.Pow.Real`
(`Real.rpow_natCast`, `Real.rpow_mul`, `Real.rpow_le_rpow_of_exponent_le`).

Exponential growth gives an initial threshold. Bernoulli's inequality shows
that the polynomial envelope rises by at most a factor two at each logarithmic
step above it. The exact floor is taken after bounding the integer tape count.
-/

@[expose] public section

namespace Obfuscation

open Filter
open scoped Topology

namespace SPRG

private theorem capacityThreshold (A e : ℕ) :
    ∃ b : ℕ, 5 ≤ b ∧ 2 + 2 * e ≤ b ∧ (A + 3)^e * (1 + b)^e ≤ 2^b := by
  have hlimit : Tendsto (fun n : ℕ =>
      (2 * ((A : ℝ) + 3)^e) * (((n + 1 : ℕ) : ℝ)^e / (2 : ℝ)^(n + 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_pow_const_div_const_pow_of_one_lt e (r := 2) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 * ((A : ℝ) + 3)^e)
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp ((tendsto_order.mp hlimit).2 1 zero_lt_one)
  let b := max cutoff (max 5 (2 + 2 * e))
  refine ⟨b, by dsimp [b]; omega, by dsimp [b]; omega, ?_⟩
  have hb := hcutoff b (le_max_left _ _)
  change (2 * ((A : ℝ) + 3)^e) * (((b + 1 : ℕ) : ℝ)^e / (2 : ℝ)^(b + 1)) < 1 at hb
  rw [← mul_div_assoc, pow_succ, Nat.cast_add, Nat.cast_one] at hb
  have hreal := (div_lt_iff₀ (show (0 : ℝ) < 2^b * 2 by positivity)).mp hb
  have h : ((A : ℝ) + 3)^e * (1 + (b : ℝ))^e ≤ (2 : ℝ)^b := by
    rw [add_comm 1]
    linarith
  exact_mod_cast h

private theorem capacityStep {b e : ℕ} (hb : 2 + 2 * e ≤ b) :
    (1 + (b + 1))^e ≤ 2 * (1 + b)^e := by
  let x := ((b : ℝ) + 1) / ((b : ℝ) + 2)
  have hden : 0 < (b : ℝ) + 2 := by positivity
  have hx : 0 ≤ x := div_nonneg (by positivity) hden.le
  have he : (2 : ℝ) * e ≤ (b : ℝ) + 2 := by
    exact_mod_cast (show 2 * e ≤ b + 2 by omega)
  have hratio : (e : ℝ) / ((b : ℝ) + 2) ≤ 1 / 2 :=
    (div_le_iff₀ hden).2 (by linarith)
  have hsub : x - 1 = -(1 / ((b : ℝ) + 2)) := by
    dsimp [x]
    field_simp
    ring
  have hhalf : (1 : ℝ) / 2 ≤ x^e := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith : -1 ≤ x) e)
    rw [hsub, mul_neg, mul_one_div]
    linarith
  dsimp [x] at hhalf
  rw [div_pow] at hhalf
  have h := (le_div_iff₀ (pow_pos hden e)).mp hhalf
  have hreal : (1 + ((b : ℝ) + 1))^e ≤ 2 * (1 + (b : ℝ))^e := by
    rw [show 1 + ((b : ℝ) + 1) = (b : ℝ) + 2 by ring, add_comm 1]
    linarith
  exact_mod_cast hreal

private theorem advanceCapacity {A e b l : ℕ} (hb : 2 + 2 * e ≤ b)
    (hbudget : (A + 3)^e * (1 + b)^e ≤ 2^b) (hl : b ≤ l) :
    (A + 3)^e * (1 + l)^e ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => exact hbudget
  | succ l hbl ih =>
    calc
      _ ≤ (A + 3)^e * (2 * (1 + l)^e) :=
        Nat.mul_le_mul_left _ (capacityStep (hb.trans hbl))
      _ = 2 * ((A + 3)^e * (1 + l)^e) := by ring
      _ ≤ 2 * 2^l := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ']

private theorem logLength_pow_le (v A : ℕ) :
    logLength (v^A) ≤ (A + 3) * (1 + v.log2) := by
  let L := v.log2 + 1
  have hv : v ≤ 2^L := by
    simpa only [L, Nat.log2_eq_log_two, Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v).le
  have hvA : v^A ≤ 2^(L * A) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hv A
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hexp : L * A + 2 ≤ (A + 3) * (1 + v.log2) := by
    rw [show 1 + v.log2 = L by dsimp [L]; omega, Nat.add_mul A 3 L, Nat.mul_comm A L]
    have h := Nat.mul_le_mul_left 3 hL
    omega
  apply Nat.clog_le_of_le_pow
  calc
    v^A + 2 ≤ 2^(L * A) + 2 := Nat.add_le_add_right hvA _
    _ ≤ 2^(L * A + 2) := by
      rw [pow_add, show (2 : ℕ)^2 = 4 by decide]
      have h : 1 ≤ (2 : ℕ)^(L * A) := Nat.pow_pos (by decide)
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

end SPRG

theorem lem_capacity : Statements.lem_capacity := by
  intro A e tau htau
  refine ⟨SPRG.capacityThreshold A e, ?_⟩
  intro b _ hb hbudget v hv
  have hvpos : 0 < v := (Nat.pow_pos (by decide)).trans_le hv
  have hblog := (Nat.le_log2 hvpos.ne').2 hv
  have henv : SPRG.logLength (v^A)^e ≤ v := calc
    _ ≤ ((A + 3) * (1 + v.log2))^e := Nat.pow_le_pow_left (SPRG.logLength_pow_le v A) _
    _ = (A + 3)^e * (1 + v.log2)^e := mul_pow _ _ _
    _ ≤ 2^v.log2 := SPRG.advanceCapacity hb hbudget hblog
    _ ≤ v := Nat.log2_self_le hvpos.ne'
  refine ⟨henv, ?_⟩
  have hvOne : (1 : ℝ) ≤ v := by exact_mod_cast hvpos
  have hexp : ((A + 2 : ℕ) : ℝ) ≤ (A : ℝ) * (1 + tau) := by
    push_cast
    rw [mul_add, mul_one]
    linarith
  calc
    v * SPRG.tapeLength (v^A) e ≤ v * (v^A * v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ henv)
    _ = v^(A + 2) := by rw [pow_add, pow_two]; ring
    _ ≤ SPRG.outputLength (v^A) tau := by
      apply Nat.le_floor
      rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast _ (A + 2),
        ← Real.rpow_natCast _ A, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hvOne hexp

end Obfuscation

end
