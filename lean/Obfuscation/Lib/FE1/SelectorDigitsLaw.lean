module

public import Obfuscation.Defs.FE1.Digits

/-!
Outside Lean: Mathlib.Data.Nat.Log (Nat.le_pow_clog, Nat.clog_le_of_le_pow, Nat.clog_pos,
Nat.pow_pred_clog_lt_self) and Lean's natural division and remainder lemmas.

Checks the selector radix bounds and the unique two-digit representation of a private sum.
-/

@[expose] public section

namespace Obfuscation.FE1

open Bilinear

theorem digitExponent_spec (r : ℕ) :
    r + 1 ≤ 4 ^ digitExponent r ∧ ∀ e, r + 1 ≤ 4 ^ e → digitExponent r ≤ e :=
  ⟨Nat.le_pow_clog (by decide) _, fun _ h => Nat.clog_le_of_le_pow h⟩

theorem digitBase_bounds {r : ℕ} (hr : 0 < r) :
    2 ≤ digitBase r ∧ r < digitBase r ^ 2 ∧ digitBase r ^ 2 ≤ 4 * r := by
  let e := digitExponent r
  have he : 0 < e := Nat.clog_pos (by decide) (by omega)
  have hePow : 4 ^ (e - 1) ≤ r :=
    Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self 4 (by omega))
  have hsq : digitBase r ^ 2 = 4 ^ e := by
    change (2 ^ e) ^ 2 = 4 ^ e
    rw [← pow_mul, mul_comm e 2, pow_mul]
    rfl
  refine ⟨Nat.pow_le_pow_right (n := 2) (by decide) he, ?_, ?_⟩
  · rw [hsq]
    exact (digitExponent_spec r).1
  · rw [hsq, show 4 ^ e = 4 * 4 ^ (e - 1) by
      rw [← pow_succ', Nat.sub_add_cancel he]]
    exact Nat.mul_le_mul_left _ hePow

theorem privateSumDigits_spec {r : ℕ} (sum : Fin (digitBase r ^ 2)) :
    sum.val = digitBase r * (privateSumDigits r sum).1.val + (privateSumDigits r sum).2.val :=
  (Nat.div_add_mod _ _).symm

theorem privateSumDigits_unique {r : ℕ} (sum : Fin (digitBase r ^ 2))
    (digits : SelectorGuess r) (h : sum.val = digitBase r * digits.1.val + digits.2.val) :
    digits = privateSumDigits r sum := by
  have hD : 0 < digitBase r := pow_pos (by decide) _
  apply Prod.ext <;> apply Fin.ext
  · change digits.1.val = sum.val / digitBase r
    rw [h, Nat.mul_add_div hD, Nat.div_eq_of_lt digits.2.isLt, Nat.add_zero]
  · change digits.2.val = sum.val % digitBase r
    rw [h, Nat.mul_comm, Nat.mul_add_mod_of_lt digits.2.isLt]

end Obfuscation.FE1

end
