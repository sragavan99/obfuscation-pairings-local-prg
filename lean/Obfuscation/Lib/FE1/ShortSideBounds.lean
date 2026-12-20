module

public import Obfuscation.Defs.FE1.SharingParameters
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
Checks the scaling rules for the short-side arithmetic and the formula graph order in `lem:short-side`.
Outside Lean: `Mathlib.Data.Nat.Log` (`Nat.clog_pos`, `Nat.pow_pred_clog_lt_self`)
with elementary natural-number arithmetic from Lean and Mathlib.
-/

@[expose] public section

namespace Obfuscation.FE1

/-- A fixed coefficient bounds the function by a power of the supplied scale. -/
def ShortSideBound {Shape : Type} (scale : Shape → ℕ) (degree : ℕ) (value : Shape → ℕ) : Prop :=
  ∃ coefficient : ℕ, ∀ s, value s ≤ coefficient * (scale s) ^ degree

namespace ShortSideBound

variable {Shape : Type} {scale f g : Shape → ℕ} {d e : ℕ}

theorem constant (n : ℕ) : ShortSideBound scale 0 (fun _ => n) :=
  ⟨n, fun _ => by simp⟩

theorem degree_mono (h : ShortSideBound scale d f) (scale_pos : ∀ s, 0 < scale s) (hde : d ≤ e) :
    ShortSideBound scale e f := by
  obtain ⟨coefficient, h⟩ := h
  exact ⟨coefficient, fun s => (h s).trans
    (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right (scale_pos s) hde))⟩

theorem value_mono (h : ShortSideBound scale d g) (hfg : ∀ s, f s ≤ g s) :
    ShortSideBound scale d f := by
  obtain ⟨coefficient, h⟩ := h
  exact ⟨coefficient, fun s => (hfg s).trans (h s)⟩

theorem add (hf : ShortSideBound scale d f) (hg : ShortSideBound scale d g) :
    ShortSideBound scale d (fun s => f s + g s) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun s => by rw [Nat.add_mul]; exact Nat.add_le_add (ha s) (hb s)⟩

theorem mul (hf : ShortSideBound scale d f) (hg : ShortSideBound scale e g) :
    ShortSideBound scale (d + e) (fun s => f s * g s) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b, fun s => (Nat.mul_le_mul (ha s) (hb s)).trans_eq ?_⟩
  rw [pow_add]
  ac_rfl

theorem pow (hf : ShortSideBound scale d f) (n : ℕ) :
    ShortSideBound scale (d * n) (fun s => f s ^ n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a ^ n, fun s => (Nat.pow_le_pow_left (ha s) n).trans_eq (by rw [mul_pow, pow_mul])⟩

theorem scale_mul (hf : ShortSideBound scale d f) (n : ℕ) :
    ShortSideBound scale d (fun s => n * f s) := by
  simpa only [Nat.zero_add] using (constant (scale := scale) n).mul hf

theorem add_const (hf : ShortSideBound scale d f) (scale_pos : ∀ s, 0 < scale s) (n : ℕ) :
    ShortSideBound scale d (fun s => f s + n) :=
  hf.add ((constant n).degree_mono scale_pos (Nat.zero_le _))

/-- A finite collection of bounds can use one common positive coefficient. -/
theorem commonCoefficient (rows : List (ℕ × (Shape → ℕ)))
    (h : ∀ row ∈ rows, ShortSideBound scale row.1 row.2) :
    ∃ coefficient : ℕ, 0 < coefficient ∧
      ∀ row ∈ rows, ∀ s, row.2 s ≤ coefficient * (scale s) ^ row.1 := by
  induction rows with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons row rows ih =>
    obtain ⟨head, hHead⟩ := h row (by simp)
    obtain ⟨tail, tailPos, hTail⟩ := ih (fun next hn => h next (List.mem_cons_of_mem _ hn))
    refine ⟨head + tail, by omega, fun next hn s => ?_⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (hHead s).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · exact (hTail next hn s).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end ShortSideBound

open OpenPower

theorem formulaGraphOrder_le (ellP W hS : ℕ) :
    2 * formulaCap ellP W hS ≤ 2 ^ 514 * (formulaAuxLength ellP W hS) ^ 128 := by
  let aux := formulaAuxLength ellP W hS
  have auxGt : 1 < aux := by dsimp [aux, formulaAuxLength]; omega
  have logPos : 0 < Nat.clog 2 aux := Nat.clog_pos (by decide) auxGt
  have logBound : 2 ^ Nat.clog 2 aux ≤ 2 * aux := by
    have h := Nat.pow_pred_clog_lt_self 2 auxGt
    rw [← Nat.succ_pred_eq_of_pos logPos, pow_succ]
    omega
  change 2 * (2 : ℕ) ^ (384 + 128 * Nat.clog 2 aux + 1) ≤ 2 ^ 514 * aux ^ 128
  calc
    _ = 2 ^ 386 * (2 ^ Nat.clog 2 aux) ^ 128 := by
      rw [← pow_mul, ← pow_add, ← pow_succ', mul_comm 128, Nat.add_comm 386]
      congr 1
      omega
    _ ≤ 2 ^ 386 * (2 * aux) ^ 128 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logBound _)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_add]

end Obfuscation.FE1

end
