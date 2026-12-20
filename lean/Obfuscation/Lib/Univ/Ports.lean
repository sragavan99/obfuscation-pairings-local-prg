module

public import Obfuscation.Defs.UnivBenes
import Mathlib.Tactic.Ring

@[expose] public section

namespace Obfuscation.Universal

private theorem foldl_binary_prefix {α : Type} (f : α → ℕ) (xs : List α) (start offset : ℕ) :
    xs.foldl (fun n i => 2 * n + f i) (start + offset) =
      xs.foldl (fun n i => 2 * n + f i) start + offset * 2 ^ xs.length := by
  induction xs generalizing start offset with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    rw [show 2 * (start + offset) + f v = (2 * start + f v) + 2 * offset by ring, ih]
    ring

/-- Reversal exchanges the lowest port bit and the highest library switch-layer bit. -/
theorem reversePort_succ (k port : ℕ) :
    reversePort (k + 1) port = reversePort k (port / 2) + (port % 2) * 2 ^ k := by
  unfold reversePort
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add, Nat.shiftRight_zero, List.foldl_map]
  have hShift (i : ℕ) : port >>> (i + 1) = (port / 2) >>> i := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]
    congr 1
    exact Nat.mul_comm _ _
  simp only [Nat.succ_eq_add_one, hShift]
  have hPrefix := foldl_binary_prefix (fun i => ((port / 2) >>> i) % 2) (List.range k) 0 (port % 2)
  simpa only [Nat.zero_add, List.length_range] using hPrefix

/-- Every reversed port number fits in the requested number of bits. -/
theorem reversePort_lt (k port : ℕ) : reversePort k port < 2 ^ k := by
  induction k generalizing port with
  | zero => simp [reversePort]
  | succ k ih =>
    rw [reversePort_succ, pow_succ]
    have h := ih (port / 2)
    have hp := Nat.mod_lt port (by decide : 0 < 2)
    have hp' : port % 2 = 0 ∨ port % 2 = 1 := by omega
    rcases hp' with hp' | hp' <;> simp [hp'] <;> omega

/-- Reversal is injective on the logical port interval. -/
theorem reversePort_inj {k i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k)
    (h : reversePort k i = reversePort k j) : i = j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ k ih =>
    rw [reversePort_succ, reversePort_succ] at h
    rw [pow_succ] at hi hj
    have hleft := reversePort_lt k (i / 2)
    have hright := reversePort_lt k (j / 2)
    have hPow := Nat.two_pow_pos k
    have hEq : reversePort k (i / 2) = reversePort k (j / 2) := by
      have hm := congrArg (· % (2 ^ k)) h
      change (reversePort k (i / 2) + i % 2 * 2 ^ k) % 2 ^ k =
        (reversePort k (j / 2) + j % 2 * 2 ^ k) % 2 ^ k at hm
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright] at hm
    have hDiv : i / 2 = j / 2 := ih (by omega) (by omega) hEq
    have hMod : i % 2 = j % 2 := by
      rw [hEq, Nat.add_left_cancel_iff, Nat.mul_left_inj (by omega : 2 ^ k ≠ 0)] at h
      exact h
    omega

theorem reversePort_even (k i : ℕ) : reversePort (k + 1) (2 * i) = reversePort k i := by
  rw [reversePort_succ, show 2 * i / 2 = i by omega, show (2 * i) % 2 = 0 by omega]
  simp

theorem reversePort_odd (k i : ℕ) :
    reversePort (k + 1) (2 * i + 1) = reversePort k i + 2 ^ k := by
  rw [reversePort_succ, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
  simp

/-- Number the logical ports using the library's half-to-half indexing. -/
noncomputable def reversePortEquiv (k : ℕ) : Equiv.Perm (Fin (2 ^ k)) :=
  Equiv.ofBijective (fun port => ⟨reversePort k port.val, reversePort_lt k port.val⟩)
    ((Finite.injective_iff_bijective).mp fun i j h =>
      Fin.ext (reversePort_inj i.isLt j.isLt (congrArg Fin.val h)))

@[simp] theorem reversePortEquiv_apply (k : ℕ) (port : Fin (2 ^ k)) :
    (reversePortEquiv k port).val = reversePort k port.val := rfl

theorem reversePort_unreverse (k port : ℕ) (hPort : port < 2 ^ k) :
    reversePort k ((reversePortEquiv k).symm ⟨port, hPort⟩).val = port :=
  congrArg Fin.val ((reversePortEquiv k).apply_symm_apply ⟨port, hPort⟩)

end Obfuscation.Universal

end
