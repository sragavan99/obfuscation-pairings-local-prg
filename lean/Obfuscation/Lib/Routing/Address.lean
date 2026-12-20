module

public import Obfuscation.Statements.lem_routing
public import Mathlib.Data.Nat.Bitwise

/-!
Outside Lean: Lean's `Nat.testBit_xor`, `Nat.xor_div_two_pow`,
`Nat.xor_mod_two_pow` and `Nat.pow_right_injective`,
`Mathlib.Data.Nat.Bitwise` (`Nat.xor_one_of_even`) and
`Mathlib.Algebra.Group.Nat.Even` (`Nat.even_iff`).

The bit and block identities used by the incidence and order proofs.
-/

@[expose] public section

namespace Obfuscation.Routing

@[simp] theorem flipSite_involutive {q : ℕ} (r : Fin (bM q)) (y : Site q) :
    flipSite r (flipSite r y) = y := by
  apply Fin.ext
  change (y.val ^^^ 2 ^ r.val) ^^^ 2 ^ r.val = y.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

@[simp] theorem flipSite_bit {q : ℕ} (r : Fin (bM q)) (y : Site q) :
    (flipSite r y).val.testBit r.val = !y.val.testBit r.val := by
  change (y.val ^^^ 2 ^ r.val).testBit r.val = _
  simp

@[simp] theorem pairSite_bit {q : ℕ} (r : Fin (bM q)) (upper : Bool) (y : Site q) :
    (pairSite r upper y).val.testBit r.val = upper := by
  cases h : y.val.testBit r.val <;> cases upper <;> simp [pairSite, h]

@[simp] theorem pairSite_pairSite {q : ℕ} (r : Fin (bM q)) (upper lower : Bool) (y : Site q) :
    pairSite r upper (pairSite r lower y) = pairSite r upper y := by
  cases h : y.val.testBit r.val <;> cases upper <;> cases lower <;> simp [pairSite, h]

theorem pairSite_eq_self {q : ℕ} (r : Fin (bM q)) (y : Site q) :
    pairSite r (y.val.testBit r.val) y = y := by
  simp [pairSite]

theorem pairSite_eq_or_flip {q : ℕ} (r : Fin (bM q)) (upper : Bool) (y : Site q) :
    pairSite r upper y = y ∨ pairSite r upper y = flipSite r y := by
  unfold pairSite
  split <;> simp

theorem offsetCode_bijective {q : ℕ} : Function.Bijective (@offsetCode q) := by
  constructor
  · intro u v h
    have val := congrArg Fin.val h
    cases u <;> cases v
    all_goals simp [offsetCode] at val
    all_goals first | rfl | exact congrArg some (Fin.ext val)
  · intro i
    by_cases hi : i.val = 0
    · exact ⟨none, Fin.ext hi.symm⟩
    · exact ⟨some ⟨i.val - 1, by have := i.isLt; omega⟩, Fin.ext (by dsimp [offsetCode]; omega)⟩

private def offsetMask {q : ℕ} : Offset q → ℕ
  | none => 0
  | some r => 2 ^ r.val

private theorem offsetMask_injective {q : ℕ} : Function.Injective (@offsetMask q) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some r => exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos r.val)) h.symm)
  | some r =>
    cases v with
    | none => exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos r.val)) h)
    | some s =>
      exact congrArg some (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) h))

private theorem applyOffset_val {q : ℕ} (offset : Offset q) (y : Site q) :
    (applyOffset offset y).val = y.val ^^^ offsetMask offset := by
  cases offset <;> simp [applyOffset, offsetMask, flipSite]

theorem applyOffset_injective_at {q : ℕ} (y : Site q) :
    Function.Injective (fun offset : Offset q => applyOffset offset y) := by
  intro a b h
  have val := congrArg Fin.val h
  rw [applyOffset_val, applyOffset_val] at val
  apply offsetMask_injective
  have cancel := congrArg (fun k : ℕ => y.val ^^^ k) val
  simpa [← Nat.xor_assoc] using cancel

theorem flipSite_column_bit {q : ℕ} (r : Fin (bM q)) (y : Site q) (lo : r.val < q) :
    (flipSite r y).row = y.row ∧ (flipSite r y).column = flipCoordinate ⟨r.val, lo⟩ y.column := by
  have lt := Nat.pow_lt_pow_right (by decide : (1 : ℕ) < 2) lo
  constructor
  · apply Fin.ext
    change (y.val ^^^ 2 ^ r.val) / 2 ^ q = y.val / 2 ^ q
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt lt, Nat.xor_zero]
  · apply Fin.ext
    change (y.val ^^^ 2 ^ r.val) % 2 ^ q = (y.val % 2 ^ q) ^^^ 2 ^ r.val
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt lt]

theorem flipSite_row_bit {q : ℕ} (r : Fin (bM q)) (y : Site q) (hi : q ≤ r.val) :
    (flipSite r y).column = y.column ∧
      (flipSite r y).row = flipCoordinate ⟨r.val - q, by have hr : r.val < 2 * q := r.isLt; omega⟩ y.row := by
  have pow : 2 ^ r.val = 2 ^ (r.val - q) * 2 ^ q := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hi]
  constructor
  · apply Fin.ext
    change (y.val ^^^ 2 ^ r.val) % 2 ^ q = y.val % 2 ^ q
    rw [Nat.xor_mod_two_pow, pow, Nat.mul_mod_left, Nat.xor_zero]
  · apply Fin.ext
    change (y.val ^^^ 2 ^ r.val) / 2 ^ q = (y.val / 2 ^ q) ^^^ 2 ^ (r.val - q)
    rw [Nat.xor_div_two_pow, pow, Nat.mul_div_cancel _ (Nat.two_pow_pos q)]

@[simp] theorem blockLow_zero (y : ℕ) : blockLow 0 y = y := by
  simp [blockLow]

@[simp] theorem blockHigh_zero (y : ℕ) : blockHigh 0 y = y := by
  simp [blockHigh]

theorem blockLow_le (r y : ℕ) : blockLow r y ≤ y := Nat.div_mul_le_self _ _

theorem blockHigh_ge (r y : ℕ) : y ≤ blockHigh r y := by
  have split := Nat.mod_add_div y (2 ^ r)
  rw [Nat.mul_comm (2 ^ r)] at split
  have remainder := Nat.mod_lt y (Nat.two_pow_pos r)
  unfold blockHigh blockLow
  omega

theorem blockHigh_lt {r y bits : ℕ} (hr : r ≤ bits) (hy : y < 2 ^ bits) :
    blockHigh r y < 2 ^ bits := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  rw [hk, Nat.pow_add] at hy ⊢
  have div : y / 2 ^ r < 2 ^ k :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).2 (by simpa only [Nat.mul_comm (2 ^ k)] using hy)
  calc
    blockHigh r y < (y / 2 ^ r + 1) * 2 ^ r := by
      rw [Nat.succ_mul]
      unfold blockHigh blockLow
      have := Nat.two_pow_pos r
      omega
    _ ≤ 2 ^ k * 2 ^ r := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt div)
    _ = _ := Nat.mul_comm _ _

theorem blockLow_same {r y d : ℕ} (hd : d < 2 ^ r) (hy : blockLow r y = y) :
    blockLow r (y + d) = y := by
  have addition : y + d = d + 2 ^ r * (y / 2 ^ r) := by
    rw [Nat.mul_comm (2 ^ r)]
    change y + d = d + blockLow r y
    rw [hy, Nat.add_comm]
  have hdiv : (y + d) / 2 ^ r = y / 2 ^ r := by
    rw [addition, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hd, Nat.zero_add]
  unfold blockLow
  rw [hdiv]
  exact hy

theorem blockLow_idempotent (r y : ℕ) : blockLow r (blockLow r y) = blockLow r y := by
  simp [blockLow, Nat.mul_div_cancel _ (Nat.two_pow_pos r)]

theorem blockHigh_low (r y : ℕ) : blockHigh r (blockLow r y) = blockHigh r y := by
  simp [blockHigh, blockLow_idempotent]

theorem blockLow_high (r y : ℕ) : blockLow r (blockHigh r y) = blockLow r y := by
  unfold blockHigh
  apply blockLow_same
  · have := Nat.two_pow_pos r
    omega
  · exact blockLow_idempotent r y

theorem blockHigh_idempotent (r y : ℕ) : blockHigh r (blockHigh r y) = blockHigh r y := by
  change blockLow r (blockHigh r y) + (2 ^ r - 1) = blockHigh r y
  rw [blockLow_high]
  rfl

theorem blockHigh_eq_iff (r x y : ℕ) : blockHigh r x = blockHigh r y ↔ blockLow r x = blockLow r y := by
  unfold blockHigh
  omega

theorem blockLow_flip {q k : ℕ} (r : Fin (bM q)) (y : Site q) (hr : r.val < k) :
    blockLow k (flipSite r y).val = blockLow k y.val := by
  change (y.val ^^^ 2 ^ r.val) / 2 ^ k * 2 ^ k = _
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : (1 : ℕ) < 2) hr),
    Nat.xor_zero]
  rfl

theorem blockLow_pair {q k : ℕ} (r : Fin (bM q)) (upper : Bool) (y : Site q) (hr : r.val < k) :
    blockLow k (pairSite r upper y).val = blockLow k y.val := by
  unfold pairSite
  split
  · rfl
  · exact blockLow_flip r y hr

theorem blockHigh_pair {q k : ℕ} (r : Fin (bM q)) (upper : Bool) (y : Site q) (hr : r.val < k) :
    blockHigh k (pairSite r upper y).val = blockHigh k y.val :=
  (blockHigh_eq_iff ..).2 (blockLow_pair r upper y hr)

theorem blockLow_succ_le (r y : ℕ) : blockLow (r + 1) y ≤ blockLow r y := by
  unfold blockLow
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem blockHigh_le_succ (r y : ℕ) : blockHigh r y ≤ blockHigh (r + 1) y := by
  unfold blockHigh blockLow
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_right_comm]
  have step : y / 2 ^ r < y / 2 ^ r / 2 * 2 + 2 := by omega
  have mul := Nat.mul_le_mul_right (2 ^ r) (Nat.succ_le_of_lt step)
  rw [Nat.succ_mul, Nat.add_mul] at mul
  have two := Nat.two_pow_pos r
  omega

theorem turn_block_lt {q : ℕ} (r : Fin (bM q)) (y : Site q)
    (low : y.val.testBit r.val = false) :
    blockHigh r.val y.val < blockLow r.val (flipSite r y).val := by
  have even : Even (y.val / 2 ^ r.val) := by
    rw [Nat.even_iff]
    simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_two_ne_one] using low
  change y.val / 2 ^ r.val * 2 ^ r.val + (2 ^ r.val - 1) <
    (y.val ^^^ 2 ^ r.val) / 2 ^ r.val * 2 ^ r.val
  rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos _), Nat.xor_one_of_even even, Nat.succ_mul]
  have := Nat.two_pow_pos r.val
  omega

end Obfuscation.Routing

end
