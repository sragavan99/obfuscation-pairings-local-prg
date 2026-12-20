module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Provenance: new-here — `def:sharing` and `def:connector-trees`.
Cells, matrix positions and the mask block supply the coordinate ranges of
connector sharing.
-/

@[expose] public section

namespace Obfuscation

/-- Cell coordinates are row and column, in that order. -/
abbrev SharingCell (M : ℕ) := Fin M × Fin M

/-- There are `n + 1` unknowns and `n + 2` augmented columns. -/
abbrev SharingPosition (n : ℕ) := Fin (n + 1) × Fin (n + 2)

/-- The reserved slots for the two masks per formula and share. -/
def sharingMaskBlock (n : ℕ) : ℕ := (n + 2) ^ 2

theorem sharingPositionCount_le_maskBlock (n : ℕ) :
    (n + 1) * (n + 2) ≤ sharingMaskBlock n := by
  simpa only [sharingMaskBlock, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
    Nat.mul_le_mul_right (n + 2) (Nat.le_succ (n + 1))

end Obfuscation

end
