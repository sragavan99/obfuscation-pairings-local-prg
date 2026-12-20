module

public import Obfuscation.Defs.Circuits

/-!
Provenance: new-here — `lem:local-randomness`.

For M = 2^q, the site of row i and column j has address iM+j. Movement code zero
preserves both coordinates. Code r+1 flips address bit r, where 0 ≤ r < 2q.
It flips column bit r when r < q and row bit r−q otherwise, counting from the
least significant bit of the relevant coordinate. Lean uses q as a parameter
and gives the row and column maps as permutations of Fin M.
-/

@[expose] public section

namespace Obfuscation.OutputMatrix

/-- XOR of a coordinate with the single-bit mask is an involution. -/
def flipCoordinate (q : ℕ) (r : Fin q) : Equiv.Perm (Fin (2 ^ q)) := by
  let flip : Fin (2 ^ q) → Fin (2 ^ q) := fun x =>
    ⟨x.val ^^^ 2 ^ r.val,
      Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) r.isLt)⟩
  have involution : Function.Involutive flip := by
    intro x
    apply Fin.ext
    change (x.val ^^^ 2 ^ r.val) ^^^ 2 ^ r.val = x.val
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact ⟨flip, flip, involution, involution⟩

/-- The low q address bits are column bits. -/
def columnPermutation (q : ℕ) (code : Fin (1 + 2 * q)) : Equiv.Perm (Fin (2 ^ q)) :=
  if h : 0 < code.val ∧ code.val ≤ q then
    flipCoordinate q ⟨code.val - 1, by omega⟩
  else Equiv.refl _

/-- The high q address bits are row bits. -/
def rowPermutation (q : ℕ) (code : Fin (1 + 2 * q)) : Equiv.Perm (Fin (2 ^ q)) :=
  if h : q < code.val then
    flipCoordinate q ⟨code.val - q - 1, by
      have hcode := code.isLt
      omega⟩
  else Equiv.refl _

/-- The mask for the same movement code on the flattened address. -/
def movementMask {q : ℕ} (code : Fin (1 + 2 * q)) : ℕ :=
  if code.val = 0 then 0 else 2 ^ (code.val - 1)

end Obfuscation.OutputMatrix

end
