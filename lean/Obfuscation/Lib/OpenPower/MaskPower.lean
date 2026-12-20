module

public import Obfuscation.Defs.OpenPower.Arithmetic

/-!
Outside Lean: `Mathlib.Data.Nat.Cast.Defs` (`Nat.cast_add`) and
`Mathlib.Algebra.Module.Defs` (`add_smul`).

An additive identity of generator multiples used to express the simulated power
[ω]₂ = [y]₂/[ϱ]₂ in the proof of `lem:one-share-sim` and the opening in the
target group.
-/

@[expose] public section

namespace Obfuscation.OpenPower

/-- Removing the known generator multiple from an ordinary sum leaves the other multiple. -/
theorem maskPower_add_sub_left (F : def_pairing) (side : PairingSide) (κ : ℕ)
    (desc : F.Desc κ) (left right : ℕ) :
    maskPower F side κ desc (left + right) - maskPower F side κ desc left =
      maskPower F side κ desc right := by
  simp [maskPower, bracketElement, Nat.cast_add, add_smul]

end Obfuscation.OpenPower

end
