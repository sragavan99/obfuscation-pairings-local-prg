module

public import Obfuscation.Defs.FE1.Selector

/-!
Outside Lean: Mathlib's `ZMod.val_natCast_of_lt` and `Nat.div_mod_unique`.
Checks when the selector difference vanishes in the receiving field.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

theorem selectorDifference_zero_iff_digits {F : def_pairing} {κ r : ℕ}
    {old next : F.Desc κ} {G C : Type} (tape : SelectorCoins F κ old next r G C)
    (pair : G × C) (sum : Fin (digitBase r ^ 2)) (guess : SelectorGuess r)
    (hp : digitBase r ^ 2 < F.order κ next) :
    selectorDifference tape pair sum.val guess = 0 ↔
      tape.unshift pair guess = privateSumDigits r sum := by
  let D := digitBase r
  let g := tape.unshift pair guess
  have hD : 0 < D := pow_pos (by decide) _
  have hword : D * g.1.val + g.2.val < D ^ 2 := by
    calc
      _ < D * g.1.val + D := Nat.add_lt_add_left g.2.isLt _
      _ = D * (g.1.val + 1) := by rw [Nat.mul_succ]
      _ ≤ D ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left D g.1.isLt
  have cast_eq : ((sum.val : F.Scalar κ next) = ↑(D * g.1.val + g.2.val)) ↔
      sum.val = D * g.1.val + g.2.val := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (sum.isLt.trans hp),
        ZMod.val_natCast_of_lt (hword.trans hp)] using hv
    · exact fun h => congrArg (fun a : ℕ => (a : F.Scalar κ next)) h
  change (sum.val : F.Scalar κ next) - D * g.1.val - g.2.val = 0 ↔
    g = privateSumDigits r sum
  rw [sub_sub, sub_eq_zero, ← Nat.cast_mul, ← Nat.cast_add, cast_eq]
  constructor
  · intro h
    have hh : g.2.val + D * g.1.val = sum.val := (Nat.add_comm _ _).trans h.symm
    obtain ⟨hi, lo⟩ := (Nat.div_mod_unique hD).mpr ⟨hh, g.2.isLt⟩
    exact Prod.ext (Fin.ext hi.symm) (Fin.ext lo.symm)
  · intro h
    rw [h]
    exact (Nat.mod_add_div sum.val D).symm.trans (Nat.add_comm _ _)

end Obfuscation.FE1

end
