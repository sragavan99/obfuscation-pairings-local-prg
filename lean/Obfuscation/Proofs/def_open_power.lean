module

public import Obfuscation.Statements.def_open_power

/-!
Proof of `def_open_power`.
Outside Lean: `Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`) and Lean's `Fin.ext`.
-/

@[expose] public section

namespace Obfuscation

open ExpGarbling OpenPower

theorem def_open_power : Statements.def_open_power := by
  intro q ellP W hS P0 fits matrix cell dPrime F κ desc
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro s k
    change wireCoinCount q ellP + (k.val + maskWidth ellP W * s.val) = _
    ac_rfl
  · intro p p' same
    apply finProdFinEquiv.injective
    apply Fin.ext
    have slots := congrArg Fin.val same
    change wireCoinCount q ellP + (finProdFinEquiv p).val =
      wireCoinCount q ellP + (finProdFinEquiv p').val at slots
    exact Nat.add_left_cancel slots
  · intro s
    refine ⟨fun _ _ => rfl, ?_, rfl, fun _ _ => rfl⟩
    intro k
    simp only [cellOpening, Equiv.symm_apply_apply]
    rfl

end Obfuscation

end
