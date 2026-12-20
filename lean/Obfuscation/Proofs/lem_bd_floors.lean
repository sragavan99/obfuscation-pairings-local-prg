module

public import Obfuscation.Statements.lem_bd_floors
public import Obfuscation.Lib.Bilinear.Floors

/-!
Outside Lean: Mathlib.Analysis.SpecialFunctions.Log.Base (`Real.rpow_logb`)
and Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_sum_of_pos`),
through Obfuscation.Lib.Bilinear.Floors.

Proof of `lem_bd_floors`.
-/

@[expose] public section

namespace Obfuscation

theorem lem_bd_floors : Statements.lem_bd_floors := by
  intro k M hk hM s
  exact ⟨s.B_bounds hM, s.r_bounds hM,
    fun hA => ⟨s.B_dvd_of_admissible M hM hA, s.B_first_le M hM hA hk, s.r_le hM hA⟩,
    s.pi_next, s.pi_mono, s.pi_le hM, s.B_crossing hM⟩

end Obfuscation

end
