module

public import Obfuscation.Statements.def_digits
public import Obfuscation.Lib.FE1.SelectorDigitsLaw

/-!
Outside Lean: none.

Checks def:digits by the least radix exponent, Euclidean division and the bit-word definition.
-/

@[expose] public section

namespace Obfuscation

open Bilinear FE1

theorem def_digits : Statements.def_digits := by
  intro r M p ℓ₁ ℓ₂ sum hr hrM hMp hsum
  obtain ⟨hd, hrd, hdBound⟩ := digitBase_bounds hr
  have hsumBound := hsum.trans_lt hrd
  have hdp : digitBase r ^ 2 < p := hdBound.trans_lt ((Nat.mul_le_mul_left 4 hrM).trans_lt hMp)
  refine ⟨(digitExponent_spec r).1, (digitExponent_spec r).2, rfl, hd, hrd, hsumBound, hdBound,
    hdp, rfl, ?_, fun hBound => ⟨privateSumDigits_spec ⟨sum, hBound⟩, fun _ => rfl, fun _ => rfl⟩⟩
  exact ⟨privateSumDigits r ⟨sum, hsumBound⟩, privateSumDigits_spec ⟨sum, hsumBound⟩,
    fun digits h => privateSumDigits_unique ⟨sum, hsumBound⟩ digits h⟩

end Obfuscation

end
