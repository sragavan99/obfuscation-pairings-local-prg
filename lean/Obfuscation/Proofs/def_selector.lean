module

public import Obfuscation.Statements.def_selector
public import Obfuscation.Lib.FE1.SelectorWeightsLaw

/-!
Outside Lean: none.

Checks def:selector by shift invariance, the matrix and column repairs, and the payload indexing laws.
-/

@[expose] public section

namespace Obfuscation

open FE1

theorem def_selector : Statements.def_selector := by
  refine ⟨fun _ digits => selectorUniformShifts_map digits, ?_⟩
  intro r u v ell F κ old next G C words pk coins position
  let tape := words.toCoins old next
  let base := fun pair => quadOmittedBase pk coins (position pair)
  refine ⟨?_, selectorMatrix_det_ne_zero tape, selectorColumn_ne_zero tape, ?_, ?_, ?_, ?_⟩
  · unfold selectorShareExponentiationCount
    omega
  · intro pair bit guess sum
    rfl
  · intro pair guess
    exact selectorJoinPayload_flag _ _
  · intro pair guess bit hi hb
    exact selectorJoinPayload_high _ _ bit hi hb
  · intro pair guess bit lo hb
    exact selectorJoinPayload_low _ _ bit lo hb

end Obfuscation

end
