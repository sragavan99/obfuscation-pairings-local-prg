module

public import Obfuscation.Statements.lem_masked_shares
public import Obfuscation.Lib.FE1.SelectorSharesLaw

/-!
Outside Lean: none.

Checks lem:masked-shares by the two translations of the uniform field-mask law.
-/

@[expose] public section

namespace Obfuscation

open FE1

theorem lem_masked_shares : Statements.lem_masked_shares := by
  intro r u v F κ d pk coins j sum _
  have eq := selectorMaskedSharesLaw_translate pk coins j sum
  exact ⟨eq, eq.trans (selectorTranslatedSharesLaw_uniform _)⟩

end Obfuscation

end
