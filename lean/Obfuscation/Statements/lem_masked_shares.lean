module

public import Obfuscation.Defs.FE1.SelectorPayload

/-!
Provenance: new-here — `lem:masked-shares`.

The other inputs, including the omitted sum, row coins and public key, are
fixed before the three masks are drawn independently and uniformly. Equality of
the PMFs states both the translated-exponent law and the equivalent uniform-share
law in the additive groups. The bounded draws of the real scheme are separate.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear FE1

/-- `lem:masked-shares` states the exact law of the correct-guess payload. -/
def lem_masked_shares : Prop :=
  ∀ {r u v : ℕ} (F : def_pairing) (κ : ℕ) (old : F.Desc κ)
    (pk : QuadPublicKey F κ old u v) (coins : QuadEncTape (F.Scalar κ old))
    (j : Fin v) (sum : Fin (digitBase r ^ 2)), sum.val ≤ r →
    let E := quadOmitted pk coins j (sum.val : F.Scalar κ old)
    let digits := privateSumDigits r sum
    let law := selectorMaskedSharesLaw (quadOmittedBase pk coins j) coins.r₁ digits
    law = selectorTranslatedSharesLaw E ∧ law = selectorUniformSharesLaw E

end Obfuscation.Statements

end
