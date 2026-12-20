module

public import Obfuscation.Defs.FE1.Digits

/-!
Provenance: new-here — `def:digits` and `lem:missing-entries`.

The arithmetic statement uses the matching cap `r` and the private sum in `[0,r]`.
The surrounding lemmas give these bounds at each nonfinal node with at least one
private sum. The two digit fields use little-endian words. The payload length is
`1 + 2 * (ℓ₂ + 2 * ℓ₁ + 3)`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear FE1

/-- `def:digits` names the two digits and their bounded encodings. -/
def def_digits : Prop :=
  ∀ (r M p ℓ₁ ℓ₂ sum : ℕ), 0 < r → r ≤ M → 4 * M < p → sum ≤ r →
    let e := digitExponent r
    let D := digitBase r
    let L := selectorPayloadLength ℓ₁ ℓ₂
    4 ^ e ≥ r + 1 ∧ (∀ e' : ℕ, 4 ^ e' ≥ r + 1 → e ≤ e') ∧
    D = 2 ^ e ∧ 2 ≤ D ∧ r < D ^ 2 ∧ sum < D ^ 2 ∧ D ^ 2 ≤ 4 * r ∧ D ^ 2 < p ∧
    L = 1 + 2 * (ℓ₂ + 2 * ℓ₁ + 3) ∧
    (∃! digits : SelectorGuess r, sum = D * digits.1.val + digits.2.val) ∧
    ∀ hBound : sum < D ^ 2,
      let digits := privateSumDigits r ⟨sum, hBound⟩
      let words := selectorDigitWords r digits
      sum = D * digits.1.val + digits.2.val ∧
      (∀ i : Fin e, words.1 i = digits.1.val.testBit i.val) ∧
      (∀ i : Fin e, words.2 i = digits.2.val.testBit i.val)

end Obfuscation.Statements

end
