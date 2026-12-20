module

public import Obfuscation.Defs.FE1.Selector

/-!
Provenance: new-here — `lem:selector-correct`.

The next group's prime order exceeds `4*M`, so the two flag components detect the
unique shifted digit pair on every tape after deterministic repairs. The encoded
comparison function reconstitutes the three fields in the previous group with the
three addition circuits. The comparison recovers masked shares and multiplies
them componentwise.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear FE1

/-- `lem:selector-correct` states recovery through the unique double-zero flag. -/
def lem_selector_correct : Prop :=
  ∀ {r M u v : ℕ}, r ≤ M → 0 < r →
  ∀ (F : def_pairing) (κ : ℕ) (old next : F.Desc κ),
  4 * M < F.order κ old → 4 * M < F.order κ next →
  ∀ {G C : Type} (tape : SelectorCoins F κ old next r G C)
    (pk : QuadPublicKey F κ old u v) (coins : QuadEncTape (F.Scalar κ old))
    (pair : G × C) (j : Fin v) (sum : Fin (digitBase r ^ 2)), sum.val ≤ r →
    let base := quadOmittedBase pk coins j
    let digits := privateSumDigits r sum
    let correct := tape.unshift pair digits
    let out := selectorOutput tape base coins.r₁ pair sum.val
    let hi := selectorHighShare base coins.r₁ (tape.masks pair) digits.1
    let lo := selectorLowShare coins.r₁ (tape.masks pair) digits.2
    let E := quadOmitted pk coins j (sum.val : F.Scalar κ old)
    (∀ guess, out guess (selectorFlagBit F κ) = 0 ↔ guess = correct) ∧
    (∀ bit i, out correct bit i =
      if i = 0 then selectorBitValue (selectorPayload tape base coins.r₁ pair correct bit) else 0) ∧
    selectorPayload tape base coins.r₁ pair correct =
      selectorJoinPayload (selectorWriteShare hi) (selectorWriteShare lo) ∧
    hi.add lo = E ∧
    selectorRecover F κ r next (F.encodeDesc κ old) (selectorTargetWords F κ next out) =
      some (correct, selectorEncodeOmitted E)

end Obfuscation.Statements

end
