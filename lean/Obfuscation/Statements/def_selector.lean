module

public import Obfuscation.Defs.FE1.SelectorForest

/-!
Provenance: new-here — `def:selector`.

The draws have disjoint word slots. Shifts are exact uniform digits. In the real
scheme field words, including masks, use `lem:modp-draw`. The uniform scalar law of
the paper is used after replacing those bounded draws. Matrix weights are shared
across matchings and column weights across grids. The payload uses two masked shares
with the written widths of (group two, group one, group one), separated by
coordinate after the zero flag. The declared count of share exponentiations is the arithmetic
expression for the payload, and the typed list slots and column order are public.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear FE1

/-- `def:selector` specifies the shifts, repaired weights and masked payload. -/
def def_selector : Prop :=
  (∀ (r : ℕ) (digits : SelectorGuess r),
    (selectorUniformShifts r).map (fun shift =>
      (xorSelectorDigit digits.1 shift.1, xorSelectorDigit digits.2 shift.2)) = selectorUniformShifts r) ∧
  ∀ {r u v ell : ℕ} (F : def_pairing) (κ : ℕ) (old next : F.Desc κ) {G C : Type}
    (words : SelectorDrawWords F κ r ell G C)
    (pk : QuadPublicKey F κ old u v) (coins : QuadEncTape (F.Scalar κ old))
    (position : G × C → Fin v),
    let tape := words.toCoins old next
    let base := fun pair => quadOmittedBase pk coins (position pair)
    selectorShareExponentiationCount r = 6 * digitBase r + 6 ∧
    (∀ bit g digit, (tape.matrix bit g digit).det ≠ 0) ∧
    (∀ bit c digit, tape.column bit c digit ≠ 0) ∧
    (∀ pair bit guess (sum : ℕ),
      let (hi, lo) := tape.unshift pair guess
      let mat := tape.matrix bit pair.1 guess.1
      let col := tape.column bit pair.2 guess.2
      let δ : F.Scalar κ next := (sum : F.Scalar κ next) -
        (digitBase r : F.Scalar κ next) * (hi.val : F.Scalar κ next) - (lo.val : F.Scalar κ next)
      selectorOutput tape (base pair) coins.r₁ pair sum guess bit =
        fun i => mat.mulVec col i * δ +
          if i = 0 then selectorBitValue (selectorPayload tape (base pair) coins.r₁ pair guess bit) else 0) ∧
    (∀ pair guess,
      selectorPayload tape (base pair) coins.r₁ pair guess (selectorFlagBit F κ) = false) ∧
    (∀ pair guess bit hi, selectorPayloadSlot bit = some (.inl hi) →
      selectorPayload tape (base pair) coins.r₁ pair guess bit =
        selectorWrittenHigh tape (base pair) coins.r₁ pair guess.1 hi) ∧
    (∀ pair guess bit lo, selectorPayloadSlot bit = some (.inr lo) →
      selectorPayload tape (base pair) coins.r₁ pair guess bit =
        selectorWrittenLow tape coins.r₁ pair guess.2 lo)

end Obfuscation.Statements

end
