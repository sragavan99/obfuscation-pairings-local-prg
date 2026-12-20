module

public import Obfuscation.Defs.Bilinear.ConstructionInputs
public import Obfuscation.Defs.Pairing

/-!
Provenance: new-here — `def:digits` and `def:selector`.

The Bilinear digit exponent and base apply to the private sum as an integer.
The positive-level payload consists of two written group triples and a zero flag.
The widths, weighted invocation count, field draw count and forest rule reuse
the bilinear descent definitions.
-/

@[expose] public section

namespace Obfuscation.FE1

open Bilinear

/-- One group-two element and two group-one elements, each with a sentinel. -/
abbrev selectorPayWidth := payloadShareLength

/-- A zero flag followed by the two written shares. -/
abbrev selectorPayloadLength := payloadLength

abbrev SelectorDigit (r : ℕ) := Fin (digitBase r)

abbrev SelectorGuess (r : ℕ) := SelectorDigit r × SelectorDigit r

/-- The high and low digits, in that order. The private sum is bounded by the matching cap. -/
def privateSumDigits (r : ℕ) (sum : Fin (digitBase r ^ 2)) : SelectorGuess r :=
  have hD : 0 < digitBase r := pow_pos (by decide) _
  (⟨sum.val / digitBase r, (Nat.div_lt_iff_lt_mul hD).2 (by simpa only [pow_two] using sum.isLt)⟩,
    ⟨sum.val % digitBase r, Nat.mod_lt _ hD⟩)

/-- The two digit words use little-endian integer encoding. -/
def selectorDigitWords (r : ℕ) (digits : SelectorGuess r) :
    def_bits (digitExponent r) × def_bits (digitExponent r) :=
  (pairingNatWord _ digits.1.val, pairingNatWord _ digits.2.val)

/-- XOR with an e-bit shift acts on the e-bit digit space. -/
def xorSelectorDigit {r : ℕ} (x shift : SelectorDigit r) : SelectorDigit r :=
  ⟨x.val ^^^ shift.val, Nat.xor_lt_two_pow x.isLt shift.isLt⟩

/-- One invocation for each guess, payload bit, output component and dot-product term. -/
abbrev selectorInvocationCount := weightedInvocations

def selectorKeyColumnCount (L D Z : ℕ) : ℕ :=
  2 * L * Z * D ^ 2

abbrev selectorWeightDrawCount := selectorFieldDrawCount

noncomputable def selectorInvocationRule {k : ℕ} (s : Schedule k) (M ℓ₁ ℓ₂ : ℕ) : ForestRule k M :=
  weightedInvocationRule s M ℓ₁ ℓ₂

end Obfuscation.FE1

end
