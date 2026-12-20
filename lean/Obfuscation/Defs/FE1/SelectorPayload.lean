module

public import Obfuscation.Defs.FE1.Digits
public import Obfuscation.Defs.FE1.PartialQuad

/-!
Provenance: new-here — `def:selector`, `lem:selector-correct` and `lem:masked-shares`.

The raw group words take the paper's final-one framing. The width bounds ℓ₁ and ℓ₂
are the public circuit lengths, which also bound the raw words. Decoding removes
the sentinel and frames the result for the group circuits. The three products of
group elements are additions in the additive presentation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {F : def_pairing} {κ : ℕ} {d : F.Desc κ}

/-- The three masks for one omitted triple are indexed in group-two then group-one order. -/
abbrev SelectorMasks (F : def_pairing) (κ : ℕ) (d : F.Desc κ) :=
  F.Scalar κ d × (Fin 2 → F.Scalar κ d)

def bracketOmitted (m : SelectorMasks F κ d) : QuadOmitted F κ d :=
  ⟨bracketElement F .two κ d m.1, fun i => bracketElement F .one κ d (m.2 i)⟩

def selectorHighExponents {R : Type} [Ring R] {r : ℕ} (row : Fin 2 → R)
    (m : R × (Fin 2 → R)) (x : SelectorDigit r) : R × (Fin 2 → R) :=
  let high : R := (Bilinear.digitBase r * x.val : ℕ)
  (high + m.1, fun i => row i * high + m.2 i)

def selectorLowExponents {R : Type} [Ring R] {r : ℕ} (row : Fin 2 → R)
    (m : R × (Fin 2 → R)) (x : SelectorDigit r) : R × (Fin 2 → R) :=
  let low : R := x.val
  (low - m.1, fun i => row i * low - m.2 i)

/-- For each private sum, the three row products in `base` are shared by all guesses. -/
def selectorHighShare {r : ℕ} (base : QuadOmitted F κ d) (row : Fin 2 → F.Scalar κ d)
    (m : SelectorMasks F κ d) (x : SelectorDigit r) : QuadOmitted F κ d :=
  base.add (bracketOmitted (selectorHighExponents row m x))

def selectorLowShare {r : ℕ} (row : Fin 2 → F.Scalar κ d)
    (m : SelectorMasks F κ d) (x : SelectorDigit r) : QuadOmitted F κ d :=
  bracketOmitted (selectorLowExponents row m x)

/-- The base uses three two-term row products. Each digit uses three powers per share. -/
def selectorShareExponentiationCount (r : ℕ) : ℕ :=
  3 * 2 + Bilinear.digitBase r * (3 + 3)

/-- A raw word followed by a sentinel and zeros. The caller's cap bounds the input length. -/
def selectorWriteField (cap : ℕ) (word : List Bool) : def_bits (cap + 1) :=
  Cslib.BitString.ofList _ (word ++ true :: List.replicate (cap - word.length) false)

/-- Remove the trailing zeros and the last one. The all-zero field has no sentinel. -/
def selectorReadField {cap : ℕ} (word : def_bits (cap + 1)) : Option (List Bool) :=
  match (List.ofFn word).reverse.dropWhile Bool.not with
  | [] => none
  | _ :: rev => some rev.reverse

def selectorWriteElement (s : PairingSide) (x : F.Carrier s κ d) :
    def_bits (F.elementLength s κ + 1) :=
  selectorWriteField _ (s.word F.family (F.publicDesc κ d) x)

def selectorReadElement (F : def_pairing) (κ : ℕ) (s : PairingSide)
    (field : def_bits (F.elementLength s κ + 1)) : Option (def_bits (F.elementLength s κ)) := do
  let raw ← selectorReadField field
  let cap := (F.format κ).elementCap s
  if raw.length ≤ cap then
    some (Cslib.BitString.ofList _ (Cslib.BitString.padWord cap raw))
  else none

abbrev SelectorPayWidth (F : def_pairing) (κ : ℕ) :=
  selectorPayWidth (F.elementLength .one κ) (F.elementLength .two κ)

abbrev SelectorPayloadLength (F : def_pairing) (κ : ℕ) :=
  selectorPayloadLength (F.elementLength .one κ) (F.elementLength .two κ)

abbrev SelectorPayloadBit (F : def_pairing) (κ : ℕ) := Fin (SelectorPayloadLength F κ)

def selectorFlagBit (F : def_pairing) (κ : ℕ) : SelectorPayloadBit F κ :=
  ⟨0, Nat.zero_lt_succ _⟩

abbrev SelectorWrittenTriple (F : def_pairing) (κ : ℕ) := def_bits (SelectorPayWidth F κ)

abbrev SelectorEncodedTriple (F : def_pairing) (κ : ℕ) :=
  def_bits (F.elementLength .two κ) × (Fin 2 → def_bits (F.elementLength .one κ))

/-- The group-two word comes before the two group-one words. -/
def selectorJoinShareFields (two : def_bits (F.elementLength .two κ + 1))
    (one₀ one₁ : def_bits (F.elementLength .one κ + 1)) : SelectorWrittenTriple F κ :=
  let joined := bitsAppend two (bitsAppend one₀ one₁)
  fun i => joined (Fin.cast (by
    simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
    omega) i)

def selectorWriteShare (x : QuadOmitted F κ d) : SelectorWrittenTriple F κ :=
  selectorJoinShareFields (F := F) (κ := κ) (selectorWriteElement .two x.two)
    (selectorWriteElement .one (x.one 0)) (selectorWriteElement .one (x.one 1))

def selectorReadShare (F : def_pairing) (κ : ℕ) (word : SelectorWrittenTriple F κ) :
    Option (SelectorEncodedTriple F κ) := do
  let joined : def_bits ((F.elementLength .two κ + 1) +
      ((F.elementLength .one κ + 1) + (F.elementLength .one κ + 1))) :=
    fun i => word (Fin.cast (by
      simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
      omega) i)
  let oneFields := bitsRight joined
  let two ← selectorReadElement F κ .two (bitsLeft joined)
  let one₀ ← selectorReadElement F κ .one (bitsLeft oneFields)
  let one₁ ← selectorReadElement F κ .one (bitsRight oneFields)
  return (two, fun i => if i = 0 then one₀ else one₁)

def selectorEncodeOmitted (x : QuadOmitted F κ d) : SelectorEncodedTriple F κ :=
  (F.encode .two κ d x.two, F.encode .one κ d ∘ x.one)

def selectorMultiplyShares (F : def_pairing) (κ : ℕ) (desc : def_bits (F.descriptionLength κ))
    (hi lo : SelectorEncodedTriple F κ) : SelectorEncodedTriple F κ :=
  let one := fun i => evalCircuit (F.operations κ .one).add
    (bitsAppend desc (bitsAppend (hi.2 i) (lo.2 i)))
  let two := evalCircuit (F.operations κ .two).add (bitsAppend desc (bitsAppend hi.1 lo.1))
  (two, one)

/-- Three independent uniform field elements. The bounded implementation uses mod-p draws. -/
def selectorUniformMasks (F : def_pairing) (κ : ℕ) (d : F.Desc κ) : PMF (SelectorMasks F κ d) :=
  PMF.uniformOfFintype _

/-- The high and low shares with all other inputs fixed and exact uniform masks. -/
def selectorMaskedSharesLaw (base : QuadOmitted F κ d) (row : Fin 2 → F.Scalar κ d)
    {r : ℕ} (digits : SelectorGuess r) : PMF (QuadOmitted F κ d × QuadOmitted F κ d) :=
  (selectorUniformMasks F κ d).map fun m =>
    (selectorHighShare base row m digits.1, selectorLowShare row m digits.2)

/-- The same shares written as `(E + [υ′], [−υ′])` with fresh uniform exponents. -/
def selectorTranslatedSharesLaw (E : QuadOmitted F κ d) :
    PMF (QuadOmitted F κ d × QuadOmitted F κ d) :=
  (selectorUniformMasks F κ d).map fun m =>
    let mask := bracketOmitted m
    (E.add mask, mask.neg)

/-- The high triple is sampled from uniform exponents and the low one is `E - U`. -/
def selectorUniformShares (E : QuadOmitted F κ d) (m : SelectorMasks F κ d) :
    QuadOmitted F κ d × QuadOmitted F κ d :=
  let U := bracketOmitted m
  (U, E.add U.neg)

def selectorUniformSharesLaw (E : QuadOmitted F κ d) :
    PMF (QuadOmitted F κ d × QuadOmitted F κ d) :=
  (selectorUniformMasks F κ d).map (selectorUniformShares E)

end Obfuscation.FE1

end
