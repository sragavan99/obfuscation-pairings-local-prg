module

public import Obfuscation.Defs.FE1.EncodedGroup
public import Obfuscation.Defs.FE1.Instructions
public import Obfuscation.Defs.FE1.SelectorForest
public import Obfuscation.Defs.FE1.WordParser

/-!
Provenance: new-here — `def:selector`, `lem:selector-correct` and `def:fe-scheme`.

The encryption instructions address public tape ranges. Their words produce repaired
weights and masked shares via the pairing operations on encoded descriptions.
The two shares at each shifted guess are stored in their public slot order. Recovery
uses both target flag words, reads the payload and multiplies the shares in the old
group using the same decoder as the typed selector.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ r ell : ℕ} {G C : Type}

/-- Read the shifts, masks and next-field draws from their public tape ranges. -/
def SelectionInstructions.selectorDrawWords (S : SelectionInstructions) (F : def_pairing)
    (κ ellP : ℕ) (tape : List Bool) :
    SelectorDrawWords F κ S.matchingCap ellP (Fin S.grids) (Fin S.matchings) where
  shifts pair := (tapeWord S.digitWidth (S.shiftStart pair 0) tape,
    tapeWord S.digitWidth (S.shiftStart pair 1) tape)
  matrix bit grid guess i j := tapeWord ellP (S.matrixStart ellP bit grid guess i j) tape
  column bit matching guess i := tapeWord ellP (S.columnStartAt ellP bit matching guess i) tape
  masks pair := (tapeWord ellP (S.maskStart ellP pair 0) tape,
    fun i => tapeWord ellP (S.maskStart ellP pair i.succ) tape)

namespace SelectorDrawWords

variable (words : SelectorDrawWords F κ r ell G C)

def encodedMatrix (next : EncodedGroup F κ) (bit : SelectorPayloadBit F κ) (grid : G)
    (guess : SelectorDigit r) : Matrix (Fin 2) (Fin 2) next.Scalar :=
  repairSelectorMatrix (fun i j => next.draw (words.matrix bit grid guess i j))

def encodedColumn (next : EncodedGroup F κ) (bit : SelectorPayloadBit F κ) (matching : C)
    (guess : SelectorDigit r) : Fin 2 → next.Scalar :=
  repairSelectorColumn (fun i => next.draw (words.column bit matching guess i))

def encodedMasks (old : EncodedGroup F κ) (pair : G × C) : old.Scalar × (Fin 2 → old.Scalar) :=
  let word := words.masks pair
  (old.draw word.1, fun i => old.draw (word.2 i))

def encodedGridWeight (next : EncodedGroup F κ) (invocation : SelectorInvocation F κ r)
    (grid : G) : next.Scalar :=
  let (guess, bit, out, inner) := invocation
  words.encodedMatrix next bit grid guess.1 out inner

def encodedMatchingWeight (next : EncodedGroup F κ) (invocation : SelectorInvocation F κ r)
    (matching : C) : next.Scalar :=
  let (guess, bit, _, inner) := invocation
  words.encodedColumn next bit matching guess.2 inner

end SelectorDrawWords

/-- Convert the group circuit's padded frame to the selector's written form. -/
def selectorWriteEncodedElement (F : def_pairing) (κ : ℕ) (s : PairingSide)
    (word : def_bits (F.elementLength s κ)) : def_bits (F.elementLength s κ + 1) :=
  selectorWriteField _ (Cslib.Encoding.undelimit (List.ofFn word))

def selectorWriteEncodedShare (F : def_pairing) (κ : ℕ) (share : SelectorEncodedTriple F κ) :
    SelectorWrittenTriple F κ :=
  selectorJoinShareFields (F := F) (κ := κ) (selectorWriteEncodedElement F κ .two share.1)
    (selectorWriteEncodedElement F κ .one (share.2 0)) (selectorWriteEncodedElement F κ .one (share.2 1))

def selectorEncodedBracket (old : EncodedGroup F κ) (powers : old.Scalar × (Fin 2 → old.Scalar)) :
    SelectorEncodedTriple F κ :=
  (old.bracket .two powers.1, fun i => old.bracket .one (powers.2 i))

def selectorEncodedHighShare (old : EncodedGroup F κ) (base : SelectorEncodedTriple F κ)
    (row : Fin 2 → old.Scalar) (masks : old.Scalar × (Fin 2 → old.Scalar)) (digit : SelectorDigit r) :
    SelectorEncodedTriple F κ :=
  selectorMultiplyShares F κ old.description base (selectorEncodedBracket old (selectorHighExponents row masks digit))

def selectorEncodedLowShare (old : EncodedGroup F κ) (row : Fin 2 → old.Scalar)
    (masks : old.Scalar × (Fin 2 → old.Scalar)) (digit : SelectorDigit r) : SelectorEncodedTriple F κ :=
  selectorEncodedBracket old (selectorLowExponents row masks digit)

/-- Compute the extra entries for the next level from public row products and the tape. -/
def selectorEncodedEntries (old next : EncodedGroup F κ) (S : SelectionInstructions)
    (words : SelectorDrawWords F κ S.matchingCap ell (Fin S.grids) (Fin S.matchings))
    (base : Fin S.grids × Fin S.matchings → SelectorEncodedTriple F κ) (row : Fin 2 → old.Scalar) :
    List next.Scalar × List next.Scalar :=
  let triples := selectorTripleOrder (List.finRange S.grids) (List.finRange S.matchings)
  let shares := (triples.flatMap fun pair =>
    let baseEntry := base pair
    let masks := words.encodedMasks old pair
    let shift := words.decodedShifts pair
    (List.finRange S.digitBase).map fun guess =>
      let hi := selectorEncodedHighShare old baseEntry row masks (xorSelectorDigit guess shift.1)
      let lo := selectorEncodedLowShare old row masks (xorSelectorDigit guess shift.2)
      (selectorWriteEncodedShare F κ hi, selectorWriteEncodedShare F κ lo)).toArray
  let atGuess := fun (pair : Fin S.grids × Fin S.matchings) (guess : SelectorDigit S.matchingCap) =>
    shares[(pair.1.val * S.matchings + pair.2.val) * S.digitBase + guess.val]?.getD
      (fun _ => false, fun _ => false)
  let left := selectorLeftSlotValue words.decodedShifts (words.encodedMatrix next)
    (fun pair guess => (atGuess pair guess).1)
  let right := selectorRightSlotValue words.decodedShifts (words.encodedColumn next)
    (fun pair guess => (atGuess pair guess).2)
  ((S.leftOrder F κ).map left, (S.rightOrder F κ).map right)

/-- Recover exactly the written shares and combine them with the old group's operations. -/
def selectorRecoverEncoded (old next : EncodedGroup F κ) (r : ℕ) (words : SelectorTargetWords F κ r) :
    Option (SelectorGuess r × SelectorEncodedTriple F κ) := do
  let (guess, hi, lo) ← selectorRecoverShares F κ r (next.zero .target) (next.generator .target)
    next.readBit words
  return (guess, selectorMultiplyShares F κ old.description hi lo)

end Obfuscation.FE1

end
