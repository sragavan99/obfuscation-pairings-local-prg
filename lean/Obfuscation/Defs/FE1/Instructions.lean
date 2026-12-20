module

public import Obfuscation.Defs.FE1.Configuration
public import Obfuscation.Defs.FE1.Lengths
public import Obfuscation.Defs.FE1.SelectorLists

/-!
Provenance: new-here — `def:instruction-list` and `def:selector`.

The public instruction list has ordinary bit products, selector entries
addressed by their public slot order, and omissions at the coordinates of
the partial quadratic ciphertext. The root extension uses one public
input-share block index, including the constant block. A numeric range in the
encryption tape gives each node its own shifts, masks, matrix and column
words; the matrix and column words are shared across their indicated grids
and matchings. The encoded key widths use the arithmetic cardinalities of the selector
lists, so deciding whether the key has enough bits needs no slot enumeration.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- A signed seed coordinate or an addressed bit of a weighted invocation. -/
inductive BitPointer where
  | seed (share type column address : ℕ) (positive : Bool)
  | gridWeight (node invocation grid bit : ℕ)
  | matchingWeight (node invocation matching bit : ℕ)
  deriving DecidableEq, Inhabited

structure BitProduct where
  active : Bool
  pointers : List BitPointer
  deriving Inhabited

def BitProduct.value (product : BitProduct) (read : BitPointer → Bool) : Bool :=
  product.active && product.pointers.all read

structure SelectionInstructions where
  /-- Ordinal of the parent in the public forest. -/
  node : ℕ
  matchingCap : ℕ
  grids : ℕ
  matchings : ℕ
  /-- One second-list coordinate per grid and matching, in that order. -/
  omissions : Array ℕ
  tapeStart : ℕ
  firstStart : ℕ
  secondStart : ℕ
  columnStart : ℕ

namespace SelectionInstructions

variable (S : SelectionInstructions)

abbrev digitWidth : ℕ := Bilinear.digitExponent S.matchingCap
abbrev digitBase : ℕ := Bilinear.digitBase S.matchingCap

def triples : ℕ := S.grids * S.matchings

def position (g : Fin S.grids) (m : Fin S.matchings) : ℕ :=
  S.omissions[g.val * S.matchings + m.val]?.getD 0

def leftOrder (F : def_pairing) (κ : ℕ) :=
  selectorLeftOrder F κ S.matchingCap (List.finRange S.grids) (List.finRange S.matchings)

def rightOrder (F : def_pairing) (κ : ℕ) :=
  selectorRightOrder F κ S.matchingCap (List.finRange S.grids) (List.finRange S.matchings)

def outputOrder (F : def_pairing) (κ : ℕ) :=
  selectorOutputOrder F κ S.matchingCap (List.finRange S.grids) (List.finRange S.matchings)

def leftCount (F : def_pairing) (κ : ℕ) : ℕ :=
  1 + S.triples * S.digitBase * (8 * SelectorPayloadLength F κ + SelectorPayWidth F κ)

def rightCount (F : def_pairing) (κ : ℕ) : ℕ :=
  1 + S.triples * S.digitBase * (4 * SelectorPayloadLength F κ + SelectorPayWidth F κ)

def outputCount (F : def_pairing) (κ : ℕ) : ℕ :=
  selectorKeyColumnCount (SelectorPayloadLength F κ) S.digitBase S.triples

def counts (F : def_pairing) (κ : ℕ) : Theorem.SelectionCounts :=
  ⟨SelectorPayloadLength F κ, S.grids, S.digitBase, S.matchings⟩

def lengthCounts (F : def_pairing) (κ : ℕ) : SelectionLengthCounts :=
  { toSelectionCounts := S.counts F κ, digitWidth := S.digitWidth }

def drawWidth (F : def_pairing) (κ ellP : ℕ) : ℕ :=
  LengthChoice.selectionTapeBits ellP (S.lengthCounts F κ) + 3 * ellP * S.triples

def shiftStart (pair : Fin S.grids × Fin S.matchings) (side : Fin 2) : ℕ :=
  S.tapeStart + ((pair.1.val * S.matchings + pair.2.val) * 2 + side.val) * S.digitWidth

def maskStart (ellP : ℕ) (pair : Fin S.grids × Fin S.matchings) (field : Fin 3) : ℕ :=
  S.tapeStart + 2 * S.digitWidth * S.triples +
    ((pair.1.val * S.matchings + pair.2.val) * 3 + field.val) * ellP

def matrixStart (ellP : ℕ) {F : def_pairing} {κ : ℕ} (bit : SelectorPayloadBit F κ)
    (g : Fin S.grids) (guess : SelectorDigit S.matchingCap) (i j : Fin 2) : ℕ :=
  S.tapeStart + 2 * S.digitWidth * S.triples + 3 * ellP * S.triples +
    ((((bit.val * S.grids + g.val) * S.digitBase + guess.val) * 2 + i.val) * 2 + j.val) * ellP

def columnStartAt (ellP : ℕ) {F : def_pairing} {κ : ℕ} (bit : SelectorPayloadBit F κ)
    (m : Fin S.matchings) (guess : SelectorDigit S.matchingCap) (i : Fin 2) : ℕ :=
  S.tapeStart + 2 * S.digitWidth * S.triples + 3 * ellP * S.triples +
    ellP * SelectorPayloadLength F κ * S.digitBase * (4 * S.grids) +
    (((bit.val * S.matchings + m.val) * S.digitBase + guess.val) * 2 + i.val) * ellP

end SelectionInstructions

/-- The root block after the leading block for the constant one. -/
def rootInputPointer (shares width block : ℕ) : Option (Fin shares × Fin width) :=
  if block = 0 then none else
    let share := (block - 1) / width
    let bit := (block - 1) % width
    if h : share < shares ∧ bit < width then some (⟨share, h.1⟩, ⟨bit, h.2⟩) else none

structure LevelInstructions where
  first : Array BitProduct
  second : Array (Option BitProduct)
  rowStart : ℕ
  selectors : List SelectionInstructions

structure InstructionList (k : ℕ) where
  levels : Fin k → LevelInstructions
  /-- The size of the tape prefix for B, the input split and seed sampler calls. -/
  prefixWidth : ℕ

namespace InstructionList

variable {k : ℕ} (I : InstructionList k)

def previousLevel (t : Fin k) : Option (Fin k) :=
  if h : 0 < t.val then some ⟨t.val - 1, (Nat.sub_lt h (by decide)).trans t.isLt⟩ else none

def incoming (t : Fin k) : List SelectionInstructions :=
  (previousLevel t).elim [] fun s => (I.levels s).selectors

def firstCount (F : def_pairing) (κ rootBlocks : ℕ) (t : Fin k) : ℕ :=
  let n := max 3 ((I.levels t).first.size + ((I.incoming t).map fun s => s.leftCount F κ).sum)
  if t.val = 0 then rootBlocks * n else n

def secondCount (F : def_pairing) (κ : ℕ) (t : Fin k) : ℕ :=
  max 3 ((I.levels t).second.size + ((I.incoming t).map fun s => s.rightCount F κ).sum)

def keyColumnCount (F : def_pairing) (κ rootColumns : ℕ) (t : Fin k) : ℕ :=
  if t.val = 0 then rootColumns else ((I.incoming t).map fun s => s.outputCount F κ).sum

def isOmitted (t : Fin k) (j : ℕ) : Bool :=
  match (I.levels t).second[j]? with
  | some none => true
  | _ => false

def omitted {F : def_pairing} {κ : ℕ} (t : Fin k) : Finset (Fin (I.secondCount F κ t)) :=
  Finset.univ.filter fun j => I.isOmitted t j

def tapeWidth (F : def_pairing) (κ ellP : ℕ) : ℕ :=
  I.prefixWidth + ∑ t : Fin k, (6 * ellP + ((I.levels t).selectors.map fun s => s.drawWidth F κ ellP).sum)

def lengthChoice (F : def_pairing) (κ rootBlocks rootColumns : ℕ) : LengthChoice k :=
  { levelCounts := fun t =>
      ⟨I.firstCount F κ rootBlocks t, I.secondCount F κ t, I.keyColumnCount F κ rootColumns t⟩
    omissions := fun t => (I.omitted (F := F) (κ := κ) t).card
    selectionCounts := fun t => (I.levels t).selectors.map fun s => s.lengthCounts F κ }

end InstructionList

end Obfuscation.FE1

end
