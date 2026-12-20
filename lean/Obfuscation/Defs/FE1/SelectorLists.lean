module

public import Obfuscation.Defs.FE1.ModPDraw
public import Obfuscation.Defs.FE1.Selector

/-!
Provenance: new-here — `def:selector` and `lem:selector-realization`.

Tape blocks use one bounded word per field draw, including the three masks for each
private sum. The public slot indices keep the per-triple entries distinct. A high
payload bit appears opposite the second-list constant and a low payload bit opposite
the first-list constant. The inherited weighted terms use the existing child readout.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ r : ℕ} {old next : F.Desc κ} {G C : Type}

/-- Blocks selected by the public draw ranges in the instructions. -/
structure SelectorDrawWords (F : def_pairing) (κ r ell : ℕ) (G C : Type) where
  shifts : G × C → def_bits (Bilinear.digitExponent r) × def_bits (Bilinear.digitExponent r)
  matrix : SelectorPayloadBit F κ → G → SelectorDigit r → Fin 2 → Fin 2 → def_bits ell
  column : SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → def_bits ell
  masks : G × C → def_bits ell × (Fin 2 → def_bits ell)

def SelectorDrawWords.decodedShifts {ell : ℕ} (words : SelectorDrawWords F κ r ell G C)
    (pair : G × C) : SelectorGuess r :=
  ((Cslib.BitString.equivFin _) (words.shifts pair).1, (Cslib.BitString.equivFin _) (words.shifts pair).2)

def SelectorDrawWords.toCoins {ell : ℕ} (words : SelectorDrawWords F κ r ell G C)
    (old next : F.Desc κ) : SelectorCoins F κ old next r G C where
  shifts := words.decodedShifts
  rawMatrix bit grid digit i j := modPDraw (words.matrix bit grid digit i j)
  rawColumn bit matching digit i := modPDraw (words.column bit matching digit i)
  masks pair := (modPDraw (words.masks pair).1, fun i => modPDraw ((words.masks pair).2 i))

inductive SelectorLeftSlot (F : def_pairing) (κ r : ℕ) (G C : Type) where
  | one
  | matrix (pair : G × C) (guess : SelectorDigit r) (bit : SelectorPayloadBit F κ)
      (out inner : Fin 2) (shifted : Bool)
  | payload (pair : G × C) (guess : SelectorDigit r) (bit : Fin (SelectorPayWidth F κ))
  deriving DecidableEq

inductive SelectorRightSlot (F : def_pairing) (κ r : ℕ) (G C : Type) where
  | one
  | column (pair : G × C) (guess : SelectorDigit r) (bit : SelectorPayloadBit F κ)
      (inner : Fin 2) (shifted : Bool)
  | payload (pair : G × C) (guess : SelectorDigit r) (bit : Fin (SelectorPayWidth F κ))
  deriving DecidableEq

def selectorTripleOrder (grids : List G) (matchings : List C) : List (G × C) :=
  grids.flatMap fun grid => matchings.map fun matching => (grid, matching)

def selectorLeftOrder (F : def_pairing) (κ r : ℕ) (grids : List G) (matchings : List C) :
    List (SelectorLeftSlot F κ r G C) :=
  .one :: (selectorTripleOrder grids matchings).flatMap fun pair =>
    (List.finRange (Bilinear.digitBase r)).flatMap fun digit =>
      ((List.finRange (SelectorPayloadLength F κ)).flatMap fun bit =>
        (List.finRange 2).flatMap fun out =>
          (List.finRange 2).flatMap fun inner =>
            [.matrix pair digit bit out inner false, .matrix pair digit bit out inner true]) ++
      (List.finRange (SelectorPayWidth F κ)).map fun i => .payload pair digit i

def selectorRightOrder (F : def_pairing) (κ r : ℕ) (grids : List G) (matchings : List C) :
    List (SelectorRightSlot F κ r G C) :=
  .one :: (selectorTripleOrder grids matchings).flatMap fun pair =>
    (List.finRange (Bilinear.digitBase r)).flatMap fun digit =>
      ((List.finRange (SelectorPayloadLength F κ)).flatMap fun bit =>
        (List.finRange 2).flatMap fun inner =>
          [.column pair digit bit inner false, .column pair digit bit inner true]) ++
      (List.finRange (SelectorPayWidth F κ)).map fun i => .payload pair digit i

def selectorLeftSlotValue {R : Type} [Semiring R]
    (shifts : G × C → SelectorGuess r)
    (matrix : SelectorPayloadBit F κ → G → SelectorDigit r → Matrix (Fin 2) (Fin 2) R)
    (payload : G × C → SelectorDigit r → SelectorWrittenTriple F κ) :
    SelectorLeftSlot F κ r G C → R
  | .one => 1
  | .matrix pair guess bit out inner shifted =>
      let v := matrix bit pair.1 guess out inner
      if shifted then ((xorSelectorDigit guess (shifts pair).1).val : R) * v else v
  | .payload pair guess i => selectorBitValue (payload pair guess i)

def selectorRightSlotValue {R : Type} [Semiring R]
    (shifts : G × C → SelectorGuess r)
    (column : SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → R)
    (payload : G × C → SelectorDigit r → SelectorWrittenTriple F κ) :
    SelectorRightSlot F κ r G C → R
  | .one => 1
  | .column pair guess bit inner shifted =>
      let v := column bit pair.2 guess inner
      if shifted then ((xorSelectorDigit guess (shifts pair).2).val : R) * v else v
  | .payload pair guess i => selectorBitValue (payload pair guess i)

def selectorLeftValue (tape : SelectorCoins F κ old next r G C)
    (base : G × C → QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old) :
    SelectorLeftSlot F κ r G C → F.Scalar κ next :=
  selectorLeftSlotValue tape.shifts tape.matrix (fun pair => selectorWrittenHigh tape (base pair) row pair)

def selectorRightValue (tape : SelectorCoins F κ old next r G C) (row : Fin 2 → F.Scalar κ old) :
    SelectorRightSlot F κ r G C → F.Scalar κ next :=
  selectorRightSlotValue tape.shifts tape.column (selectorWrittenLow tape row)

/-- The entries appended to the next level, without any private sum as an input. -/
def selectorEntries (tape : SelectorCoins F κ old next r G C)
    (base : G × C → QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old)
    (grids : List G) (matchings : List C) : List (F.Scalar κ next) × List (F.Scalar κ next) :=
  ((selectorLeftOrder F κ r grids matchings).map (selectorLeftValue tape base row),
    (selectorRightOrder F κ r grids matchings).map (selectorRightValue tape row))

/-- Insert one node's values into the extra entries of a level, after its base descent list. -/
def selectorAppendValues {A R : Type} {n before after : ℕ} (base : Fin n → R)
    (earlier : Fin before → R) (slots : List A) (value : A → R) (later : Fin after → R) :
    Fin (n + (before + (slots.length + after))) → R :=
  Fin.append base (Fin.append earlier (Fin.append (value ∘ slots.get) later))

/-- The bit after the flag addresses exactly one of the two shares. -/
def selectorPayloadSlot (bit : SelectorPayloadBit F κ) :
    Option (Fin (SelectorPayWidth F κ) ⊕ Fin (SelectorPayWidth F κ)) :=
  if hflag : bit.val = 0 then none else
  if h : bit.val ≤ SelectorPayWidth F κ then some (.inl ⟨bit.val - 1, by omega⟩)
  else some (.inr ⟨bit.val - 1 - SelectorPayWidth F κ, by
    have hb := bit.isLt
    change bit.val < 1 + 2 * SelectorPayWidth F κ at hb
    omega⟩)

abbrev SelectorOutputSlot (F : def_pairing) (κ r : ℕ) (G C : Type) :=
  (G × C) × SelectorGuess r × SelectorPayloadBit F κ × Fin 2

def selectorOutputOrder (F : def_pairing) (κ r : ℕ) (grids : List G) (matchings : List C) :
    List (SelectorOutputSlot F κ r G C) :=
  (selectorTripleOrder grids matchings).flatMap fun pair =>
    (selectorGuessOrder r).flatMap fun guess =>
      (List.finRange (SelectorPayloadLength F κ)).flatMap fun bit =>
        (List.finRange 2).map fun out => (pair, guess, bit, out)

/-- The terms with coefficients −D and −1, and the single payload term. -/
def selectorCorrection [DecidableEq G] [DecidableEq C]
    (output : SelectorOutputSlot F κ r G C)
    (x : SelectorLeftSlot F κ r G C) (y : SelectorRightSlot F κ r G C) : ℤ :=
  let (pair, guess, bit, out) := output
  let subtract := ∑ inner : Fin 2,
    ((if x = .matrix pair guess.1 bit out inner true ∧ y = .column pair guess.2 bit inner false
      then -(Bilinear.digitBase r : ℤ) else 0) +
    (if x = .matrix pair guess.1 bit out inner false ∧ y = .column pair guess.2 bit inner true
      then -1 else 0))
  let payload : ℤ := if out = 0 then
    match selectorPayloadSlot bit with
    | none => 0
    | some (.inl i) => if x = .payload pair guess.1 i ∧ y = .one then 1 else 0
    | some (.inr i) => if x = .one ∧ y = .payload pair guess.2 i then 1 else 0
    else 0
  subtract + payload

/-- Add the inherited child readouts and the terms at this node's public extra slots. -/
def selectorColumn {n₁ n₂ : ℕ} [DecidableEq G] [DecidableEq C]
    (child : Fin 2 → Matrix (Fin n₁) (Fin n₂) ℤ)
    (left : Fin n₁ → Option (SelectorLeftSlot F κ r G C))
    (right : Fin n₂ → Option (SelectorRightSlot F κ r G C))
    (slot : SelectorOutputSlot F κ r G C) : QuadForm ℤ n₁ n₂ :=
  fun (i, j) => (∑ inner, child inner i j) +
    ((left i).bind fun x => (right j).map fun y => selectorCorrection slot x y).getD 0

end Obfuscation.FE1

end
