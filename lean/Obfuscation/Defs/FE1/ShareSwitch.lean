module

public import Obfuscation.Defs.ExpGarbling.Basic
public import Obfuscation.Defs.SPRG.TapeForm
public import Obfuscation.Defs.Trees.FirstGood
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
Provenance: new-here — `lem:share-switch`.

The terminal evaluator is supplied with the public index tuple and a single
array in the share, type, column, row order. A prefix of the chosen
share's columns can be replaced. Every reference to each selected column
then uses that same independent fair string. The evaluator's remaining
coins r_β have their own law, independent of the indices and all columns.
The first-good weight enters only the expectations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability.PMF (expect pi)
open scoped BigOperators

/-- One compiled share contains one string for each type and column. -/
abbrev SlotColumns (types grid : ℕ) := Fin types → Fin grid → def_bits grid

abbrev MatrixIndices (shares indexWidth : ℕ) := Fin shares → def_bits indexWidth

abbrev MatrixSlots (shares types grid : ℕ) := ExpGarbling.OutputMatrix shares types grid

def slotPrefix {grid outputWidth : ℕ} (fits : grid ≤ outputWidth)
    (word : def_bits outputWidth) : def_bits grid :=
  fun row => word (row.castLE fits)

/-- Genuine columns come from independent tapes, conditional on the share index.
A request `(v, j)` replaces precisely the first `j` columns of share `v`.
The rank of a column is its type followed by its column number. -/
def matrixSlotLawGiven {native outputWidth shares types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) (indices : MatrixIndices shares block.indexWidth)
    (replace : Option (Fin shares × ℕ)) : PMF (MatrixSlots shares types grid) :=
  pi fun share => pi fun typ => pi fun column =>
    if replace.any (fun pair =>
        share == pair.1 && decide ((finProdFinEquiv (typ, column)).val < pair.2))
    then uniformBits grid
    else (block.tapeLaw tapeFits (indices share)).map (slotPrefix fits)

def matrixSlotLaw {native outputWidth shares types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) (replace : Option (Fin shares × ℕ)) :
    PMF (MatrixIndices shares block.indexWidth × MatrixSlots shares types grid) :=
  (pi fun _ : Fin shares => block.indexLaw).bind fun indices =>
    (matrixSlotLawGiven block fits tapeFits indices replace).map (indices, ·)

def shareRealLaw {native outputWidth shares types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) :
    PMF (MatrixIndices shares block.indexWidth × MatrixSlots shares types grid) :=
  matrixSlotLaw block fits tapeFits none

def shareSwitchedLaw {native outputWidth shares types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) (share : Fin shares) :
    PMF (MatrixIndices shares block.indexWidth × MatrixSlots shares types grid) :=
  matrixSlotLaw block fits tapeFits (some (share, types * grid))

abbrev shareTerminalInputWidth (indexWidth shares types grid : ℕ) : ℕ :=
  shares * indexWidth + shares * (types * (grid * grid))

def encodeSlotColumns {types grid : ℕ} (columns : SlotColumns types grid) :
    def_bits (types * (grid * grid)) :=
  Cslib.BitString.blocksEquiv.symm fun typ =>
    Cslib.BitString.blocksEquiv.symm (columns typ)

def encodeShareTerminalInput {indexWidth shares types grid : ℕ}
    (indices : MatrixIndices shares indexWidth) (columns : MatrixSlots shares types grid) :
    def_bits (shareTerminalInputWidth indexWidth shares types grid) :=
  bitsAppend (Cslib.BitString.blocksEquiv.symm indices)
    (Cslib.BitString.blocksEquiv.symm fun share => encodeSlotColumns (columns share))

/-- The terminal processing, followed by a test, after naming all its coins. -/
structure ShareTerminal (indexWidth shares types grid : ℕ) where
  Coin : Type
  coinLaw : PMF Coin
  accept : MatrixIndices shares indexWidth → MatrixSlots shares types grid → Coin → Bool

def ShareTerminal.HasSize {indexWidth shares types grid : ℕ}
    (A : ShareTerminal indexWidth shares types grid) (cap : ℕ) : Prop :=
  ∀ r ∈ A.coinLaw.support,
    ∃ D : def_circuit (shareTerminalInputWidth indexWidth shares types grid) 1,
      def_test cap D ∧ ∀ indices columns,
        evalCircuit D (encodeShareTerminalInput indices columns) 0 = A.accept indices columns r

def shareAcceptance {indexWidth shares types grid : ℕ}
    (A : ShareTerminal indexWidth shares types grid)
    (slots : PMF (MatrixIndices shares indexWidth × MatrixSlots shares types grid))
    (weight : MatrixIndices shares indexWidth → ℝ) : ℝ :=
  expect slots fun (indices, columns) =>
    weight indices * ((A.coinLaw.map (A.accept indices columns)) true).toReal

def firstGoodDensity {indexWidth shares : ℕ}
    (g : def_bits indexWidth → unitInterval) (share : Fin shares)
    (indices : MatrixIndices shares indexWidth) : ℝ :=
  Trees.firstGoodWeight (fun u => g (indices u)) share

/-- The share prepared by a one-slot PRG comparison. Earlier strings are
advice, the current one uses the challenge's first `grid` bits, and later
ones use the supplied index and independent fixed tapes. -/
def prepareShareColumns {native outputWidth types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape)
    (current : Fin (types * grid)) (earlier : SlotColumns types grid)
    (later : Fin types → Fin grid → def_bits tape)
    (index : def_bits block.indexWidth) (challenge : def_bits outputWidth) :
    SlotColumns types grid := fun typ column =>
  let number := finProdFinEquiv (typ, column)
  if number < current then earlier typ column
  else if number = current then slotPrefix fits challenge
  else slotPrefix fits (block.tapeEval tapeFits index (later typ column))

/-- The additional circuit size for the seed circuits, composition incidences and
full challenge port list. The terminal circuit's size is added separately. -/
def sharePreparationSize (seedSize compositionCoefficient indexWidth types grid outputWidth : ℕ) :
    ℕ :=
  seedSize + compositionCoefficient * (indexWidth + (types * grid) * grid) + outputWidth

/-- Conditional on the earlier strings and later tapes, a preparing circuit
receives exactly one index and one full output string. -/
def SharePreparationFits {native outputWidth types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) (seedSize compositionCoefficient : ℕ) : Prop :=
  ∀ (current : Fin (types * grid)) (earlier : SlotColumns types grid)
    (later : Fin types → Fin grid → def_bits tape),
    ∃ C : def_circuit (block.indexWidth + outputWidth) (types * (grid * grid)),
      circuitSize C ≤
        sharePreparationSize seedSize compositionCoefficient block.indexWidth types grid outputWidth ∧
      ∀ index challenge,
        evalCircuit C (bitsAppend index challenge) =
          encodeSlotColumns (prepareShareColumns block fits tapeFits current earlier later index challenge)

end Obfuscation.FE1

end
