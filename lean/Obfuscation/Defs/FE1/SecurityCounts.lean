module

public import Obfuscation.Defs.FE1.PublicPlan
public import Obfuscation.Defs.FE1.SelectorHybrid

/-!
Provenance: new-here — `lem:fe-selective`.

Each choice contributes one `FECounts` record with its selector counts.
The PRG and pairing maxima are taken separately, and the common loss uses
the maximum of their per-choice sum. The paper books one bad-share mass
and uses k = 6d. The paper's proof assigns five mean inverse-order charges per
level and side. The Lean quadratic security statement uses the minimum order
instead.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem
open scoped NNReal

def LengthChoice.toFECounts {levels : ℕ} (choice : LengthChoice levels)
    (outputTypes padWidth aggregateColumns : ℕ) : FECounts where
  levels := (List.finRange levels).map choice.levelCounts
  selections := ((List.finRange levels).flatMap choice.selectionCounts).map (·.toSelectionCounts)
  outputTypes := outputTypes
  padWidth := padWidth
  aggregateColumns := aggregateColumns

def PublicPlan.toFECounts {C : Configuration} {I : Instance} (plan : PublicPlan C I) : FECounts :=
  let ellP := C.scalarTapeWidth I
  let choice := plan.instructions.lengthChoice C.pairing (C.groupIndex I) (C.rootBlocks I) (C.rootColumns I)
  choice.toFECounts (C.matrixTypes I) (ExpGarbling.wB ellP) (ExpGarbling.AM (C.gridLog I) ellP)

/-- The fixed dimensions and records used to count comparisons over all public wirings. -/
structure SecurityCounts where
  shares : ℕ
  levels : ℕ
  tracks : ℕ
  matrixWidth : ℕ
  choices : List FECounts

def Instance.securityCounts (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants)
    (choices : List FECounts) : SecurityCounts where
  shares := I.shareCount B c C
  levels := levelCount B
  tracks := Routing.D (I.gridLog B c C)
  matrixWidth := I.matrixWidth B c C
  choices := choices

namespace SecurityCounts

variable (counts : SecurityCounts)

def prgComparisons (choice : FECounts) : ℕ :=
  counts.shares * choice.outputTypes * counts.matrixWidth

def pairingComparisons (choice : FECounts) : ℕ :=
  3 * counts.levels +
    (choice.selections.map fun node =>
      selectorComparisonCount node.copies node.products node.depthWidth).sum +
    counts.tracks * counts.matrixWidth ^ 2

def maxPRGComparisons : ℕ :=
  (counts.choices.map counts.prgComparisons).foldl max 0

def maxPairingComparisons : ℕ :=
  (counts.choices.map counts.pairingComparisons).foldl max 0

def maxCombinedComparisons : ℕ :=
  (counts.choices.map fun choice =>
    counts.prgComparisons choice + counts.pairingComparisons choice).foldl max 0

def twoSidedComparisons : ℕ := 2 * counts.maxCombinedComparisons

def fieldOperations (choice : FECounts) : ℕ :=
  1 + (choice.levels.map fun level => 1 + level.firstList + level.secondList + level.keyColumns).sum +
    (choice.selections.map fun node =>
      node.copies * (1 + node.products * node.depthWidth) * (3 + node.columnWidth * node.depthWidth)).sum +
    (1 + choice.padWidth + choice.aggregateColumns + counts.tracks) * counts.matrixWidth ^ 2

def fieldOperationBound : ℕ :=
  2 ^ 12 * (counts.choices.map counts.fieldOperations).foldl max 0

def fieldCharge : ℕ := 32 * (1 + counts.twoSidedComparisons) * (1 + counts.fieldOperationBound)

def fieldErrorUnit (W : ℕ) : ℝ≥0 := (2 : ℝ≥0) ^ (-(2 * (W : ℝ) ^ (4 : ℕ)))

/-- The quadratic switch's abort and its two width lifts, at one level on one side. -/
def quadraticLevelCharge (F : def_pairing) (κ : ℕ) : ℝ :=
  5 * groupAverage F κ (fun d => 1 / ((F.order κ d : ℝ) - 1))

/-- Rank failures for a single selector or exponent-garbling width lift. -/
def widthRankCharge (F : def_pairing) (κ : ℕ) : ℝ :=
  2 * groupAverage F κ (fun d => 1 / ((F.order κ d : ℝ) - 1))

/-- Bounded draws, raw changes and repairs, followed by the rank and abort charges. -/
def fieldErrorSum (F : def_pairing) (κ W : ℕ) : ℝ :=
  let K := counts.twoSidedComparisons
  let bound := counts.fieldOperationBound
  let boundedDraws := (2 + 2 * K) * bound
  let rawAndIntervalChanges := 2 * bound
  let repairs := 2 * bound
  let unit : ℝ := fieldErrorUnit W
  (boundedDraws + rawAndIntervalChanges + repairs : ℕ) * unit +
    (2 * counts.levels : ℕ) * quadraticLevelCharge F κ + K * widthRankCharge F κ

def statisticalError (W : ℕ) (theta : unitInterval) : ℝ≥0 :=
  MainConstruction.badMass theta counts.shares + (counts.fieldCharge : ℝ≥0) * fieldErrorUnit W

def sharpError (W : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0) : ℝ≥0 :=
  (2 * counts.maxPRGComparisons : ℕ) * epsS + (2 * counts.maxPairingComparisons : ℕ) * epsP +
    counts.statisticalError W theta

def commonError (W : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0) : ℝ≥0 :=
  (counts.twoSidedComparisons : ℝ≥0) * (epsS + epsP) + counts.statisticalError W theta

end SecurityCounts

end Obfuscation.FE1

end
