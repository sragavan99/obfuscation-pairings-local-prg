module

public import Obfuscation.Defs.FE1.SecurityCounts
import Mathlib.Tactic.NormNum

/-!
Provenance: new-here — checks of `lem:fe-selective`.
Two choices expose the different maxima. The selector and quadratic
checks fix the count record and mean rank charge.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem
open scoped NNReal

private def prgHeavy : FECounts := ⟨[], [], 3, 0, 0⟩

private def pairingHeavy : FECounts := ⟨[⟨3, 1, 1, 1⟩], [], 1, 0, 0⟩

private def twoChoices : SecurityCounts := ⟨1, 1, 1, 1, [prgHeavy, pairingHeavy]⟩

/-- Different choices can maximize the two counts. K_FE sums a choice's counts before maximizing. -/
example : twoChoices.maxPRGComparisons = 3 ∧ twoChoices.maxPairingComparisons = 10 ∧
    twoChoices.twoSidedComparisons = 22 := by
  decide

/-- With zero pairing gap the sharp coefficient on the PRG gap is six. -/
example (W : ℕ) (theta : unitInterval) :
    twoChoices.sharpError W theta 1 0 = 6 + twoChoices.statisticalError W theta := by
  change (6 : ℝ≥0) * 1 + (20 : ℝ≥0) * 0 + _ = _
  simp

/-- The two-sided statistical charge adds the discarded share mass once. -/
example (W : ℕ) (theta : unitInterval) :
    twoChoices.statisticalError W theta = MainConstruction.badMass theta 1 +
      (32 * (1 + 22) * (1 + twoChoices.fieldOperationBound) : ℕ) * SecurityCounts.fieldErrorUnit W :=
  rfl

/-- The choice supplies the level and selector records used in the count. -/
example (node : SelectionLengthCounts) (level : LevelCounts) (types pad aggregates : ℕ) :
    let choice : LengthChoice 1 := ⟨fun _ => level, fun _ => 1, fun _ => [node]⟩
    let record := choice.toFECounts types pad aggregates
    record.levels = [level] ∧ record.selections = [node.toSelectionCounts] := by
  simp [LengthChoice.toFECounts, List.finRange_succ]

/-- There are one abort and two width lifts at each quadratic level on either side. -/
example (F : def_pairing) (κ : ℕ) :
    SecurityCounts.quadraticLevelCharge F κ =
      5 * groupAverage F κ (fun d => 1 / ((F.order κ d : ℝ) - 1)) := rfl

private def shortRecord : FECounts :=
  ⟨[⟨2, 3, 4, 5⟩, ⟨1, 2, 3, 2⟩], [⟨4, 5, 6⟩], 2, 7, 3⟩

private def longRecord : FECounts :=
  ⟨[⟨3, 2, 2, 4⟩], [⟨3, 3, 2⟩, ⟨1, 3, 4⟩], 1, 8, 5⟩

private def fieldChoices : SecurityCounts := ⟨3, 2, 4, 5, [shortRecord, longRecord]⟩

/-- Both choices count the level, selector and matrix terms before taking their maximum. -/
example : fieldChoices.fieldOperations shortRecord = 1053 ∧
    fieldChoices.fieldOperations longRecord = 634 ∧
    fieldChoices.fieldOperationBound = 4313088 := by
  decide

example : SecurityCounts.fieldErrorUnit 3 = (2 : ℝ≥0) ^ (-162 : ℝ) := by
  norm_num [SecurityCounts.fieldErrorUnit]

end Obfuscation.FE1

end
