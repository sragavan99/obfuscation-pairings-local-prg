module

public import Obfuscation.Defs.FE1.PublicChoices
import Obfuscation.Lib.FE1.Dimensions

/-!
Outside Lean: Mathlib.Data.Finset.Lattice.Fold (Finset.sup_congr).

Count identities for `lem:fe-selective`.
The arithmetic bridge applies to a supplied list of count records. The
scheme statement uses the same records as the selective game, computed
by running the public compiler over the supported index tapes. The
two-sided statistical count includes exactly one discarded mass in the
final error. At the compiler tuple, FE1 and `MainConstruction`
use the same dimensions for comparisons, field work and statistics.
The exact count and error identities apply to the public choices of the scheme.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem
open scoped NNReal

def recordCountBounds (C : Configuration) (I : Instance) (choices : List FECounts) : Prop :=
  let B := C.generator
  let c := C.compression
  let counts := I.securityCounts B c C.constants choices
  let W := C.groupW I
  let κ := C.groupIndex I
  let unit : ℝ := SecurityCounts.fieldErrorUnit W
  counts.maxPRGComparisons = counts.shares * C.matrixTypes I * counts.matrixWidth ∧
  2 * counts.maxPRGComparisons ≤ counts.twoSidedComparisons ∧
  2 * counts.maxPairingComparisons ≤ counts.twoSidedComparisons ∧
  6 * counts.levels ≤ counts.twoSidedComparisons ∧
  SecurityCounts.quadraticLevelCharge C.pairing κ ≤ 3 * unit ∧
  SecurityCounts.widthRankCharge C.pairing κ ≤ unit ∧
  counts.fieldErrorSum C.pairing κ W ≤ (counts.fieldCharge : ℝ) * unit ∧
  (∀ theta epsS epsP, counts.sharpError W theta epsS epsP ≤ counts.commonError W theta epsS epsP) ∧
  ∀ (main : MainConstruction) (shape : PublicShape) (level : ℕ),
    C.constants = Constants.ofMain main → I = Instance.ofCompiler (main.dimensions shape) level →
    main.publicChoices shape level = choices →
    (∀ choice ∈ choices,
      counts.prgComparisons choice + counts.pairingComparisons choice ≤
        main.comparisons shape B c level choice ∧
      counts.fieldOperations choice ≤ main.fieldOperations shape B c level choice) ∧
    counts.twoSidedComparisons ≤ main.feComparisons shape B c level ∧
    counts.fieldCharge ≤ main.fieldCharge shape B c level ∧
    ∀ theta, counts.statisticalError W theta ≤ main.feStatistics shape B c theta level

def feCount : Prop :=
  ∀ (C : Configuration) (valid : C.Valid) (I : Instance), C.ValidInstance I →
    let choices := C.publicChoices I (C.levels_pos valid)
    let counts := C.securityCounts I (C.levels_pos valid)
    let ellP := C.scalarTapeWidth I
    choices ≠ [] ∧ counts.shares = C.shares I ∧ counts.matrixWidth = C.matrixSide I ∧
    (∀ choice ∈ choices,
      choice.levels.length = C.levels ∧
      choice.levels.head?.map LevelCounts.keyColumns = some (C.rootColumns I) ∧
      choice.outputTypes = C.matrixTypes I ∧ choice.padWidth = ExpGarbling.wB ellP ∧
      choice.aggregateColumns = ExpGarbling.AM (C.gridLog I) ellP) ∧
    recordCountBounds C I choices

/-- At a compiler tier, the same choice records give the same count maxima and error. -/
theorem compiler_tier_security_counts (main : MainConstruction) (shape : PublicShape)
    (scheme : Configuration) (constants_eq : scheme.constants = Constants.ofMain main)
    (i : ℕ) (depthPos : 0 < scheme.levels)
    (choices_eq : main.publicChoices shape i =
      scheme.publicChoices (Instance.ofCompiler (main.dimensions shape) i) depthPos) :
    let I := Instance.ofCompiler (main.dimensions shape) i
    let counts := scheme.securityCounts I depthPos
    main.feComparisons shape scheme.generator scheme.compression i = counts.twoSidedComparisons ∧
    2 ^ 12 * ((main.publicChoices shape i).map (main.fieldOperations shape scheme.generator
      scheme.compression i)).foldl max 0 = counts.fieldOperationBound ∧
    main.fieldCharge shape scheme.generator scheme.compression i = counts.fieldCharge ∧
    ∀ theta, main.feStatistics shape scheme.generator scheme.compression theta i =
      counts.statisticalError (scheme.groupW I) theta := by
  let I := Instance.ofCompiler (main.dimensions shape) i
  let B := scheme.generator
  let c := scheme.compression
  let counts := scheme.securityCounts I depthPos
  have width_eq : I.matrixWidth B c scheme.constants = main.matrixWidth shape B c i := by
    rw [constants_eq]
    rfl
  have tracks_eq : Routing.D (I.gridLog B c scheme.constants) =
      1 + 4 * (2 * Nat.log2 (main.matrixWidth shape B c i)) := by
    rw [← width_eq, I.log2_matrixWidth B c scheme.constants]
  have shares_eq : I.shareCount B c scheme.constants = main.innerY shape B c i ^ 5 := by
    rw [constants_eq]
    rfl
  have groupW_eq : scheme.groupW I = main.groupW shape B c i := by
    change I.groupW B c scheme.constants = main.groupW shape B c i
    rw [constants_eq]
    rfl
  have sameChoices : main.publicChoices shape i = counts.choices := choices_eq
  have comparisons_eq (choice : FECounts) : main.comparisons shape B c i choice =
      counts.prgComparisons choice + counts.pairingComparisons choice := by
    simp only [MainConstruction.comparisons, counts, Configuration.securityCounts,
      Instance.securityCounts, SecurityCounts.prgComparisons, SecurityCounts.pairingComparisons,
      levelCount, selectorComparisonCount]
    rw [shares_eq, tracks_eq, width_eq]
    exact (Nat.add_assoc _ _ _).trans (Nat.add_left_comm _ _ _)
  have operations_eq (choice : FECounts) : main.fieldOperations shape B c i choice =
      counts.fieldOperations choice := by
    simp only [MainConstruction.fieldOperations, counts, Configuration.securityCounts,
      Instance.securityCounts, SecurityCounts.fieldOperations]
    rw [tracks_eq, width_eq]
  have comparisons_max_eq : main.feComparisons shape B c i = counts.twoSidedComparisons := by
    rw [MainConstruction.feComparisons, SecurityCounts.twoSidedComparisons,
      SecurityCounts.maxCombinedComparisons, sameChoices, funext comparisons_eq]
  have field_bound_eq : 2 ^ 12 * ((main.publicChoices shape i).map
      (main.fieldOperations shape B c i)).foldl max 0 = counts.fieldOperationBound := by
    rw [SecurityCounts.fieldOperationBound, sameChoices, funext operations_eq]
  have charge_eq : main.fieldCharge shape B c i = counts.fieldCharge := by
    rw [MainConstruction.fieldCharge, SecurityCounts.fieldCharge, comparisons_max_eq, field_bound_eq]
  refine ⟨comparisons_max_eq, field_bound_eq, charge_eq, fun theta => ?_⟩
  change main.feStatistics shape B c theta i = counts.statisticalError (scheme.groupW I) theta
  unfold MainConstruction.feStatistics SecurityCounts.statisticalError SecurityCounts.fieldErrorUnit
  rw [charge_eq, groupW_eq]
  change MainConstruction.badMass theta (main.innerY shape B c i ^ 5) + _ =
    MainConstruction.badMass theta (I.shareCount B c scheme.constants) + _
  rw [shares_eq]

/-- The compiler weights applied to the scheme's exact tier errors and the generator tail. -/
theorem compiler_statistics_eq (main : MainConstruction) (shape : PublicShape)
    (scheme : Configuration) (constants_eq : scheme.constants = Constants.ofMain main)
    (depthPos : 0 < scheme.levels)
    (choices_eq : ∀ i ∈ Finset.Icc 2 shape.inputs, main.publicChoices shape i =
      scheme.publicChoices (Instance.ofCompiler (main.dimensions shape) i) depthPos)
    (theta : unitInterval) :
    main.statistics shape scheme.generator scheme.compression theta =
      (compilerFECount shape.inputs : ℝ≥0) * (Finset.Icc 2 shape.inputs).sup (fun i =>
        let I := Instance.ofCompiler (main.dimensions shape) i
        (scheme.securityCounts I depthPos).statisticalError (scheme.groupW I) theta) +
      (main.generatorComparisons shape : ℝ≥0) * MainConstruction.badMass theta (main.width shape ^ 5) := by
  have tier_eq (i : ℕ) (hi : i ∈ Finset.Icc 2 shape.inputs) :
      main.feStatistics shape scheme.generator scheme.compression theta i =
        let I := Instance.ofCompiler (main.dimensions shape) i
        (scheme.securityCounts I depthPos).statisticalError (scheme.groupW I) theta :=
    (compiler_tier_security_counts main shape scheme constants_eq i depthPos (choices_eq i hi)).2.2.2 theta
  unfold MainConstruction.statistics
  rw [Finset.sup_congr rfl tier_eq]

end Obfuscation.FE1

end
