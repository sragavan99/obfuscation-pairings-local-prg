module

import Obfuscation.Defs.Theorem.MainConstruction
import Obfuscation.Lib.CompilerProof.HardnessScale
import Mathlib.Tactic.NormNum

/-!
Checks of the comparison counts and the fixed-parameter clauses of `thm:main`. The count fixture includes a selector and two levels.
-/

noncomputable section

namespace Obfuscation.Theorem

section CountFixture

set_option exponentiation.threshold 32768

private def countRecord : FECounts :=
  ⟨[⟨2, 3, 5, 7⟩], [⟨2, 3, 5⟩, ⟨7, 11, 13⟩], 17, 19, 23⟩

private def countConstruction (C : MainConstruction) : MainConstruction :=
  { C with
    scale := ⟨0, 0, 0, 0, 0, 0, 0⟩
    capacityFloor := 32
    functionRootDegree := 32768
    publicChoices := fun _ _ => [countRecord] }

private def countGenerator (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) : SPRG.Family :=
  ⟨1, 1, 0, G⟩

private def countShape : PublicShape := ⟨1, 2, 1, 1⟩

private def countPower : ℚ := 1 / 59

private theorem fixtureStretch (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    stretchDenominator (countGenerator G) = 3 := by
  norm_num [stretchDenominator, countGenerator, show Nat.floor (1 : ℝ) = 1 by simp]

private theorem fixturePower : powerDenominator countPower = 61 := by
  norm_num [powerDenominator, countPower, show Nat.floor (59 : ℝ) = 59 by norm_num]

private theorem fixtureCap (C : MainConstruction) :
    ((countConstruction C).dimensions countShape).T = 2 ^ 15406 * 14848 := by
  have log : Nat.clog 2 ((128 : ℕ) ^ 2121 + 2) = 14848 := by
    apply Nat.le_antisymm
    · apply Nat.clog_le_of_le_pow
      decide +kernel
    · apply Nat.succ_le_of_lt
      apply (Nat.lt_clog_iff_pow_lt (by decide)).2
      decide +kernel
  simp only [MainConstruction.dimensions, compilerDimensions, CompilerScale.dimensionsAt,
    countConstruction, countShape, CompilerScale.circuitExponent, CompilerScale.width,
    CompilerScale.gateExponent, CompilerScale.savingDenominator]
  change 128 ^ 77 * (2 ^ 20 * 128 ^ 2121 * Nat.clog 2 (128 ^ 2121 + 2)) = _
  rw [log]
  rw [show (128 : ℕ) = 2 ^ 7 by rfl, ← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_assoc, ← pow_add]

private theorem fixtureRoot (C : MainConstruction) :
    compilerRootCeil 32768 ((countConstruction C).dimensions countShape).T = 2 := by
  rw [fixtureCap]
  apply Nat.le_antisymm
  · apply (Compiler.rootCeil_le_iff (by decide)).2
    decide +kernel
  · apply Nat.succ_le_of_lt
    rw [← not_le, Compiler.rootCeil_le_iff (by decide)]
    decide +kernel

private theorem fixtureY (C : MainConstruction) (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    (countConstruction C).innerY countShape (countGenerator G) countPower 2 = 256 := by
  unfold MainConstruction.innerY
  rw [fixtureStretch, fixturePower]
  simp only [MainConstruction.dimensions, compilerDimensions, CompilerDimensions.messageWidth,
    CompilerScale.dimensionsAt, countConstruction, countShape, depthCount, countGenerator]
  change nextPowerOfTwo (32 + 1 + 4 + 32 + 6 + 61 + 3 +
    compilerRootCeil 32768 ((countConstruction C).dimensions countShape).T) = _
  rw [fixtureRoot]
  rfl

private theorem fixtureM (C : MainConstruction) (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    (countConstruction C).matrixWidth countShape (countGenerator G) countPower 2 = 2 ^ 7808 := by
  unfold MainConstruction.matrixWidth MainConstruction.outputBase
  rw [fixtureY, fixtureStretch, fixturePower]
  have rootFits : compilerRootCeil 8 (16 * ((countConstruction C).dimensions countShape).T) ≤
      256 ^ (4 * 61) := by
    apply (Compiler.rootCeil_le_iff (by decide)).2
    rw [fixtureCap]
    decide +kernel
  have power : (256 : ℕ) ^ (4 * 61) = 2 ^ 1952 := by
    rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]
  rw [max_eq_left rootFits, power, nextPowerOfTwo, Nat.clog_pow 2 1952 (by decide), ← pow_mul]

private theorem fixtureM_log : Nat.log2 (2 ^ 7808) = 7808 := by
  rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]

private def comparisonValue : ℕ := 78 + 18691697672192 * 2 ^ 7808 + 62465 * 2 ^ 15616

private def fieldValue : ℕ := 1260 + 62508 * 2 ^ 15616

private theorem fixtureComparisons (C : MainConstruction)
    (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    (countConstruction C).comparisons countShape (countGenerator G) countPower 2 countRecord =
      comparisonValue := by
  unfold MainConstruction.comparisons
  rw [fixtureY, fixtureM]
  dsimp only
  rw [fixtureM_log, ← pow_mul]
  rfl

private theorem fixtureFieldOperations (C : MainConstruction)
    (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    (countConstruction C).fieldOperations countShape (countGenerator G) countPower 2 countRecord =
      fieldValue := by
  unfold MainConstruction.fieldOperations
  rw [fixtureM]
  dsimp only
  rw [fixtureM_log, ← pow_mul]
  rfl

private theorem fixtureFEComparisons (C : MainConstruction)
    (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    (countConstruction C).feComparisons countShape (countGenerator G) countPower 2 =
      2 * comparisonValue := by
  have choices : (countConstruction C).publicChoices countShape 2 = [countRecord] := rfl
  simp only [MainConstruction.feComparisons, choices, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, Nat.zero_max, fixtureComparisons]

example (C : MainConstruction) (G : (m : ℕ) → SPRG.AtLength m (SPRG.outputLength m 1)) :
    (countConstruction C).fieldCharge countShape (countGenerator G) countPower 2 =
      32 * (1 + 2 * comparisonValue) * (1 + 4096 * fieldValue) := by
  have choices : (countConstruction C).publicChoices countShape 2 = [countRecord] := rfl
  simp only [MainConstruction.fieldCharge, choices, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, Nat.zero_max, fixtureFEComparisons, fixtureFieldOperations]
  rfl

end CountFixture

section FixedParameterProjections

variable {C : MainConstruction} {B : SPRG.Family} {F : def_pairing}
  {P : PairingImplementation F} {c : ℚ} {jP : ℕ} (fixed : C.FixedParameters B P c jP)

include fixed

example : 32 ≤ C.capacityFloor := fixed.1

example : 16 ≤ C.scale.securityExponent := fixed.2.1

example (v : ℕ) (h : C.capacityFloor ≤ v) :
    SPRG.logLength (v ^ constructionExponent B c) ^ C.tapeExponent ≤ v :=
  (fixed.2.2.1 v h).1

example (v : ℕ) (h : C.capacityFloor ≤ v) :
    v * SPRG.tapeLength (v ^ constructionExponent B c) C.tapeExponent ≤
      SPRG.outputLength (v ^ constructionExponent B c) B.stretch :=
  (fixed.2.2.1 v h).2

example :
    let b := stretchDenominator B
    let j := powerDenominator c
    let k := depthCount B
    let E := 2 + C.publicWorkExponent + 8 * j * (b + 1)
    C.functionRootDegree = max (16 * (1 + j) * (1 + b) * (1 + k))
      (Nat.ceil (4 * (E : ℝ) / feGamma B)) := fixed.2.2.2.1

example : 2 ^ (2 * stretchDenominator B + 6) ≤ C.publicWorkCoefficient := fixed.2.2.2.2.1

example :
    C.scale.succinctExponent =
      feAbsorptionExponent (feWorkExponent B c C.publicWorkExponent) C.publicWorkCoefficient
        (feCapacityEnvelope B c C.capacityFloor) + 3 :=
  fixed.2.2.2.2.2.1

example : 0 < C.compression := fixed.2.2.2.2.2.2.1

example : (C.compression : ℝ) < B.stretch / (1 + B.stretch) := fixed.2.2.2.2.2.2.2.1

example : B.costExponent ≤ C.tapeExponent := fixed.2.2.2.2.2.2.2.2.1

example : Statements.CompilerResources C.scale (succinctnessSaving B) C.fe C.generator :=
  fixed.2.2.2.2.2.2.2.2.2.1

example : FEUniform C.fe := fixed.2.2.2.2.2.2.2.2.2.2.1

example : GenUniform C.generator := fixed.2.2.2.2.2.2.2.2.2.2.2.1

example : RealizesGenerator B C.tapeExponent C.compression C.generator :=
  fixed.2.2.2.2.2.2.2.2.2.2.2.2.1

variable (s : PublicShape) (security : 0 < s.security) (outputs : 0 < s.outputs) (active : 2 ≤ s.inputs)
include security outputs active

-- Every shape-level clause has its own projection, including the two generator bounds.
example :
    C.width s ^ 5 ≤ C.generatorCopies s ∧
    2 * (C.dimensions s).d ≤ SPRG.outputLength (C.generatorNativeLength s) B.stretch ∧
    (∀ m ∈ C.nativeLengths s B c, C.width s ^ (5 * constructionExponent B c) ≤ m) ∧
    (∀ κ ∈ C.groupParameters s P B c jP, C.width s ^ (64 * jP) ≤ κ) ∧
    C.computationalLoss s B c ≤ 2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s) ∧
    C.generatorComparisons s ≤ compilerHybridLoss s.inputs * C.statisticsMajorant.eval (C.width s) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, shapes⟩ := fixed
  obtain ⟨generator, _, native, groups, loss, statistics⟩ := shapes s security outputs active
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_reducible exact generator.1
  · with_reducible exact generator.2
  · with_reducible exact native
  · with_reducible exact groups
  · with_reducible exact loss
  · with_reducible exact statistics

-- Project each tier bound and each of the five fixed fields.
example (i : ℕ) (tier : i ∈ Finset.Icc 2 s.inputs) :
    let y := C.innerY s B c i
    let M := C.matrixWidth s B c i
    let W := C.groupW s B c i
    let shares := y ^ 5
    let address := 2 * Nat.log2 M
    let tracks := 1 + 4 * address
    let field := P.upperOrderCoefficient * C.groupParameter s P B c jP i + 2 * W ^ 4
    let label := 2 * field + 1
    let scalars := tracks * (65 * label + 1)
    let formulas := scalars * OpenPower.openedWidth field W shares
    let wires := tracks * (4 * field + 1)
    let raw := scalars * OpenPower.maskWidth field W
    let graph := 2 * OpenPower.formulaSizeBound field W shares
    let entries := (graph - 1) * graph
    let positions := entries * (1 + ((1 + address) * wires + raw))
    let triples := shares ^ 3 - (shares - 1) ^ 3
    let edges := 2 * positions * triples - 1
    let templates := formulas * entries * positions * (shares ^ 3 + shares * triples)
    C.publicChoices s i ≠ [] ∧
    M ≤ SPRG.outputLength (C.outputNativeLength s B c i) B.stretch ∧
    (∀ X ∈ C.publicChoices s i,
      X.levels.length = depthCount B ∧
      X.levels.head?.map LevelCounts.keyColumns = some ((templates + scalars) * M ^ 2) ∧
      X.padWidth = 6 * 32 * label ∧
      X.aggregateColumns = scalars ∧
      X.outputTypes = wires + raw + formulas * (graph ^ 2 + entries * edges)) ∧
    C.feComparisons s B c i + 1 + C.fieldCharge s B c i ≤ C.statisticsMajorant.eval (C.width s) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, shapes⟩ := fixed
  obtain ⟨_, tiers, _, _, _, _⟩ := shapes s security outputs active
  obtain ⟨nonempty, nativeFit, records, charge⟩ := tiers i tier
  refine ⟨?_, ?_, ?_, ?_⟩
  · with_reducible exact nonempty
  · with_reducible exact nativeFit
  · intro X member
    have counts := records X member
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · with_reducible exact counts.1
    · with_reducible exact counts.2.1
    · with_reducible exact counts.2.2.1
    · with_reducible exact counts.2.2.2.1
    · with_reducible exact counts.2.2.2.2
  · with_reducible exact charge

end FixedParameterProjections

end Obfuscation.Theorem

end
