module

public import Obfuscation.Defs.FE1.PublicChoices
public import Obfuscation.Lib.FE1.FixedParameterCounts
import Obfuscation.Proofs.lem_capacity
import Obfuscation.Proofs.lem_dims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Outside Lean: Mathlib.Data.Nat.Log (`Nat.le_pow_clog`),
Mathlib.Algebra.Order.Floor.Semiring (`Nat.lt_floor_add_one`),
Mathlib.Algebra.Order.Floor.Defs (`Nat.lt_ceil`),
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_pos_of_pos`), and
Mathlib.Data.Finset.Image (`Finset.mem_image`),
Mathlib.Data.Finset.Insert (`Finset.mem_insert`),
Mathlib.Data.Finset.Dedup (`Finset.mem_toList`), and
Mathlib.Data.Fintype.Defs (`Finset.mem_univ`).

Checks the capacity floor, the FE tier dimensions and records, and the
lower bounds on native lengths and group parameters in Theorem 1.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainProof

open FE1

/-- The scale at every compiler shape is at least 32. -/
theorem width_ge (C : MainConstruction) (s : PublicShape) : 32 ≤ C.width s := by
  change 32 ≤ C.scale.width s.security s.inputs s.size s.outputs
  unfold CompilerScale.width
  omega

/-- The exponent of the FE scale allows the common capacity floor. -/
theorem exists_capacityFloor (B : SPRG.Family) (c : ℚ) (e : ℕ)
    (stretchPos : 0 < B.stretch) :
    ∃ Y₀ ≥ 32, ∀ v ≥ Y₀,
      SPRG.logLength (v ^ constructionExponent B c) ^ e ≤ v ∧
      v * SPRG.tapeLength (v ^ constructionExponent B c) e ≤
        SPRG.outputLength (v ^ constructionExponent B c) B.stretch := by
  have hb : 1 / B.stretch < (Theorem.stretchDenominator B : ℝ) := by
    unfold Theorem.stretchDenominator
    push_cast
    linarith only [Nat.lt_floor_add_one (1 / B.stretch)]
  have hbStretch : 1 ≤ (Theorem.stretchDenominator B : ℝ) * B.stretch :=
    ((div_lt_iff₀ stretchPos).mp hb).le
  have hj : (1 : ℝ) ≤ Theorem.powerDenominator c := by
    exact_mod_cast (show 1 ≤ Theorem.powerDenominator c by
      unfold Theorem.powerDenominator
      omega)
  have hPower : 2 < (constructionExponent B c : ℝ) * B.stretch := calc
    (2 : ℝ) < 4 * 1 * 1 := by norm_num
    _ ≤ 4 * (Theorem.powerDenominator c : ℝ) *
        ((Theorem.stretchDenominator B : ℝ) * B.stretch) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hbStretch (by norm_num) (by positivity)
    _ = _ := by rw [constructionExponent]; push_cast; ring
  obtain ⟨⟨b, hb5, hbE, hbBound⟩, hCapacity⟩ :=
    lem_capacity (constructionExponent B c) e B.stretch hPower
  refine ⟨2 ^ b, ?_, hCapacity b hb5 hbE hbBound⟩
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb5

/-- Integer enlargement of the public-work coefficient preserves the required lower bound. -/
theorem coefficientFactor_le_enlarged (B : SPRG.Family) {coefficient : ℝ}
    (positive : 0 < coefficient) :
    feCoefficientFactor B ≤ feEnlargedCoefficient B coefficient := by
  unfold feEnlargedCoefficient
  exact Nat.le_mul_of_pos_right _ (Nat.lt_ceil.mpr (by simpa using positive))

private theorem width_pow_le_innerY (C : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) (i : ℕ) (securityPower : 16 ≤ C.scale.securityExponent) :
    C.width s ^ 16 ≤ C.innerY s B c i := by
  have hw := width_ge C s
  have hMu : C.width s ^ 16 ≤ (C.dimensions s).mu :=
    Nat.pow_le_pow_right (by omega) securityPower
  unfold MainConstruction.innerY nextPowerOfTwo
  exact hMu.trans ((show (C.dimensions s).mu ≤ _ by omega).trans (Nat.le_pow_clog (by decide) _))

private theorem width_pow_le_outputNativeLength (C : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) (i : ℕ) (securityPower : 16 ≤ C.scale.securityExponent) :
    C.width s ^ (5 * constructionExponent B c) ≤ C.outputNativeLength s B c i := by
  let A := constructionExponent B c
  have hw := width_ge C s
  have hBase : C.innerY s B c i ^ (4 * Theorem.powerDenominator c) ≤ C.outputBase s B c i := by
    unfold MainConstruction.outputBase nextPowerOfTwo
    exact (le_max_left _ _).trans (Nat.le_pow_clog (by decide) _)
  calc
    C.width s ^ (5 * A) ≤ C.width s ^ (16 * A) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (C.width s ^ 16) ^ A := pow_mul _ _ _
    _ ≤ C.innerY s B c i ^ A :=
      Nat.pow_le_pow_left (width_pow_le_innerY C s B c i securityPower) _
    _ ≤ C.outputNativeLength s B c i := by
      unfold A constructionExponent MainConstruction.outputNativeLength
      rw [pow_mul]
      exact Nat.pow_le_pow_left hBase _

/-- Every native length fits the lower bound once the compiler seed has the generator bound. -/
theorem nativeLengths_bound (C : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) (securityPower : 16 ≤ C.scale.securityExponent)
    (inputGe : 2 ≤ s.inputs)
    (generatorNative : C.width s ^ (5 * constructionExponent B c) ≤ C.generatorNativeLength s) :
    ∀ m ∈ C.nativeLengths s B c, C.width s ^ (5 * constructionExponent B c) ≤ m := by
  intro m hm
  rw [MainConstruction.nativeLengths, ite_eq_left inputGe, Finset.mem_insert] at hm
  rcases hm with rfl | hm
  · exact generatorNative
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact width_pow_le_outputNativeLength C s B c i securityPower

/-- The pairing parameter of each compiler tier dominates the required power of the width. -/
theorem groupParameters_bound (C : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) {F : def_pairing} (P : PairingImplementation F) (jP : ℕ)
    (pairingValid : P.Valid) (securityPower : 16 ≤ C.scale.securityExponent) :
    ∀ κ ∈ C.groupParameters s P B c jP, C.width s ^ (64 * jP) ≤ κ := by
  intro κ hκ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hκ
  have hGroupW : C.width s ^ 16 ≤ C.groupW s B c i :=
    (width_pow_le_innerY C s B c i securityPower).trans (Nat.le_add_right _ _)
  have initialPos : 0 < Instance.groupInitial P jP := by
    have hLower : (0 : ℝ) < (P.lowerOrderCoefficient : ℝ) := Rat.cast_pos.mpr pairingValid.1
    have hPow : (0 : ℝ) < (2 / (P.lowerOrderCoefficient : ℝ)) ^
        ((jP : ℝ) / ((jP : ℝ) - 1)) := Real.rpow_pos_of_pos (by positivity) _
    exact (Nat.lt_ceil.mpr (by simpa using hPow)).trans_le (le_max_right _ _)
  calc
    C.width s ^ (64 * jP) = (C.width s ^ 16) ^ (4 * jP) := by
      rw [← pow_mul, show 64 * jP = 16 * (4 * jP) by omega]
    _ ≤ C.groupW s B c i ^ (4 * jP) := Nat.pow_le_pow_left hGroupW _
    _ ≤ C.groupParameter s P B c jP i := Nat.le_mul_of_pos_left _ initialPos

private theorem choices_ne_nil (S : Configuration) (I : Instance) (levelsPos : 0 < S.levels)
    (fit : S.matrixSide I ≤ SPRG.outputLength (S.nativeLength I) S.generator.stretch) :
    S.publicChoices I levelsPos ≠ [] := by
  let tape : def_bits (S.indexTapeWidth I) := fun _ => false
  let wirings : S.CompiledWirings I := fun share =>
    (S.nativeGenerator I).tapeWiring S.generator.arity S.constants.tapeExponent
      (S.indicesFromTape I tape share) fit
  have hWiring : S.wiringsFromIndexTape I tape = some wirings := by
    unfold Configuration.wiringsFromIndexTape Configuration.wiringsFromIndices
    rw [dite_eq_left fit]
  let plan := publicPlan S I (S.rows I wirings) levelsPos
  have hMem : plan ∈ S.publicPlans I levelsPos := by
    apply List.mem_filterMap.mpr
    refine ⟨tape, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    rw [hWiring]
    rfl
  have hCount : plan.toFECounts ∈ S.publicChoices I levelsPos := List.mem_map.mpr ⟨plan, hMem, rfl⟩
  intro empty
  simp only [empty, List.not_mem_nil] at hCount

private theorem plan_record_fields {S : Configuration} {I : Instance} (levelsPos : 0 < S.levels)
    (plan : PublicPlan S I) :
    plan.toFECounts.levels.length = S.levels ∧
    plan.toFECounts.levels.head?.map LevelCounts.keyColumns = some (S.rootColumns I) ∧
    plan.toFECounts.padWidth = ExpGarbling.wB (S.scalarTapeWidth I) ∧
    plan.toFECounts.aggregateColumns = ExpGarbling.AM (S.gridLog I) (S.scalarTapeWidth I) ∧
    plan.toFECounts.outputTypes = S.matrixTypes I := by
  refine ⟨by simp [PublicPlan.toFECounts, LengthChoice.toFECounts], ?_, rfl, rfl, rfl⟩
  simp [PublicPlan.toFECounts, LengthChoice.toFECounts, InstructionList.lengthChoice,
    InstructionList.keyColumnCount, List.head?_eq_getElem?, List.finRange, levelsPos]

/-- Assemble fixed parameters from the resource, generator, record and polynomial bounds. -/
theorem fixedParameters_of_bounds (C : MainConstruction) (B : SPRG.Family) {F : def_pairing}
    (P : PairingImplementation F) (c : ℚ) (jP : ℕ)
    (generatorValid : B.Valid) (pairingValid : P.Valid)
    (capacity : 32 ≤ C.capacityFloor) (securityPower : 16 ≤ C.scale.securityExponent)
    (tapeCapacity : ∀ v ≥ C.capacityFloor,
      SPRG.logLength (v ^ constructionExponent B c) ^ C.tapeExponent ≤ v ∧
      v * SPRG.tapeLength (v ^ constructionExponent B c) C.tapeExponent ≤
        SPRG.outputLength (v ^ constructionExponent B c) B.stretch)
    (root : C.functionRootDegree = feRootDegree B c C.publicWorkExponent)
    (coefficient : feCoefficientFactor B ≤ C.publicWorkCoefficient)
    (exponent : C.scale.succinctExponent =
      feAbsorptionExponent (feWorkExponent B c C.publicWorkExponent) C.publicWorkCoefficient
        (feCapacityEnvelope B c C.capacityFloor) + 3)
    (compressionPos : 0 < C.compression) (compressionUpper :
      (C.compression : ℝ) < B.stretch / (1 + B.stretch))
    (tapePower : B.costExponent ≤ C.tapeExponent)
    (resources : Statements.CompilerResources C.scale (succinctnessSaving B) C.fe C.generator)
    (feUniform : FEUniform C.fe) (genUniform : GenUniform C.generator)
    (realizes : RealizesGenerator B C.tapeExponent C.compression C.generator)
    (generatorBounds : ∀ s : PublicShape,
      C.width s ^ 5 ≤ C.generatorCopies s ∧
      2 * (C.dimensions s).d ≤ SPRG.outputLength (C.generatorNativeLength s) B.stretch ∧
      C.width s ^ (5 * constructionExponent B c) ≤ C.generatorNativeLength s)
    (tierValid : ∀ (s : PublicShape) (i : ℕ),
      (Instance.ofCompiler (C.dimensions s) i).Valid B c (Constants.ofMain C))
    (choices : let S : Configuration := ⟨B, F, P, c, jP, Constants.ofMain C⟩
      let levelsPos : 0 < S.levels := Nat.mul_pos (by decide) generatorValid.1
      ∀ (s : PublicShape) (i : ℕ), C.publicChoices s i =
        S.publicChoices (Instance.ofCompiler (C.dimensions s) i) levelsPos)
    (tierStat : ∀ s i, i ∈ Finset.Icc 2 s.inputs →
      C.feComparisons s B c i + 1 + C.fieldCharge s B c i ≤ C.statisticsMajorant.eval (C.width s))
    (loss : ∀ s, C.computationalLoss s B c ≤
      2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s))
    (generatorStat : ∀ s, C.generatorComparisons s ≤
      compilerHybridLoss s.inputs * C.statisticsMajorant.eval (C.width s)) :
    C.FixedParameters B P c jP := by
  refine ⟨capacity, securityPower, tapeCapacity, root, coefficient, exponent,
    compressionPos, compressionUpper, tapePower, resources, feUniform, genUniform, realizes, ?_⟩
  intro s _ _ inputGe
  obtain ⟨copies, genOut, genLength⟩ := generatorBounds s
  refine ⟨⟨copies, genOut⟩, ?_, nativeLengths_bound C s B c securityPower inputGe genLength,
    groupParameters_bound C s B c P jP pairingValid securityPower, loss s, generatorStat s⟩
  intro i tier
  dsimp only
  let S : Configuration := ⟨B, F, P, c, jP, Constants.ofMain C⟩
  let I := Instance.ofCompiler (C.dimensions s) i
  let levelsPos : 0 < S.levels := Nat.mul_pos (by decide) generatorValid.1
  obtain ⟨_, _, _, _, fit, _, _⟩ := lem_dims B c (Constants.ofMain C) I (tierValid s i)
  have planFit : S.matrixSide I ≤ SPRG.outputLength (S.nativeLength I) B.stretch := by
    change Routing.M (I.gridLog B c (Constants.ofMain C)) ≤ _
    rw [I.routingWidth_eq]
    exact fit
  refine ⟨?_, fit, ?_, tierStat s i tier⟩
  · rw [choices s i]
    exact choices_ne_nil S I levelsPos planFit
  · intro X record
    rw [choices s i] at record
    obtain ⟨plan, _, rfl⟩ := List.mem_map.mp record
    obtain ⟨depth, columns, pad, aggregate, types⟩ := plan_record_fields levelsPos plan
    obtain ⟨depthEq, _, _, _, _, _, aggregateEq, padEq, _, _, _, _, _, _, typesEq, columnsEq⟩ :=
      compiler_fixed_parameter_counts C s B c P jP i
    exact ⟨depth.trans depthEq, columns.trans (congrArg some columnsEq), pad.trans padEq,
      aggregate.trans aggregateEq, types.trans typesEq⟩

end Obfuscation.Theorem.MainProof

end
