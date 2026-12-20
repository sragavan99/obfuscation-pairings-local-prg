module

public import Obfuscation.Defs.Theorem.SparseLPNInstance
public import Obfuscation.Defs.Theorem.LocalPRGInstance
import Obfuscation.Lib.SPRG.LocalPRGUniform
import CslibFrontier.Probability.PMF.Uniform

/-!
Value and boundary checks for Theorem 1's overheads and gap, the exact-doubling
generator, the LFN and local PRG instances, and the regime conclusions.

Outside Lean: cslib's `Circuit.wiring`, `Circuit.code` and `Circuit.length_code_fst`.
cslib-frontier supplies `CslibFrontier.Crypto.Computational.GeneratorXor` (`GeneratorXor.generate`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_apply`) and multitape
`ComputableInPolyTime` closures (`id'`, `const`, `cons'`, `comp`, `of_enc_eq`,
`bitsReplicate`, `unary_to_binary`, `unary_mul'`). Mathlib supplies `PMF.map_id`,
`PMF.pure_map`, `PMF.pure_apply_of_ne`, `Real.rpow_natCast`, `Real.coe_toNNReal`,
`Real.logb_one`, `Nat.floor_natCast`, `Finset.Icc_self`, `Finset.sup_singleton` and natural
polynomial evaluation.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

private def fairIndex : def_algo 0 1 :=
  ⟨1, .wiring Boolean.signature (fun _ => 0)⟩

private def emptyIndex : def_algo 0 0 :=
  ⟨0, .wiring Boolean.signature Fin.elim0⟩

private theorem literal_size {m w : ℕ} (word : def_bits w) :
    circuitSize (Compiler.literal (n := m) word) = m + 3 * w := by
  have hIncidences (xs : List Bool) (r : ℕ) :
      (xs.map fun b => (Boolean.Op.const b, ([] : List ℕ))).foldl (fun c g => c + g.2.length) r = r := by
    induction xs generalizing r <;> simp [*]
  have gates : (Compiler.literal (n := m) word).size = w := by
    rw [← Circuit.length_code_fst, Compiler.literal_code]
    simp [Compiler.literalCode]
  unfold circuitSize
  rw [gates, Compiler.literal_code]
  simp only [Compiler.literalCode, hIncidences]
  omega

private def zeroBit : def_bits 1 := fun _ => false

private def oneBit : def_bits 1 := fun _ => true

private def block (stretch : ℝ) : SPRG.Family where
  arity := 1
  stretch := stretch
  costExponent := 3
  atLength n := {
    indexWidth := 1
    idSampler := fairIndex
    wire := fun _ _ =>
      if hn : 0 < n then ⟨1, fun _ => ⟨0, hn⟩, fun _ => false⟩
      else ⟨0, Fin.elim0, fun _ => false⟩
    evaluate := fun _ _ _ => false
    publicCapacity := 0
    publicString := fun _ => []
    seedSampler := SPRG.copySeed n
  }

private theorem squareStretch (n : ℕ) : SPRG.outputLength n 1 = n ^ 2 := by
  rw [SPRG.outputLength, show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]

private theorem noStretch (n : ℕ) : SPRG.outputLength n 0 = n := by
  simp [SPRG.outputLength]

private def sampleStep (b : Bool) : GenFamily :=
  fun _ => def_gen.unindexed (Compiler.literal (fun _ => b))

private theorem sampleStep_eval (b : Bool) (k : ℕ) (input : def_bits (0 + k)) :
    evalCircuit (sampleStep b k).step input = fun _ => b := by
  simp [sampleStep, def_gen.unindexed, Circuit.eval_mapInputs]

private def construction (fe : FEFamily) : MainConstruction where
  scale := ⟨16, 1, 0, 0, 0, 0, 0⟩
  capacityFloor := 31
  functionRootDegree := 1
  publicWorkExponent := 0
  publicWorkCoefficient := 0
  compression := 0
  tapeExponent := 0
  fe := fe
  generator := sampleStep false
  publicChoices := fun _ _ => []
  feOverhead := Polynomial.C 3
  generatorOverhead := Polynomial.C 5
  lossMajorant := Polynomial.C 7
  statisticsMajorant := Polynomial.C 0

/-- The one-input branch has neither an FE PRG length nor the outer generator length. -/
example (C : MainConstruction) (B : SPRG.Family) (c : ℚ) :
    C.generatorNativeLength ⟨7, 1, 20, 1⟩ ∉ C.nativeLengths ⟨7, 1, 20, 1⟩ B c := by
  simp [MainConstruction.nativeLengths]

/-- The two-input branch has the output-matrix length of its only FE level and the
generator's native length. -/
example (C : MainConstruction) (B : SPRG.Family) (c : ℚ) :
    let s : PublicShape := ⟨7, 2, 20, 1⟩
    C.nativeLengths s B c =
      {C.generatorNativeLength s, C.outputNativeLength s B c 2} := by
  simp [MainConstruction.nativeLengths]

/-- The descent exponents use the recurrence, including its subtraction at the bottom step. -/
example : descentWeights 3 3 = [24448, 384, 9] := by decide

/-- The paper's d = 5 example has k = 30 and the total of the descent weights. -/
example :
    let k := depthCount { block 1 with arity := 5 }
    k = 30 ∧ (descentWeights k k).sum =
      1107143798062496000062617000812183258081414202755120844224652544531 := by decide

-- The generator reserve affects only the PRG cap.
example (fe : FEFamily) (w : ℕ) :
    let C := construction fe
    C.pairingOverhead.eval w = w ^ C.scale.reductionExponent + 3 ∧
    C.prgOverhead.eval w = C.pairingOverhead.eval w + 5 ∧
    C.pairingOverhead.eval w < C.prgOverhead.eval w := by
  simp [MainConstruction.prgOverhead, MainConstruction.pairingOverhead, construction]

-- Zero copies leave mass one; one copy removes all bad mass at θ=1.
example : MainConstruction.badMass 1 0 = 1 ∧ MainConstruction.badMass 1 1 = 0 ∧
    MainConstruction.badMass (⟨1 / 2, by norm_num⟩ : unitInterval) 2 = 1 / 4 := by
  refine ⟨by simp [MainConstruction.badMass], by simp [MainConstruction.badMass], ?_⟩
  apply NNReal.eq
  norm_num [MainConstruction.badMass, Real.coe_toNNReal]

-- The statistical coefficients vanish for one input. For two inputs, full mass
-- leaves the field term multiplied by the exact four FE comparisons.
example (fe : FEFamily) :
    let C := construction fe
    let s₁ : PublicShape := ⟨1, 1, 10, 1⟩
    let s₂ : PublicShape := ⟨1, 2, 10, 1⟩
    C.statistics s₁ (block 1) 1 1 = 0 ∧
    C.statistics s₂ (block 1) 1 1 =
      128 * (2 : ℝ≥0) ^ (-(2 * (C.groupW s₂ (block 1) 1 2 : ℝ) ^ (4 : ℕ))) ∧
    C.statistics s₂ (block 1) 1 0 = 4 + C.statistics s₂ (block 1) 1 1 + C.generatorComparisons s₂ ∧
    C.gap s₂ (block 1) 1 1 (1 / 4) (1 / 2) = 84 + C.statistics s₂ (block 1) 1 1 := by
  dsimp only
  have hWidth : 0 < (construction fe).width ⟨1, 2, 10, 1⟩ := by
    change 0 < (150 : ℕ)
    decide
  have hY : 0 < (construction fe).innerY ⟨1, 2, 10, 1⟩ (block 1) 1 2 :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  have hBad (n : ℕ) (hn : 0 < n) : MainConstruction.badMass 1 (n ^ 5) = 0 := by
    simp [MainConstruction.badMass, hn.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MainConstruction.statistics, MainConstruction.generatorComparisons, compilerFECount,
      compilerTreeCount]
  · simp only [MainConstruction.statistics, compilerFECount, Finset.Icc_self,
      Finset.sup_singleton, hBad _ hWidth, mul_zero, add_zero]
    rw [MainConstruction.feStatistics, hBad _ hY]
    norm_num [MainConstruction.fieldCharge, MainConstruction.feComparisons, construction]
    ring
  · simp only [MainConstruction.statistics, compilerFECount, Finset.Icc_self,
      Finset.sup_singleton, hBad _ hWidth, mul_zero, add_zero, MainConstruction.feStatistics, hBad _ hY]
    simp [MainConstruction.badMass]
    ring
  · norm_num [MainConstruction.gap, construction]

-- The shape test in SecureFrom promises zero for one input without any hardness premise.
example (C : MainConstruction) (B : SPRG.Family) {F : def_pairing} (P : PairingImplementation F)
    (source : ℕ → ℕ → ℝ≥0 → Prop) (h : C.SecureFrom B P 1 6 1 source 1) (t : ℕ) :
    IOSecure (C.obfuscator 1 10 1 1) t 0 :=
  (h ⟨1, 1, 10, 1⟩ (by decide) (by decide)).1 t (by decide)

-- A capacity floor of 31 fails FixedParameters regardless of the FE implementation.
example (fe : FEFamily) {F : def_pairing} (P : PairingImplementation F) :
    ¬ (construction fe).FixedParameters (block 1) P 1 6 := fun h =>
  (by decide : ¬ 32 ≤ (31 : ℕ)) h.1

/-- The compiler's common FE exponent is three above the paper's A_*. -/
example (C : MainConstruction) (B : SPRG.Family) {F : def_pairing}
    (P : PairingImplementation F) (c : ℚ) (jP : ℕ) (h : C.FixedParameters B P c jP) :
    let b := stretchDenominator B
    let j := powerDenominator c
    let EStar := 2 + C.publicWorkExponent + 8 * j * (b + 1)
    let Q₀ := 2 * (C.capacityFloor + 36 + 6 * B.arity + j + b)
    C.scale.succinctExponent = 5 + EStar + Nat.clog 2 (2 + C.publicWorkCoefficient * Q₀ ^ EStar) := by
  have exponent := h.2.2.2.2.2.1
  dsimp only
  simp only [feAbsorptionExponent, feWorkExponent, feCapacityEnvelope, depthCount] at exponent
  omega

private def xorToy : SPRG.AtLength 2 4 where
  indexWidth := 1
  idSampler := fairIndex
  wire := fun I j => ⟨1, fun _ => ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩, fun x => I 0 && x 0⟩
  evaluate := fun I seed j => I 0 && seed ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
  publicCapacity := 0
  publicString := fun _ => []
  seedSampler := SPRG.copySeed 2

-- The second index suppresses its tape. Moving the true tape bit to that
-- component changes the first output, including when the two prefix sizes agree.
example : xorPrefix (h := 2) (q := 2) (length := 2) xorToy (by decide) (by decide)
      (fun i _ => i.val == 0) (fun j => j.val == 0) 0 = true ∧
    xorPrefix (h := 2) (q := 2) (length := 2) xorToy (by decide) (by decide)
      (fun i _ => i.val == 0) (fun j => j.val == 2) 0 = false := by decide

private theorem nativeZeroCompression (k : ℕ) : generatorNativeSeed 0 k = k := by
  simp [generatorNativeSeed]

example : generatorIsActive (block 1) 0 0 2 ∧ ¬ generatorIsActive (block 0) 0 0 2 := by
  rw [generatorIsActive, generatorIsActive, nativeZeroCompression]
  change (_ ∧ 4 ≤ SPRG.outputLength 2 1) ∧ ¬ (_ ∧ 4 ≤ SPRG.outputLength 2 0)
  rw [squareStretch, noStretch]
  norm_num [generatorTapeCount, nativeZeroCompression, SPRG.tapeLength]

private theorem inactiveBlock (k : ℕ) (hk : 2 ≤ k) : ¬ generatorIsActive (block 0) 0 0 k := by
  intro active
  have h := active.2
  rw [nativeZeroCompression] at h
  change 2 * k ≤ SPRG.outputLength k 0 at h
  rw [noStretch] at h
  omega

-- Zero output implements the inactive branch at all k. The same zero-width
-- wiring is rejected by the active branch at k=2, which has a compiled bundle.
example : RealizesGenerator (block 0) 0 0 (sampleStep false) ∧
    ¬ RealizesGenerator (block 1) 0 0 (sampleStep false) := by
  constructor
  · intro k hk
    have hInactive := inactiveBlock k hk
    exact ⟨fun active => (hInactive active).elim, fun _ => ⟨rfl, rfl, sampleStep_eval false k⟩⟩
  · intro h
    have active : generatorIsActive (block 1) 0 0 2 := by
      unfold generatorIsActive
      rw [nativeZeroCompression]
      change 0 < generatorTapeCount 0 0 2 ∧ 4 ≤ SPRG.outputLength 2 1
      rw [squareStretch]
      norm_num [generatorTapeCount, nativeZeroCompression, SPRG.tapeLength]
    obtain ⟨hWidth, _, _, _⟩ := (h 2 (by decide)).1 active
    change generatorTapeCount 0 0 2 * SPRG.tapeWiringLength (generatorNativeSeed 0 2) 1 0 4 = 0 at hWidth
    rw [nativeZeroCompression] at hWidth
    norm_num [generatorTapeCount, nativeZeroCompression, SPRG.tapeLength] at hWidth
    exact (by decide : SPRG.tapeWiringLength 2 1 0 4 ≠ 0) hWidth

/-- The predecessor of the first admissible length is below the activity threshold. -/
example : lfnActivityOnset 14 - 1 < lfnActivityOnset 14 ∧
    lfnScaleBase 14 (lfnActivityOnset 14 - 1) = 2 ^ 30 ∧
    lfnScaleBase 14 (lfnActivityOnset 14) = 2 ^ 31 := by
  have exponent : (2 * 14 + 3) * (14 + 1) = (230 + 235 : ℕ) := by decide
  have onset : lfnActivityOnset 14 = 2 ^ 230 * 2 ^ 235 :=
    (congrArg (fun e : ℕ => (2 : ℕ) ^ e) exponent).trans (pow_add 2 230 235)
  rw [onset]
  decide

/-- The lower bound one half for the domination mass really requires an onset. -/
example : rowDominationMass 1 2 = (1 : ℝ) / 4 ∧ rowDominationMass 1 2 < (1 : ℝ) / 2 := by
  norm_num [rowDominationMass]

private def sampler : LFNSamplerFamily 1 1 :=
  fun _ _ => ⟨0, Compiler.literal (fun _ => false)⟩

private def reduction : LFNReduction 0 sampler where
  block := block 1
  indexCompiler := fun _ _ => Compiler.literal zeroBit
  overheadMajorant := Polynomial.C 136

private theorem reduction_active : lfnActivityOnset 0 ≤ 8 := by decide

-- This arithmetic fixture has source width two and output width sixty-four.
-- The overhead includes both widths and the five units of circuit size of the index circuit.
example : reduction.overhead 8 reduction_active = 136 ∧
    reduction.overhead 8 reduction_active ≠ 135 := by
  have hM : lfnStretch (lfnDimension 0 8) 1 = 1 := by simp [lfnStretch, lfnDimension]
  simp only [LFNReduction.overhead, reduction]
  change localDescLength (lfnDimension 0 8) (lfnStretch (lfnDimension 0 8) 1) 1 + 3 +
    localDescLength (lfnDimension 0 8) (lfnStretch (lfnDimension 0 8) 1) 1 +
    lfnStretch (lfnDimension 0 8) 1 + 2 * SPRG.outputLength 8 1 = 136 ∧
    localDescLength (lfnDimension 0 8) (lfnStretch (lfnDimension 0 8) 1) 1 + 3 +
    localDescLength (lfnDimension 0 8) (lfnStretch (lfnDimension 0 8) 1) 1 +
    lfnStretch (lfnDimension 0 8) 1 + 2 * SPRG.outputLength 8 1 ≠ 135
  rw [hM, squareStretch]
  decide

private theorem halfLaw (I : def_bits 1) :
    ((reduction.block.atLength 8).indexLaw I).toReal = 1 / 2 := by
  change ((uniformBits 1).map (fairIndex.run Fin.elim0) I).toReal = _
  have hRun : fairIndex.run Fin.elim0 = id := by
    funext tape j
    rw [Subsingleton.elim j 0]
    rfl
  rw [hRun]
  change ((uniformBits 1).map (id : def_bits 1 → def_bits 1) I).toReal = _
  rw [PMF.map_id]
  norm_num [uniformBits, Probability.PMF.uniformOfFintype_apply, Fintype.card_fun]

-- The point Good law maps to the zero index. At source mass 1/2 its density
-- is one there and zero on the other fair index. A constant weight fails.
example :
    let good : PMF (LocalDesc (lfnDimension 0 8) (lfnStretch (lfnDimension 0 8) 1) 1) :=
      PMF.pure (fun _ => false)
    let half : unitInterval := ⟨1 / 2, by norm_num⟩
    reduction.ProjectedWeight 8 reduction_active half good (fun (I : def_bits 1) => if I 0 then 0 else 1) ∧
      ¬ reduction.ProjectedWeight 8 reduction_active half good (fun _ => 1) := by
  dsimp only
  have hDensity (I : def_bits 1) :
      ((PMF.pure (fun _ => false)).map (evalCircuit (reduction.indexCompiler 8 reduction_active)) I).toReal =
        if I 0 then 0 else 1 := by
    rw [PMF.pure_map]
    change (PMF.pure (evalCircuit (Compiler.literal zeroBit) _) I).toReal = _
    rw [Compiler.eval_literal]
    cases hBit : I 0
    · have hI : I = zeroBit := funext fun j => (congrArg I (Subsingleton.elim j 0)).trans hBit
      simp [hI]
    · have hI : I = oneBit := funext fun j => (congrArg I (Subsingleton.elim j 0)).trans hBit
      have hne : oneBit ≠ zeroBit := fun h => Bool.noConfusion (congrFun h 0)
      simp [hI, PMF.pure_apply_of_ne _ _ hne]
  have hNonzero (I : def_bits 1) : (reduction.block.atLength 8).indexLaw I ≠ 0 := by
    intro h
    have := halfLaw I
    rw [h] at this
    norm_num at this
  constructor
  · intro I
    change def_bits 1 at I
    rw [ite_eq_right (hNonzero I), hDensity, halfLaw]
    cases hBit : I 0 <;> norm_num [hBit]
  · intro h
    have hOne := h oneBit
    rw [ite_eq_right (hNonzero oneBit), hDensity, halfLaw] at hOne
    norm_num [oneBit] at hOne

private def constantSource : LocalPRGFamily where
  indexWidth := fun _ => 0
  outputWidth := fun n => n ^ 2
  sampler := fun _ => emptyIndex
  evaluator := fun _ => Compiler.literal (fun _ => false)

private theorem constantSource_printer :
    ComputableInPolyTime constantSource.circuitWords encUnary encBits := by
  open ComputableInPolyTime in
  have hUnary : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := id'
  have hSquare : ComputableInPolyTime (fun n : ℕ => n ^ 2) encUnary encUnary :=
    by simpa only [pow_two] using (unary_mul' hUnary hUnary)
  have hWord := Compiler.computable_projectCodeWord.comp
    (Compiler.computable_literalCode (unary_to_binary.comp (id' (encIn := encUnary)))
      ((bitsReplicate false).comp hSquare))
  have hList := cons' (const (SPRG.samplerWord emptyIndex)) (cons' hWord (const ([] : List (List Bool))))
  refine hList.of_enc_eq ?_
  intro n
  simp [LocalPRGFamily.circuitWords, constantSource, circuitWord, Compiler.literal_code, List.ofFn_const]

private theorem constantSource_valid : constantSource.Valid 1 1 4 := by
  refine ⟨by decide, by norm_num, constantSource_printer, ?_⟩
  intro n _
  refine ⟨(squareStretch n).le, ?_, ?_, ?_⟩
  · have hSize : circuitSize emptyIndex.circuit = 0 := by decide
    exact hSize.le.trans (Nat.zero_le _)
  · change circuitSize (Compiler.literal (fun (_ : Fin (n ^ 2)) => false) (n := 0 + n)) ≤ _
    rw [literal_size, Nat.zero_add]
    nlinarith
  · intro I _ j
    refine ⟨∅, by simp, ?_⟩
    intro x y _
    simp [localPRGEval, constantSource]

private def directBlock : SPRG.Family :=
  SPRG.localPRGBlock constantSource 1 1 fun n _ => by simpa [constantSource] using (squareStretch n).le

private theorem directInstance : constantSource.DirectInstance 1 1 directBlock := by
  apply SPRG.localPRGBlock_direct constantSource_valid (by norm_num)
  · exact SPRG.localPRGBlock_idUniform constantSource_printer
  · exact SPRG.localPRGBlock_wireUniform constantSource_printer

private def noCoinsBlock : SPRG.Family :=
  { directBlock with atLength := fun n =>
      { directBlock.atLength n with seedSampler := ⟨0, Compiler.literal (fun _ => false)⟩ } }

-- The actual direct construction preserves the identity tape. Replacing the
-- sampler with a coinless constant sampler invalidates the direct instance at m=1.
example : constantSource.DirectInstance 1 1 directBlock ∧
    (directBlock.atLength 1).seedSampler.run
      ((directBlock.atLength 1).publicInput (headerIndex 1 Fin.elim0)) oneBit 0 = true ∧
    ¬ constantSource.DirectInstance 1 1 noCoinsBlock := by
  refine ⟨directInstance, by decide, ?_⟩
  intro h
  obtain ⟨hq, _⟩ := (h.2.2.2.2 1 (by decide)).2.2.2.1
  exact (by decide : (1 : ℕ) ≠ 0) hq

-- At the onset for degree one, the conclusion gives gap 2^(−onset).
-- The obfuscator is fixed by the premise, and each public cap has its own onset.
example (O : IOFamily) (h : MainPolyConclusion O) : ∃ onset : ℕ, 1 ≤ onset ∧
    IOSecurityAt O onset (onset + 1) ((2 : ℝ≥0) ^ (-(onset : ℝ))) := by
  obtain ⟨onset, hPos, hGap⟩ := h 1
  exact ⟨onset, hPos, by simpa [Obfuscation.Statements.subexponentialGap] using hGap onset le_rfl⟩

private def projectionWithUnusedConstant (b : Bool) : BoundedCircuit 5 2 1 :=
  ⟨⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .input 0⟩, by change 5 ≤ 5; exact le_rfl⟩

private def regimePair : IOPair 5 2 1 :=
  ⟨projectionWithUnusedConstant false, projectionWithUnusedConstant true, rfl, fun _ => rfl⟩

private theorem regimePair_distinct : regimePair.left ≠ regimePair.right := by
  apply ne_of_apply_ne (fun C : BoundedCircuit 5 2 1 => C.val.code.1)
  decide

private def regimeProjection (C : MainConstruction) (lambda : ℕ) :
    def_circuit (codeLength (C.obfuscator lambda 5 2 1).outSize 2 1) 1 :=
  Circuit.wiring Boolean.signature (fun _ => ⟨0, by unfold codeLength; omega⟩)

private theorem projection_width_bound {w lambda K : ℕ} (hw : 0 < w)
    (hWidth : w ≤ 2 * (lambda + 1)) (hBudget : 2 ^ (12 + 2 * K) ≤ lambda + 1) :
    codeLength (w ^ K) 2 1 + 2 ≤ (lambda + 1) ^ (2 * K + 1) := by
  let U := w ^ K
  have hU : 1 ≤ U := Nat.one_le_pow K w hw
  have hSquare : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U hU
  change codeLength U 2 1 + 2 ≤ (lambda + 1) ^ (2 * K + 1)
  calc
    _ ≤ 128 * (U + 4) ^ 2 + 2 := Nat.add_le_add_right (codeLength_polynomial U 2 1) 2
    _ ≤ 128 * (5 * U) ^ 2 + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) 2
    _ ≤ 2 ^ 12 * U ^ 2 := by
      rw [Nat.mul_pow]
      change 128 * (25 * U ^ 2) + 2 ≤ 4096 * U ^ 2
      omega
    _ = 2 ^ 12 * w ^ (2 * K) := by
      rw [Nat.mul_comm 2 K, pow_mul w]
    _ ≤ 2 ^ 12 * (2 * (lambda + 1)) ^ (2 * K) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWidth _)
    _ = 2 ^ (12 + 2 * K) * (lambda + 1) ^ (2 * K) := by
      rw [Nat.mul_pow, ← mul_assoc, ← pow_add]
    _ ≤ (lambda + 1) ^ (2 * K + 1) := by
      rw [pow_succ, mul_comm ((lambda + 1) ^ (2 * K))]
      exact Nat.mul_le_mul_right _ hBudget

private theorem projection_size {m : ℕ} (i : Fin m) :
    circuitSize (Circuit.wiring Boolean.signature (fun _ : Fin 1 => i)) = m + 2 := rfl

private theorem projection_compiler_cap (C : MainConstruction) (lambda : ℕ) :
    (C.obfuscator lambda 5 2 1).outSize = C.scale.width lambda 2 5 1 ^ C.scale.workExponent := rfl

private theorem shape_width_le (a : CompilerScale) (lambda : ℕ) (h : a.width 0 2 5 1 ≤ lambda) :
    a.width lambda 2 5 1 ≤ 2 * (lambda + 1) := by
  unfold CompilerScale.width at h ⊢
  omega

/-- At shape (5, 2, 1), the compiled output cap is a fixed power of the sum of λ
and a constant. The projection's full input width fits the budget past a width onset. -/
private theorem regimeProjection_fits (C : MainConstruction) :
    ∃ onset : ℕ, ∀ lambda ≥ onset,
      def_test ((lambda + 1) ^ (2 * C.scale.workExponent + 1)) (regimeProjection C lambda) := by
  let a := C.scale
  let K := a.workExponent
  let offset := a.width 0 2 5 1
  let budget := 2 ^ (12 + 2 * K)
  refine ⟨max offset budget, ?_⟩
  intro lambda hOnset
  have hOffset : offset ≤ lambda := (le_max_left offset budget).trans hOnset
  have hBudget : budget ≤ lambda + 1 :=
    ((le_max_right offset budget).trans hOnset).trans (Nat.le_succ lambda)
  have hWidthPos : 0 < a.width lambda 2 5 1 := by
    clear hOffset hBudget hOnset
    unfold CompilerScale.width
    omega
  unfold regimeProjection def_test
  rw [projection_size, projection_compiler_cap]
  exact projection_width_bound hWidthPos (shape_width_le a lambda hOffset) hBudget

-- This check uses a projection at the full compiled width and a pair with two different
-- circuits. Either regime supplies the fixed-pair gap at the same polynomial cap.
private theorem regimeConclusion_projection (C : MainConstruction)
    (h : MainPolyConclusion C.obfuscator ∨ MainSubexpConclusion C.obfuscator) :
    ∃ onset ≥ (1 : ℕ), ∀ lambda ≥ onset,
      let O := C.obfuscator lambda 5 2 1
      let D := regimeProjection C lambda
      regimePair.left ≠ regimePair.right ∧
        def_test ((lambda + 1) ^ (2 * C.scale.workExponent + 1)) D ∧
        def_adv D (IOView O regimePair.left) (IOView O regimePair.right) ≤
          Obfuscation.Statements.subexponentialGap lambda 1 1 := by
  let degree := 2 * C.scale.workExponent + 1
  have hRegime :
      ∃ onset : ℕ, 1 ≤ onset ∧ ∀ lambda ≥ onset,
        IOSecurityAt C.obfuscator lambda ((lambda + 1) ^ degree)
          (Obfuscation.Statements.subexponentialGap lambda 1 1) := by
    rcases h with hPoly | hSubexp
    · exact hPoly degree
    · obtain ⟨onset, hPos, _, hGap⟩ := hSubexp
      refine ⟨max onset (max 16 (16 * degree ^ 2)), hPos.trans (le_max_left _ _), ?_⟩
      intro lambda hLambda
      have hOnset : max onset (max 16 (max (2 * Nat.ceil (Real.logb 2 (1 : ℝ))) (16 * degree ^ 2))) ≤
          lambda := by
        simpa [Real.logb_one] using hLambda
      simpa only [one_mul, ← Nat.cast_pow, Nat.floor_natCast] using
        hGap 1 degree le_rfl lambda hOnset
  obtain ⟨regimeOnset, hOnsetPos, hGap⟩ := hRegime
  obtain ⟨widthOnset, hFits⟩ := regimeProjection_fits C
  refine ⟨max regimeOnset widthOnset, hOnsetPos.trans (le_max_left _ _), fun lambda hLambda => ?_⟩
  have hTest := hFits lambda ((le_max_right _ _).trans hLambda)
  exact ⟨regimePair_distinct, hTest,
    (hGap lambda ((le_max_left _ _).trans hLambda)).1 5 2 1 (by decide) regimePair _ hTest⟩

end Obfuscation.Theorem

end
