module

public import Obfuscation.Lib.CompilerProof.SizeBounds
public import Obfuscation.Lib.CompilerProof.CodecBounds
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Obfuscation

open Cslib.Circuits Compiler

/-- The common width bound for code and data buffers in a reduction. -/
def compilerReductionWidth (a : CompilerScale) (d : CompilerDimensions) : ℕ :=
  d.w ^ (2 * a.workExponent + 4)

/-- The size allowance for one call to the supplied universal program compiler. -/
def compilerUniversalOverhead (a : CompilerScale) (d : CompilerDimensions) : ℕ :=
  d.w ^ ((a.dimensionExponent + 1) * a.universalExponent)

theorem compiler_reduction_budget_le_reserved (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let M := compilerReductionWidth a d
    let U := compilerUniversalOverhead a d
    2 ^ 20 * (d.w + 1) * (M ^ 10 + U) ≤ d.w ^ (a.reductionExponent - 1) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let K := a.workExponent
  let u := (a.dimensionExponent + 1) * a.universalExponent
  let A := 20 * K + 40 + u
  change 2 ^ 20 * (d.w + 1) * ((d.w ^ (2 * K + 4)) ^ 10 + d.w ^ u) ≤ d.w ^ (a.reductionExponent - 1)
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hwPos : 0 < d.w := by omega
  have hBase : (d.w ^ (2 * K + 4)) ^ (10 : ℕ) ≤ d.w ^ A := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right hwPos
    dsimp only [A]
    omega
  have hUniv : d.w ^ u ≤ d.w ^ A := Nat.pow_le_pow_right hwPos (by dsimp only [A]; omega)
  have hConstant : (2 : ℕ) ^ 21 ≤ d.w ^ 5 := calc
    _ ≤ 32 ^ 5 := by decide
    _ ≤ _ := Nat.pow_le_pow_left hw _
  have hWidth : d.w + 1 ≤ d.w ^ 2 := by
    rw [pow_two]
    have h := Nat.mul_le_mul_right d.w (show 2 ≤ d.w by omega)
    omega
  calc
    _ ≤ 2 ^ 20 * (d.w + 1) * (2 * d.w ^ A) := by gcongr; omega
    _ = 2 ^ 21 * (d.w + 1) * d.w ^ A := by ring
    _ ≤ d.w ^ 5 * d.w ^ 2 * d.w ^ A :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hConstant hWidth)
    _ = d.w ^ (7 + A) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hwPos (by
      change 7 + (20 * K + 40 + u) ≤ 32 * (K + 4) + u - 1
      omega)

theorem compiler_reserved_budget_le_half (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    2 * d.w ^ (a.reductionExponent - 1) ≤ a.reductionOverhead d.w := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hExp : 1 ≤ a.reductionExponent := by unfold CompilerScale.reductionExponent; omega
  calc
    _ ≤ d.w * d.w ^ (a.reductionExponent - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = d.w ^ (a.reductionExponent - 1 + 1) := (mul_comm _ _).trans (pow_succ _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel hExp]; rfl

theorem compiler_reduction_budget_le_half (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let M := compilerReductionWidth a d
    let U := compilerUniversalOverhead a d
    2 * (2 ^ 20 * (d.w + 1) * (M ^ 10 + U)) ≤ a.reductionOverhead d.w :=
  (Nat.mul_le_mul_left 2 (compiler_reduction_budget_le_reserved a lambda s n o)).trans
    (compiler_reserved_budget_le_half a lambda s n o)

theorem compiler_reductionWidth_ge (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    64 ≤ compilerReductionWidth a d := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  calc
    64 ≤ 32 ^ 2 := by decide
    _ ≤ d.w ^ 2 := Nat.pow_le_pow_left hw _
    _ ≤ _ := Nat.pow_le_pow_right (show 0 < d.w by omega) (by omega)

theorem compiler_outputSize_le_reductionWidth (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.outputSize ≤ compilerReductionWidth a d := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  exact Nat.pow_le_pow_right (show 0 < d.w by omega) (by omega)

theorem compiler_dimensionCap_le_outputSize (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.w ^ a.dimensionExponent ≤ d.outputSize := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  exact Nat.pow_le_pow_right (show 0 < d.w by omega) (by
    unfold CompilerScale.workExponent CompilerScale.secretExponent
    omega)

theorem compiler_sourceCap_le_dimensionCap (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.S ≤ d.w ^ a.dimensionExponent := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  exact Nat.pow_le_pow_right (show 0 < d.w by omega) (by unfold CompilerScale.dimensionExponent; omega)

theorem compiler_width_le_outputSize (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.w ≤ d.outputSize := Nat.le_pow (by unfold CompilerScale.workExponent; omega)

theorem compiler_secretWidth_le_outputSize (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.secretWidth ≤ d.outputSize := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  exact Nat.pow_le_pow_right (show 0 < d.w by omega) (by unfold CompilerScale.workExponent; omega)

theorem compiler_output_slack_le_reductionWidth (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    2048 * d.outputSize ≤ compilerReductionWidth a d := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hConstant : 2048 ≤ d.w ^ 4 :=
    (show 2048 ≤ (32 : ℕ) ^ 4 by decide).trans (Nat.pow_le_pow_left hw 4)
  calc
    _ ≤ d.w ^ 4 * d.outputSize := Nat.mul_le_mul_right _ hConstant
    _ = d.w ^ (a.workExponent + 4) := by
      change d.w ^ 4 * d.w ^ a.workExponent = _
      rw [← pow_add, Nat.add_comm 4]
    _ ≤ _ := Nat.pow_le_pow_right (show 0 < d.w by omega) (by omega)

theorem compiler_codeLength_le_reductionWidth (a : CompilerScale) (lambda s n o : ℕ)
    {S N O : ℕ} (hS : S ≤ (compilerDimensions a lambda n s o).outputSize)
    (hN : N ≤ (compilerDimensions a lambda n s o).outputSize)
    (hO : O ≤ (compilerDimensions a lambda n s o).outputSize) :
    codeLength S N O ≤ compilerReductionWidth a (compilerDimensions a lambda n s o) := by
  let d := compilerDimensions a lambda n s o
  let K := a.workExponent
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hSize : 1 ≤ d.outputSize := Nat.one_le_pow _ _ (show 0 < d.w by omega)
  change S ≤ d.outputSize at hS
  change N ≤ d.outputSize at hN
  change O ≤ d.outputSize at hO
  have hShape : S + N + O + 1 ≤ 4 * d.outputSize := by omega
  have hConst : 2048 ≤ d.w ^ 4 := calc
    _ ≤ 32 ^ 4 := by decide
    _ ≤ _ := Nat.pow_le_pow_left hw _
  calc
    _ ≤ 128 * (S + N + O + 1) ^ 2 := codeLength_polynomial S N O
    _ ≤ 128 * (4 * d.outputSize) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hShape _)
    _ = 2048 * d.w ^ (2 * K) := by change 128 * (4 * d.w ^ K) ^ 2 = _; rw [pow_mul]; ring
    _ ≤ d.w ^ 4 * d.w ^ (2 * K) := Nat.mul_le_mul_right _ hConst
    _ = _ := by
      change _ = d.w ^ (2 * K + 4)
      rw [← pow_add, Nat.add_comm 4]

theorem compiler_countedTableWidth_le_reductionWidth (a : CompilerScale) (lambda s n o : ℕ)
    {S N O : ℕ} (hS : S ≤ (compilerDimensions a lambda n s o).outputSize)
    (hN : N ≤ (compilerDimensions a lambda n s o).outputSize)
    (hO : O ≤ (compilerDimensions a lambda n s o).outputSize) :
    countedTableWidth N S O ≤ compilerReductionWidth a (compilerDimensions a lambda n s o) := by
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hSize : 1 ≤ d.outputSize := Nat.one_le_pow _ _ (show 0 < d.w by omega)
  change S ≤ d.outputSize at hS
  change N ≤ d.outputSize at hN
  change O ≤ d.outputSize at hO
  have hWidth : N + S ≤ 2 * d.outputSize := by omega
  have hOut : O ≤ 2 * d.outputSize := by omega
  have hM : 1 ≤ 2 * d.outputSize := by omega
  have hConst : 32 ≤ d.w ^ 4 := hw.trans (Nat.le_pow (by decide))
  calc
    _ ≤ 8 * (2 * d.outputSize) ^ 2 := countedTableWidth_le_polynomial hM hWidth hOut
    _ = 32 * d.w ^ (2 * a.workExponent) := by
      change 8 * (2 * d.w ^ a.workExponent) ^ 2 = _
      rw [show 2 * a.workExponent = a.workExponent * 2 by omega, pow_mul]
      ring
    _ ≤ d.w ^ 4 * d.w ^ (2 * a.workExponent) := Nat.mul_le_mul_right _ hConst
    _ = _ := by
      change _ = d.w ^ (2 * a.workExponent + 4)
      rw [← pow_add, Nat.add_comm 4]

theorem compiler_source_code_widths (a : CompilerScale) (lambda s n o i : ℕ) (hi : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let M := compilerReductionWidth a d
    i + d.S ≤ M ∧ d.levelOutput n o i ≤ M ∧ codeLength d.S i (d.levelOutput n o i) ≤ M := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let M := compilerReductionWidth a d
  have hs : d.S ≤ d.outputSize := (compiler_sourceCap_le_dimensionCap a lambda s n o).trans
    (compiler_dimensionCap_le_outputSize a lambda s n o)
  have hshape : i + d.levelOutput n o i ≤ d.S := compiler_level_shape a lambda s n o i hi
  have hi' : i ≤ d.outputSize := (show i ≤ d.S by omega).trans hs
  have ho : d.levelOutput n o i ≤ d.outputSize := (show d.levelOutput n o i ≤ d.S by omega).trans hs
  have h2 : 2048 * d.outputSize ≤ M := compiler_output_slack_le_reductionWidth a lambda s n o
  change i + d.S ≤ M ∧ d.levelOutput n o i ≤ M ∧ codeLength d.S i (d.levelOutput n o i) ≤ M
  exact ⟨by omega, ho.trans (compiler_outputSize_le_reductionWidth a lambda s n o),
    compiler_codeLength_le_reductionWidth a lambda s n o hs hi' ho⟩

theorem compiler_base_evaluator_cost_bound (a : CompilerScale) (lambda s n o : ℕ) (hn : 1 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let M := compilerReductionWidth a d
    2 * (circuitGateCost (evaluatePaddedCode d.S 1 (d.levelOutput n o 1)) + 1) ≤ M ^ 5 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let M := compilerReductionWidth a d
  obtain ⟨hWires, hOutputs, hCode⟩ := compiler_source_code_widths a lambda s n o 1 hn
  have hm : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hWord : codeWordBound d.S 1 (d.levelOutput n o 1) ≤ M :=
    (show codeWordBound d.S 1 (d.levelOutput n o 1) ≤ codeLength d.S 1 (d.levelOutput n o 1) by
      unfold codeLength
      omega).trans hCode
  have hEval : circuitGateCost (evaluatePaddedCode d.S 1 (d.levelOutput n o 1)) ≤ 768 * M ^ 3 :=
    gateCost_evaluatePaddedCode_le_polynomial (by omega) hWires hOutputs hWord
  have hOne : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hSq : 1538 ≤ M ^ 2 := (show 1538 ≤ (64 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_left hm _)
  change 2 * (circuitGateCost (evaluatePaddedCode d.S 1 (d.levelOutput n o 1)) + 1) ≤ M ^ 5
  calc
    _ ≤ 1538 * M ^ 3 := by omega
    _ ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_right _ hSq
    _ = M ^ 5 := (pow_add M 2 3).symm

private theorem encSizeCap_le_codeLength (s n o : ℕ) : s ≤ codeLength s n o := by
  let w := wireFrameLength s n
  have h : s ≤ s * (2 * (7 + 2 * w) + 1) := by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ 2 * (7 + 2 * w) + 1 by omega)
  change s ≤ 2 * (2 * (s * (2 * (7 + 2 * w) + 1)) + 1 + o * w) + 1
  omega

/-- The FE sizes needed to pass an issued public encryption circuit through the codec. -/
structure CompilerLevelCodecBounds {d : CompilerDimensions} {n o : ℕ}
    (I : Input d n o) (i : ℕ) : Prop where
  messageWidth : d.messageWidth i ≤ d.outputSize
  outputWidth : d.levelOutput n o i ≤ d.outputSize
  encInputWidth : d.messageWidth i + (I.feAt i).enc.coins ≤ d.outputSize
  encSizeCap : (I.feAt i).encSizeCap ≤ d.secretKeyCap
  encCodeLength : codeLength (I.feAt i).encSizeCap (d.messageWidth i + (I.feAt i).enc.coins)
    (I.feAt i).ctLen ≤ d.secretKeyCap

theorem compiler_level_resource_caps (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (hi : 2 ≤ i) (hn : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    CompilerLevelCodecBounds (d := d) I i := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  let D := a.dimensionExponent
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hwPos : 0 < d.w := by omega
  have hc : a.gateExponent + 3 ≤ D := by unfold D CompilerScale.dimensionExponent; omega
  have hgen : 1 ≤ a.generatorExponent := resources.2.2.1
  have hMsg : d.mu + d.messageWidth i + 2 ≤ d.w ^ (a.gateExponent + 3) :=
    (compilerDimensions_messageCaps a hgen lambda n s o i hn).1
  have hW : d.messageWidth i ≤ d.w ^ D :=
    (show d.messageWidth i ≤ d.w ^ (a.gateExponent + 3) by omega).trans (Nat.pow_le_pow_right hwPos hc)
  have hD : d.w ^ D ≤ d.outputSize := compiler_dimensionCap_le_outputSize a lambda s n o
  have hR : d.R ≤ d.w ^ D := compiler_R_le_dimension_cap a lambda s n o
  have hFe := compiler_level_resources a delta E G resources lambda s n o i hi hn
  have hCoin : (I.feAt i).enc.coins ≤ d.R := hFe.fits.2.2.1
  have hArity : i + d.levelOutput n o i ≤ d.S := compiler_level_shape a lambda s n o i hn
  have hOut : d.levelOutput n o i ≤ d.outputSize := (show d.levelOutput n o i ≤ d.S by omega).trans
    ((compiler_sourceCap_le_dimensionCap a lambda s n o).trans hD)
  have hInput : d.messageWidth i + (I.feAt i).enc.coins ≤ d.outputSize := calc
    _ ≤ 2 * d.w ^ D := by omega
    _ ≤ d.w * d.w ^ D := Nat.mul_le_mul_right _ (by omega)
    _ = d.w ^ (D + 1) := (mul_comm _ _).trans (pow_succ _ _).symm
    _ ≤ d.outputSize := Nat.pow_le_pow_right hwPos (by
      unfold D CompilerScale.workExponent CompilerScale.secretExponent
      omega)
  have hCode : codeLength (I.feAt i).encSizeCap (d.messageWidth i + (I.feAt i).enc.coins)
      (I.feAt i).ctLen ≤ d.secretKeyCap :=
    (show _ ≤ circuitSize (I.feAt i).comp from by have h := ports_le_circuitSize (I.feAt i).comp; omega).trans
      hFe.compSize
  exact ⟨hW.trans hD, hOut, hInput, (encSizeCap_le_codeLength _ _ _).trans hCode, hCode⟩

theorem compiler_universal_compiler_size_bound (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (universal : Statements.thm_univ) (lambda s n o i : ℕ) (hn : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∃ C : def_circuit (codeLength d.S i (d.levelOutput n o i)) d.P,
      circuitSize C ≤ compilerUniversalOverhead a d ∧
        ∀ c : BoundedCircuit d.S i (d.levelOutput n o i),
          evalCircuit C (def_code c) = (I.universal i).program c := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hShape : i + d.levelOutput n o i ≤ d.S := compiler_level_shape a lambda s n o i hn
  have hS := compilerDimensions_sourceCap_pos a lambda n s o
  have hSD : d.S ≤ d.w ^ a.dimensionExponent := compiler_sourceCap_le_dimensionCap a lambda s n o
  have hB : Statements.universalProgramCompilerExponent ≤ a.universalExponent := resources.2.2.2.1
  obtain ⟨C, hC, hEval⟩ := (universal.1 d.S i (d.levelOutput n o i) hS hShape).2.2.2
  have hBase : d.S + i + d.levelOutput n o i + 2 ≤ d.w ^ (a.dimensionExponent + 1) := calc
    _ ≤ 4 * d.S := by change 0 < d.S at hS; omega
    _ ≤ d.w * d.w ^ a.dimensionExponent := Nat.mul_le_mul (by omega) hSD
    _ = _ := (mul_comm _ _).trans (pow_succ _ _).symm
  refine ⟨C, hC.trans ?_, hEval⟩
  calc
    _ ≤ (d.w ^ (a.dimensionExponent + 1)) ^ Statements.universalProgramCompilerExponent :=
      Nat.pow_le_pow_left hBase _
    _ ≤ (d.w ^ (a.dimensionExponent + 1)) ^ a.universalExponent :=
      Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hB
    _ = _ := (pow_mul _ _ _).symm

/-- The primitive-comparison overhead for one program pad includes the additional XOR map. -/
def compilerExpansionCharge (d : CompilerDimensions) (G : def_gen d.d) : ℕ :=
  let nodes := 2 ^ expandHeight d.d d.P - 1
  G.wiringWidth + 2 * d.d + 2 * (G.wiringWidth + d.P) +
    (nodes + 1) * (circuitSize G.step + 2 * d.d + 2) + (3 * G.wiringWidth + 19 * d.P)

/-- The primitive-comparison overhead for the encoded punctured key and one tape. -/
def compilerPunctureCharge (d : CompilerDimensions) (G : def_gen d.d) (i : ℕ) : ℕ :=
  let nodes := 2 ^ expandHeight d.d d.R - 1
  let keyWidth := 1 + i + (i + 1) * (d.d + G.wiringWidth)
  G.wiringWidth + 2 * d.d + 3 * (keyWidth + d.R) +
    (i + nodes + 1) * (circuitSize G.step + 2 * d.d + 2)

theorem compiler_reduction_chargeBounds (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (hi : 2 ≤ i) (hn : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let M := compilerReductionWidth a d
    compilerExpansionCharge d I.generator ≤ M ^ 3 ∧ compilerPunctureCharge d I.generator i ≤ M ^ 3 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hshape : lambda + s + n + o ≤ d.w := (compiler_width_bounds a lambda s n o).2
  have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  obtain ⟨hGen, hd, hWire, _, hStep⟩ := compiler_generator_bounds a delta E G resources lambda s n o (hi.trans hn)
  have hPow : d.w ^ a.gateExponent ≤ M :=
    Nat.pow_le_pow_right (show 0 < d.w by omega) (by
      unfold CompilerScale.workExponent CompilerScale.secretExponent CompilerScale.dimensionExponent
      omega)
  have hOut : d.outputSize ≤ M := compiler_outputSize_le_reductionWidth a lambda s n o
  have hdim := (compiler_dimensionCap_le_outputSize a lambda s n o).trans hOut
  obtain ⟨_, _, hPT, hT⟩ := compilerDimensions_circuitCaps a lambda n s o
  have hP : d.P ≤ M := hPT.trans (hT.trans hdim)
  have hR : d.R ≤ M := (compiler_R_le_dimension_cap a lambda s n o).trans hdim
  have hiM : i ≤ M := (show i ≤ d.w by omega).trans
    ((compiler_width_le_outputSize a lambda s n o).trans hOut)
  have hSeed : d.d ≤ M := hd.trans hPow
  have hWiring : I.generator.wiringWidth ≤ M := hWire.trans hPow
  have hGate : circuitSize I.generator.step ≤ M := hStep.trans hPow
  have hSeedLength : 2 ≤ d.d := hGen.1
  have hPN := expand_nodes_le_output (out := d.P) hSeedLength
  have hRN := expand_nodes_le_output (out := d.R) hSeedLength
  have hStep' : circuitSize I.generator.step + 2 * d.d + 2 ≤ 3 * M + 2 := by omega
  have hExp := Nat.mul_le_mul (show 2 ^ expandHeight d.d d.P - 1 + 1 ≤ M + 1 by omega) hStep'
  have hPath := Nat.mul_le_mul (show i + (2 ^ expandHeight d.d d.R - 1) + 1 ≤ 2 * M + 1 by omega) hStep'
  have hKey := Nat.mul_le_mul (show i + 1 ≤ M + 1 by omega)
    (show d.d + I.generator.wiringWidth ≤ 2 * M by omega)
  have h1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hmSq : M ≤ M ^ 2 := Nat.le_pow (by decide)
  have hCubic : 40 * M ^ 2 ≤ M ^ 3 := calc
    _ ≤ M * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) ((by decide : 40 ≤ 64).trans hM)
    _ = M ^ 3 := (Nat.mul_comm M (M ^ 2)).trans (pow_succ M 2).symm
  change compilerExpansionCharge d I.generator ≤ M ^ 3 ∧ compilerPunctureCharge d I.generator i ≤ M ^ 3
  constructor
  · apply le_trans ?_ hCubic
    unfold compilerExpansionCharge
    dsimp only
    have he : (M + 1) * (3 * M + 2) = 3 * M ^ 2 + 5 * M + 2 := by ring
    rw [he] at hExp
    omega
  · apply le_trans ?_ hCubic
    unfold compilerPunctureCharge
    dsimp only
    have hp : (2 * M + 1) * (3 * M + 2) = 6 * M ^ 2 + 7 * M + 2 := by ring
    have hk : (M + 1) * (2 * M) = 2 * M ^ 2 + 2 * M := by ring
    rw [hp] at hPath
    rw [hk] at hKey
    omega

end Obfuscation

end
