module

public import Obfuscation.Lib.CompilerProof.ChildProcessor
public import Obfuscation.Lib.CompilerProof.ReductionBounds

public section

namespace Obfuscation

open Cslib.Circuits Compiler

theorem compiler_penc_table_cost (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o i : ℕ)
    (hi : 2 ≤ i) (hn : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let M := compilerReductionWidth a d
    compilePEncTableCost I i ≤ 2048 * M ^ 3 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  let F := I.feAt i
  let m := d.messageWidth i + F.enc.coins
  let encS := F.encSizeCap
  let S := d.S
  obtain ⟨hWidth, hShape⟩ := compiler_width_bounds a lambda s n o
  change 32 ≤ d.w at hWidth
  change lambda + s + n + o ≤ d.w at hShape
  have hm64 : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hm1 : 1 ≤ M := by omega
  have hm3 : 3 ≤ M := by omega
  have hSlack : 2048 * d.outputSize ≤ M := compiler_output_slack_le_reductionWidth a lambda s n o
  have hSecret : d.secretWidth ≤ d.outputSize := compiler_secretWidth_le_outputSize a lambda s n o
  have hW : d.w ≤ d.outputSize := compiler_width_le_outputSize a lambda s n o
  have hi' : i ≤ d.outputSize := (show i ≤ d.w by omega).trans hW
  have hOne : 1 ≤ d.outputSize := by omega
  have hS : S ≤ d.outputSize := (compiler_sourceCap_le_dimensionCap a lambda s n o).trans
    (compiler_dimensionCap_le_outputSize a lambda s n o)
  obtain ⟨_, hR', hKey', _⟩ := compiler_secret_size_caps a lambda s n o
  have hR : d.R ≤ d.outputSize := hR'.trans hSecret
  have hKey : d.secretKeyCap ≤ d.outputSize := hKey'.trans hSecret
  have hFe := compiler_level_resources a delta E G resources lambda s n o i hi hn
  have hCodec := compiler_level_resource_caps a delta E G resources lambda s n o i hi hn
  have hCt : F.ctLen ≤ d.outputSize := hFe.fits.2.1.trans hR
  have hEnc : encS ≤ d.outputSize := hCodec.encSizeCap.trans hKey
  have hMsg : m ≤ d.outputSize := hCodec.encInputWidth
  have hComp : circuitGateCost F.comp ≤ M := (circuitGateCost_le_circuitSize F.comp).trans
    (hFe.compSize.trans (hKey.trans (by omega)))
  have hWord : codeWordBound encS m F.ctLen ≤ M :=
    (show codeWordBound encS m F.ctLen ≤ codeLength encS m F.ctLen by
      unfold codeLength
      omega).trans (hCodec.encCodeLength.trans (hKey.trans (by omega)))
  have hRead := countedTableWidth_le_polynomial hm1 (show i + S ≤ M by omega)
    (show m ≤ M by omega)
  have hDecode := gateCost_decodeCountedCircuitTable_le_polynomial hm3
    (show m + encS ≤ M by omega) (show F.ctLen ≤ M by omega) hWord
  have hCompose := gateCost_compCircuitTables_le_polynomial hm1
    (show i + (S + encS) ≤ M by omega) (show m + encS ≤ M by omega) (show F.ctLen ≤ M by omega)
  have hPad := countedTableWidth_le_polynomial hm1 (show F.ctLen + 1 ≤ M by omega)
    (show d.R ≤ M by omega)
  have hPadComp := gateCost_compCircuitTables_le_polynomial hm1
    (show i + ((S + encS) + 1) ≤ M by omega) (show F.ctLen + 1 ≤ M by omega) (show d.R ≤ M by omega)
  have hResize := gateCost_resizeCircuitTable_le_polynomial hm1
    (show i + (S + encS + 1) ≤ M by omega) (show i + S ≤ M by omega) (show d.R ≤ M by omega)
  have hSq : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hm1 (by decide)
  have hCube : M ≤ M ^ 3 := Nat.le_pow (by decide)
  change compilePEncTableCost I i ≤ 2048 * M ^ 3
  change countedTableWidth i S m + circuitGateCost F.comp +
    circuitGateCost (decodeCountedCircuitTable encS m F.ctLen) +
    circuitGateCost (compCircuitTables i m F.ctLen S encS) + countedTableWidth F.ctLen 1 d.R +
    circuitGateCost (compCircuitTables i F.ctLen d.R (S + encS) 1) +
    circuitGateCost (resizeCircuitTable i (S + encS + 1) d.R S) ≤ _
  omega

theorem compiler_extensions_table_cost (a : CompilerScale) (lambda s n o i : ℕ) (hi : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let M := compilerReductionWidth a d
    onExtensionsTableCost i d.R d.S ≤ 2048 * M ^ 3 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let M := compilerReductionWidth a d
  let S := d.S
  let R := d.R
  obtain ⟨hWidth, hShape⟩ := compiler_width_bounds a lambda s n o
  change 32 ≤ d.w at hWidth
  change lambda + s + n + o ≤ d.w at hShape
  have hm64 : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hm1 : 1 ≤ M := by omega
  have hSlack : 2048 * d.outputSize ≤ M := compiler_output_slack_le_reductionWidth a lambda s n o
  have hW : d.w ≤ d.outputSize := compiler_width_le_outputSize a lambda s n o
  have hi' : i ≤ d.outputSize := (show i ≤ d.w by omega).trans hW
  have hOne : 1 ≤ d.outputSize := by omega
  have hS : S ≤ d.outputSize := (compiler_sourceCap_le_dimensionCap a lambda s n o).trans
    (compiler_dimensionCap_le_outputSize a lambda s n o)
  have hR : R ≤ d.outputSize := (compiler_R_le_dimension_cap a lambda s n o).trans
    (compiler_dimensionCap_le_outputSize a lambda s n o)
  have hLit := countedTableWidth_le_polynomial hm1 (show i + 1 ≤ M by omega) (show i + 1 ≤ M by omega)
  have hComp := gateCost_compCircuitTables_le_polynomial hm1
    (show i + (1 + S) ≤ M by omega) (show (i + 1) + S ≤ M by omega) (show R ≤ M by omega)
  have hAppend := gateCost_appendCircuitTables_le_polynomial hm1
    (show i + ((1 + S) + (1 + S)) ≤ M by omega) (show R ≤ M by omega) (show R ≤ M by omega)
  have hResize := gateCost_resizeCircuitTable_le_polynomial hm1
    (show i + ((1 + S) + (1 + S)) ≤ M by omega) (show i + S ≤ M by omega) (show R + R ≤ M by omega)
  have hSq : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hm1 (by decide)
  change onExtensionsTableCost i R S ≤ 2048 * M ^ 3
  unfold onExtensionsTableCost
  omega

theorem compiler_level_serializer_cost (a : CompilerScale) (lambda s n o i : ℕ) (hi : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let M := compilerReductionWidth a d
    circuitGateCost (serializeCountedCircuitTable d.S i (d.levelOutput n o i)) ≤ 2048 * M ^ 3 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let M := compilerReductionWidth a d
  obtain ⟨hWires, hOutputs, hCode⟩ := compiler_source_code_widths a lambda s n o i hi
  have hm : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hWord : codeWordBound d.S i (d.levelOutput n o i) ≤ M :=
    (show codeWordBound d.S i (d.levelOutput n o i) ≤ codeLength d.S i (d.levelOutput n o i) by
      unfold codeLength
      omega).trans hCode
  exact gateCost_serializeCountedCircuitTable_le_polynomial (show 3 ≤ M by omega) hWires hOutputs hWord

theorem compiler_child_processor_cost (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o i : ℕ) (hi : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let M := compilerReductionWidth a d
    childProcessorCost I i ≤ M ^ 6 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  have hEnc : compilePEncTableCost I (i + 2) ≤ 2048 * M ^ 3 :=
    compiler_penc_table_cost a delta E G resources lambda s n o (i + 2) (by omega) hi
  have hExt : onExtensionsTableCost (i + 1) d.R d.S ≤ 2048 * M ^ 3 :=
    compiler_extensions_table_cost a lambda s n o (i + 1) (by omega)
  have hSer : circuitGateCost (serializeCountedCircuitTable d.S (i + 1) (d.levelOutput n o (i + 1))) ≤
      2048 * M ^ 3 := compiler_level_serializer_cost a lambda s n o (i + 1) (by omega)
  have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hOne : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hLarge : 6145 ≤ M ^ 3 := (show 6145 ≤ (64 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hM 3)
  change childProcessorCost I i ≤ M ^ 6
  calc
    _ ≤ 6145 * M ^ 3 := by unfold childProcessorCost; omega
    _ ≤ M ^ 3 * M ^ 3 := Nat.mul_le_mul_right _ hLarge
    _ = M ^ 6 := (pow_add M 3 3).symm

theorem compiler_issuance_cost_bounds (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o i : ℕ)
    (hi : 2 ≤ i) (hn : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let M := compilerReductionWidth a d
    let F := I.feAt i
    let code := codeLength d.T (d.messageWidth i) (d.levelOutput n o i)
    circuitSize F.joint.circuit + code + F.joint.coins +
      2 * (I.generator.wiringWidth + d.P + circuitGateCost (xorCircuit d.P)) ≤ 37 * M ∧
    circuitSize F.joint.circuit + 3 * (code + F.joint.coins) ≤ 7 * M := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  let F := I.feAt i
  let code := codeLength d.T (d.messageWidth i) (d.levelOutput n o i)
  have hOutput : d.outputSize ≤ M := compiler_outputSize_le_reductionWidth a lambda s n o
  have hD : d.w ^ a.dimensionExponent ≤ d.outputSize := compiler_dimensionCap_le_outputSize a lambda s n o
  have hSecret : d.secretWidth ≤ d.outputSize := compiler_secretWidth_le_outputSize a lambda s n o
  obtain ⟨_, _, hKey, hG⟩ := compiler_secret_size_caps a lambda s n o
  obtain ⟨_, _, hP, hT⟩ := compilerDimensions_circuitCaps a lambda n s o
  have hP' : d.P ≤ M := (hP.trans (hT.trans hD)).trans hOutput
  have hX := gateCost_xorCircuit_le d.P
  obtain ⟨_, _, hWire, _, _⟩ := compiler_generator_bounds a delta E G resources lambda s n o (hi.trans hn)
  have hWiring : I.generator.wiringWidth ≤ M := hWire.trans (hG.trans (hSecret.trans hOutput))
  have hFe := compiler_level_resources a delta E G resources lambda s n o i hi hn
  have hCodec := compiler_level_resource_caps a delta E G resources lambda s n o i hi hn
  have hJoin : circuitSize F.joint.circuit ≤ M := hFe.jointSize.trans (hKey.trans (hSecret.trans hOutput))
  have hCoins : F.joint.coins ≤ M := hFe.jointCoins.trans (hKey.trans (hSecret.trans hOutput))
  have hCode : code ≤ M := compiler_codeLength_le_reductionWidth a lambda s n o (hT.trans hD)
    hCodec.messageWidth hCodec.outputWidth
  change circuitSize F.joint.circuit + code + F.joint.coins +
    2 * (I.generator.wiringWidth + d.P + circuitGateCost (xorCircuit d.P)) ≤ 37 * M ∧
    circuitSize F.joint.circuit + 3 * (code + F.joint.coins) ≤ 7 * M
  constructor <;> omega

end Obfuscation

end
