module

public import Obfuscation.Defs.Compiler

namespace Obfuscation
namespace CompilerSanity

open Cslib.Circuits Compiler

private def bitStep : def_prg 1 :=
  (Circuit.id Boolean.signature 1).append (Circuit.oneGate .not fun _ => 0)

private def bitGenerator : Generator 1 := Generator.unindexed bitStep

/-- A truncated expansion visits the left leaf and then the right leaf of each subtree. -/
example : ∀ j : Fin 3, expand bitGenerator Fin.elim0 3 ![false] j = ![false, true, true] j := by
  decide

/-- The first level's left leaf comes first. -/
example : expand bitGenerator Fin.elim0 2 ![false] 0 = false := by decide

example : ∀ j : Fin 3, expand bitGenerator Fin.elim0 3 ![false] j =
    treeExpand bitStep ![false] 3 j := by decide

/-- Literal values affect only the gate tags. The output indices stay fixed. -/
example :
    let a := literal (n := 2) ![false, true, false]
    let b := literal (n := 2) ![true, true, true]
    circuitSize a = 11 ∧ circuitSize b = 11 ∧ a.code.2 = b.code.2 := by decide

private def tinySlots : Bool → ProgramSlot 0 1 :=
  fun b => ProgramSlot.make bitGenerator Fin.elim0 ![true] ![b]

private def slotReader : def_circuit (1 + 1) 1 := inputs 0 (by decide)

example : evalCircuit (wrapper bitGenerator slotReader tinySlots) ![false, true, true] 0 = true := by
  decide

/-- Using the other encrypted program slot reverses the output in this instance. -/
example : evalCircuit (wrapper bitGenerator slotReader tinySlots) ![false, true, false] 0 = false := by
  decide

private def tree : TapeKey 1 0 2 := TapeKey.regular ![true] fun _ => Fin.elim0

private def punctured : TapeKey 1 0 2 := tree.puncture bitGenerator ![false, false] rfl

example : ∀ depth : Fin 2,
    punctured.siblings depth 0 = (treePuncture bitStep ![true] ![false, false]).copath depth 0 := by
  decide

example : evalCircuit (tree.circuit bitGenerator 1) ![false, false] 0 = true := by decide

example : evalCircuit (punctured.circuit bitGenerator 1) ![true, true] 0 = true := by decide

/-- Punctured mode must replace the ordinary nonzero tape at the hole by zero. -/
example : evalCircuit (punctured.circuit bitGenerator 1) ![false, false] 0 = false := by decide

private def puncturedAtRight := tree.puncture bitGenerator ![false, true] rfl

/-- A cleared root followed along this hole would give a nonzero output. -/
example : evalCircuit (puncturedAtRight.circuit bitGenerator 1) ![false, true] 0 = false := by decide

/-- The first bit of the encoding distinguishes the two key modes. -/
example : tree.encode 0 = false ∧ punctured.encode 0 = true ∧
    punctured.root = (fun _ => false) := by decide

example : compilerRootCeil 2 17 = 5 ∧ compilerRootCeil 2 16 = 4 := by decide

/-- The exact coefficients check both the base case and the factor in the recursion. -/
example : compilerFECount 1 = 0 ∧ compilerFECount 3 = 72 ∧ compilerTreeCount 3 = 516 := by
  decide

example : compilerHybridLoss 2 = 256 := by decide

private def sampleScale : CompilerScale :=
  { securityExponent := 1, seedExponent := 2, succinctExponent := 1, efficiencyExponent := 2
    generatorExponent := 2, universalExponent := 3, savingDenominatorOffset := 0 }

/-- Check the exponents and width before taking the powers used for the circuit dimensions. -/
example : sampleScale.savingDenominator = 2 ∧ sampleScale.gateExponent = 71 ∧
    sampleScale.width 1 2 5 1 = 136 ∧ sampleScale.circuitExponent = 2513 ∧
    sampleScale.dimensionExponent = 5208 ∧ sampleScale.secretKeyExponent = 10418 ∧
    sampleScale.secretExponent = 15632 ∧ sampleScale.workExponent = 15636 ∧
    sampleScale.reductionExponent = 516107 := by decide

private def secondScale : CompilerScale :=
  { sampleScale with
    securityExponent := 20
    seedExponent := 3
    succinctExponent := 3
    savingDenominatorOffset := 1 }

example : secondScale.savingDenominator = 3 ∧ secondScale.gateExponent = 84 ∧
    ({ secondScale with securityExponent := 1 }).gateExponent = 73 ∧
    secondScale.width 1 2 5 1 = 161 ∧ secondScale.circuitExponent = 5359 ∧
    secondScale.dimensionExponent = 10926 ∧ secondScale.secretKeyExponent = 21854 ∧
    secondScale.secretExponent = 32786 ∧ secondScale.workExponent = 32790 ∧
    secondScale.reductionExponent = 1082189 := by
  decide

/-- Check the shared power and ceiling-root formulas with small width and circuit exponent. -/
example :
    let dimensions := secondScale.dimensionsAt 2 3 2
    dimensions.w = 2 ∧ dimensions.d = 8 ∧ dimensions.mu = 1048576 ∧
    dimensions.J = 3 ∧ dimensions.S = 8 ∧ dimensions.P = 33554432 ∧
    dimensions.T = 137438953472 ∧ dimensions.R = 872682957292 := by
  decide

private def tinyDimensions : CompilerDimensions :=
  { w := 4, d := 1, mu := 1, J := 1, S := 256, P := 1, T := 128, R := 1
    secretKeyCap := 1, secretWidth := 3, outputSize := 256 }

private def toyFE (publicWidth : ℕ) : FEFamily :=
  fun _ n _ o =>
    let enc : def_circuit n 1 :=
      if h : 2 < n then inputs (n - 3) (by omega) else literal ![false]
    { pkLen := publicWidth
      keyLen := 1
      ctLen := 1
      joint := ⟨0, literal fun _ => false⟩
      enc := ⟨0, enc.mapInputs (Fin.natAdd publicWidth)⟩
      dec := Circuit.wiring Boolean.signature fun _ : Fin o => 1
      compileEnc := fun _ => enc
      encSizeCap := n + 3
      comp := literal fun _ => false }

private def toyInput (d : CompilerDimensions) (n o publicWidth : ℕ) : Input d n o :=
  { generator := Generator.unindexed (literal fun _ => false)
    fe := toyFE publicWidth
    universal := fun _ => ⟨literal fun _ => false, fun _ _ => false⟩ }

private def tinyInput := toyInput tinyDimensions 2 1 1

private def wideInput := toyInput tinyDimensions 2 1 2

/-- The level accepts the declared width. -/
example : (issueLevel tinyInput 2 (fun _ _ => false) (fun _ => false)).isSome = true := by
  decide

/-- A public key wider than the declared field is rejected before packing. -/
example : (issueLevel wideInput 2 (fun _ _ => false) (fun _ => false)).isNone = true := by
  decide

private def tinyKey : EncryptionKey tinyDimensions 0 2 :=
  ⟨![true], TapeKey.regular ![false] (fun _ => Fin.elim0), ![false], false⟩

example : (evalCircuit (compilePEnc tinyInput tinyKey) ![false, true]) ⟨0, by decide⟩ =
    penc tinyInput tinyKey ![false, true] ⟨0, by decide⟩ := by decide

example : (readSecret (d := tinyDimensions) 1 ![true, true, true]).map (fun key => key 0) =
    some true := by decide

/-- A length field inconsistent with the public FE shape must fail parsing. -/
example : (readSecret (d := tinyDimensions) 1 ![true, false, true]).isNone = true := by decide

private def oneHot (position : Fin 23) : def_bits (LevelCoins.width 2 3 2 1) :=
  fun j => j == position

/-- Check the only active bit of every one-hot tape against the expected field and position. -/
example : ∀ active : Fin 23,
    let parsed := LevelCoins.parse (k := 2) (w := 3) (i := 2) (joint := 1) (oneHot active)
    (∀ j : Fin 2, parsed.slotSecret false j = (active.val == j.val)) ∧
    (∀ j : Fin 3, parsed.slotWiring false j = (active.val == 2 + j.val)) ∧
    (∀ j : Fin 2, parsed.slotSecret true j = (active.val == 5 + j.val)) ∧
    (∀ j : Fin 3, parsed.slotWiring true j = (active.val == 7 + j.val)) ∧
    parsed.selectedSlot = (active.val == 10) ∧
    (∀ j : Fin 2, parsed.root j = (active.val == 11 + j.val)) ∧
    (∀ depth : Fin 3, ∀ j : Fin 3,
      parsed.treeWirings depth j = (active.val == 13 + 3 * depth.val + j.val)) ∧
    ∀ j : Fin 1, parsed.jointTape j = (active.val == 22 + j.val) := by
  decide

private def twoDimensions : CompilerDimensions :=
  { tinyDimensions with
    S := 512
    P := 4
    T := 256
    R := 4
    secretKeyCap := 8
    secretWidth := 16
    outputSize := 512 }

private def truthReader : def_circuit (4 + 2) 1 :=
  let x₀ := inputs 4 (by decide)
  let x₁ := inputs 5 (by decide)
  select x₁ (select x₀ (inputs 0 (by decide)) (inputs 1 (by decide)))
    (select x₀ (inputs 2 (by decide)) (inputs 3 (by decide)))

private def xorProgram : def_bits 4 := ![false, true, true, false]

private def twoLevelDec : def_circuit (8 + 4) 1 :=
  let x₀ : def_circuit 12 1 := Circuit.oneGate .not (fun _ => 8)
  let x₁ : def_circuit 12 1 := inputs 9 (by decide)
  let seed : def_circuit 12 1 := inputs 10 (by decide)
  let slot : def_circuit 12 1 := inputs 11 (by decide)
  let encryptedProgram : def_circuit 12 4 :=
    select slot (inputs 0 (by decide)) (inputs 4 (by decide))
  let pad := (expandCircuit bitGenerator Fin.elim0 4).comp seed
  let program := (xorCircuit 4).comp (encryptedProgram.append pad)
  truthReader.comp (program.append (x₀.append x₁))

private def twoLevelFE : FEFamily := fun mu N tau o =>
  if shape : N = 4 ∧ tau = 256 ∧ o = 1 then by
    obtain ⟨rfl, rfl, rfl⟩ := shape
    let flip : def_circuit 4 1 := Circuit.oneGate .not (fun _ => 0)
    let enc := flip.append (inputs (m := 3) 1 (by decide))
    exact
      { pkLen := 0
        keyLen := 8
        ctLen := 4
        -- Each constant value tag occupies one fixed bit in the padded function code.
        -- The true branch is serialized first, while the key lists the false slot first.
        joint := ⟨0, Circuit.wiring Boolean.signature
          ![⟨4123, by decide⟩, ⟨4183, by decide⟩, ⟨4243, by decide⟩, ⟨4303, by decide⟩,
           ⟨47, by decide⟩, ⟨107, by decide⟩, ⟨167, by decide⟩, ⟨227, by decide⟩]⟩
        enc := ⟨0, enc⟩
        dec := twoLevelDec
        compileEnc := fun _ => enc
        encSizeCap := 16
        comp := literal fun _ => false }
  else toyFE 1 mu N tau o

private def twoLevelInput : Input twoDimensions 2 1 where
  generator := bitGenerator
  fe := twoLevelFE
  universal := fun i => if h : i = 2 then by
    subst i
    exact ⟨truthReader, fun C entry =>
      evalCircuit C.val (fun j => entry.val.testBit j.val) ⟨0, by decide⟩⟩
  else ⟨literal fun _ => false, fun _ _ => false⟩

private def twoCoins (selected : Bool) : def_bits (twoLevelInput.coinWidth 2) :=
  ![false, true, selected, false]

private def twoSlots (selected : Bool) : Bool → ProgramSlot 0 4 :=
  let coins := LevelCoins.parse (k := 1) (w := 0) (i := 2) (joint := 0) (twoCoins selected)
  coins.programSlots bitGenerator (fun _ => xorProgram)

private def readIssuedSlot (selected : Bool) (x : def_bits 2) : Option (Bool × Bool × Bool) :=
  (issueLevel twoLevelInput 2 (fun _ => xorProgram) (twoCoins selected)).map fun (ek, _) =>
    (ek.slot, ek.seed ⟨0, by decide⟩,
      evalCircuit (wrapper bitGenerator truthReader (twoSlots selected)) (ek.message x) 0)

-- Both selector values must pair the selected slot with its own seed and decrypt to the table.
set_option maxRecDepth 4096 in
example : ∀ b : Bool, ∀ x : def_bits 2,
    readIssuedSlot b x = some (b, b, evalCircuit truthReader (bitsAppend xorProgram x) 0) := by
  decide

private def twoSource : BoundedCircuit 32 2 1 :=
  ⟨xorCircuit 1, by decide⟩

private def twoResult (selected : Bool) (x : def_bits 2) : Option Bool :=
  (twoLevelInput.compile twoSource (twoCoins selected)).map fun C => evalCircuit C.val x 0

private def mixedWrapper : BoundedCircuit 256 4 1 :=
  let slots : Bool → ProgramSlot 0 4 := fun b =>
    ⟨Fin.elim0, if b then ![false, true, false, true] else ![true, false, true, true]⟩
  ⟨wrapper bitGenerator truthReader slots, by decide⟩

-- Joint reads the actual wrapper code, and Dec recovers its output for every message.
set_option maxRecDepth 8192 in
example : ∀ message : def_bits 4,
    let E := twoLevelInput.feAt 2
    let issued := FEJoint E mixedWrapper Fin.elim0
    FEDec E issued.2 (FEEnc E issued.1 message Fin.elim0) ⟨0, by decide⟩ =
      evalCircuit mixedWrapper.val message 0 := by
  decide

-- Compile the XOR table and use the slot ciphertexts copied by Joint to decrypt its selected entry.
set_option maxRecDepth 8192 in
example : twoResult true ![false, true] = some true := by decide

set_option maxRecDepth 8192 in
example : twoResult false ![true, true] = some false := by decide

-- Compiling the first projection checks input order on both slots and every two-bit input.
set_option maxRecDepth 8192 in
example : ∀ b : Bool, ∀ x : def_bits 2,
    let source : BoundedCircuit 32 2 1 := ⟨inputs 0 (by decide), by decide⟩
    ((twoLevelInput.compile source (twoCoins b)).map fun C => evalCircuit C.val x 0) =
      some (x 0) := by
  decide

private def threeDimensions : CompilerDimensions :=
  { tinyDimensions with S := 512, R := 2, secretWidth := 4 }

private def threeLevelFE : FEFamily := fun _ N _ o =>
  let enc : def_circuit N 2 := if h : 4 ≤ N then
    let lastData : def_circuit N 1 := inputs (N - 3) (by omega)
    let previousData : def_circuit N 1 := inputs (N - 4) (by omega)
    lastData.append previousData
  else literal fun _ => false
  let last := o = 1
  let dec : def_circuit 3 o := Circuit.pi fun j =>
    let key := inputs 0 (by decide)
    let first := inputs 1 (by decide)
    if last then (xorCircuit 1).comp (key.append first)
    else if j.val = 0 then (xorCircuit 1).comp (key.append (literal ![true]))
    else if j.val = 2 then literal ![true]
    else first
  { pkLen := 1
    keyLen := 1
    ctLen := 2
    joint := ⟨0, literal (if last then ![true, false] else ![false, true])⟩
    enc := ⟨0, enc.mapInputs (Fin.natAdd 1)⟩
    dec := dec
    compileEnc := fun _ => enc
    encSizeCap := N + 6
    comp := literal fun _ => false }

private def threeLevelInput : Input threeDimensions 3 1 where
  generator := bitGenerator
  fe := threeLevelFE
  universal := fun i =>
    let evaluator : def_circuit (1 + i) (threeDimensions.levelOutput 3 1 i) :=
      Circuit.pi fun j =>
        if h : i = 3 then inputs 3 (by omega)
        else if h : i = 2 then
          if j.val = 0 then literal ![false]
          else if j.val = 2 then literal ![true]
          else inputs 2 (by omega)
        else literal ![false]
    ⟨evaluator, fun _ _ => false⟩

private def threeSource : BoundedCircuit 5 3 1 :=
  ⟨inputs 2 (by decide), by decide⟩

private def threeResult (last : Bool) : Option Bool :=
  (threeLevelInput.compile threeSource (fun _ => false)).map fun C =>
    evalCircuit C.val ![false, true, last] 0

-- Level two issues the key bit true and level three issues false. Both decryptors XOR with
-- their own key. Checking both final choices detects a key swap, including a simultaneous swap.
set_option maxRecDepth 8192 in
example : threeResult false = some false := by decide

set_option maxRecDepth 8192 in
example : threeResult true = some true := by decide

private def baseSource : BoundedCircuit 5 0 1 :=
  let neg : def_circuit 1 1 := Circuit.oneGate .not (fun _ => 0)
  ⟨neg.comp (constBitCircuit 0 false), by decide⟩

private def zeroGenerator : GenFamily := fun _ => Generator.unindexed (literal fun _ => false)

private theorem baseCompiled (a : CompilerScale) :
    (def_compiler a 0 5 0 1 (toyFE 1) zeroGenerator baseSource Fin.elim0).map Subtype.val =
      some (literal fun _ => true) := by
  have hSource : 5 ≤ (compilerDimensions a 0 0 5 1).S := by
    change 5 ≤ a.width 0 0 5 1 ^ a.circuitExponent
    have hw : 5 ≤ a.width 0 0 5 1 := by
      unfold CompilerScale.width
      omega
    exact hw.trans (Nat.le_pow (by simp [CompilerScale.circuitExponent]))
  have hOutput : 3 ≤ (compilerDimensions a 0 0 5 1).outputSize :=
    (by decide : 3 ≤ 5).trans (compilerDimensions_sourceFitsOutput a 0 0 5 1)
  unfold def_compiler Input.compile
  rw [dite_eq_left (show circuitSize _ ≤ _ from hSource)]
  change (Option.map Subtype.val (if h : 3 ≤ (compilerDimensions a 0 0 5 1).outputSize then
    some ⟨literal (fun _ => true), h⟩ else none)) = some (literal fun _ => true)
  rw [dite_eq_left hOutput]
  rfl

/-- The named iO compiler emits the evaluated constant for an empty input. -/
example (a : CompilerScale) :
    ((def_compiler_io a (toyFE 1) zeroGenerator 0 5 0 1).obfuscate baseSource Fin.elim0).val =
      literal fun _ => true := by
  have hc := baseCompiled a
  let fallback : BoundedCircuit (compilerDimensions a 0 0 5 1).outputSize 0 1 :=
    ⟨baseSource.val, baseSource.property.trans (compilerDimensions_sourceFitsOutput a 0 0 5 1)⟩
  change ((def_compiler a 0 5 0 1 (toyFE 1) zeroGenerator baseSource Fin.elim0).getD fallback).val = _
  generalize def_compiler a 0 5 0 1 (toyFE 1) zeroGenerator baseSource Fin.elim0 = output at hc ⊢
  cases output with
  | none => cases hc
  | some c => exact Option.some.inj hc

end CompilerSanity
end Obfuscation
