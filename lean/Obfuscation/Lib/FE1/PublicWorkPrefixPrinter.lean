module

public import Obfuscation.Lib.FE1.PublicWorkPrefix
public import Obfuscation.Lib.FE1.PublicWorkPointerPrinter
public import Obfuscation.Lib.FE1.PublicWorkRootShareWires
public import Obfuscation.Lib.FE1.PublicWorkLevelPrinter
import Obfuscation.Lib.FE1.PublicWorkSeedPrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Checks uniform printing of the encryption prefix and the register addresses
it supplies to the first encryption level.
Outside Lean: cslib-frontier's `ComputableInPolyTime` list, product,
bit-string, and unary and binary arithmetic composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime SelectorNetwork

def rawPrefixInstructions (a : WeightKeyInput) : InstructionInput := (a.1, a.2.2.1)

def rawPrefixWord (a : WeightKeyInput) (t : ℕ) : List Bool := a.2.2.2.getD t []

def rawPrefixTapeWidth (C : Configuration) (a : WeightKeyInput) : ℕ :=
  rawEncryptionTapeWidth C (rawPrefixInstructions a)

def rawPrefixInputs (C : Configuration) (a : WeightKeyInput) : ℕ :=
  a.1.2.1 + rawPrefixTapeWidth C a

def rawPrefixSeedWidth (C : Configuration) (a : WeightKeyInput) : ℕ :=
  let I := instanceOfShape a.1
  rawPrefixInputs C a + C.seedBlockCount I * C.nativeLength I

def rawPrefixConstWidth (C : Configuration) (a : WeightKeyInput) : ℕ :=
  rawPrefixSeedWidth C a + 2

def rawPrefixShareWidth (C : Configuration) (a : WeightKeyInput) : ℕ :=
  rawPrefixConstWidth C a + C.extendedWidth (instanceOfShape a.1)

def rawPrefixPowerWidth (C : Configuration) (a : WeightKeyInput) : ℕ :=
  rawPrefixShareWidth C a + rawPowerBWidth C a.1

def rawPrefixWeightInput (C : Configuration) (a : WeightKeyInput) : WeightPrinterInput :=
  (a, rawPrefixTapeWidth C a, rawPrefixSeedWidth C a)

def rawPrefixPointerInput (C : Configuration) (a : WeightKeyInput) : PointerPrinterInput :=
  (rawPrefixWeightInput C a, rawPrefixPowerWidth C a)

def rawPrefixWidth (C : Configuration) (a : WeightKeyInput) : ℕ :=
  rawWeightStart C a (rawPrefixPowerWidth C a) (rawWeightLocations C a).length

def rawPrefixSource (C : Configuration) : RawLevelSource WeightKeyInput where
  instructions := rawPrefixInstructions
  word := rawPrefixWord
  width := rawPrefixWidth C
  off := rawPrefixSeedWidth C
  on := fun a => rawPrefixSeedWidth C a + 1
  tape := fun q => weightTapeAddress (rawPrefixWeightInput C q.1) q.2
  shares := fun a => rawInputShareWires C (instanceOfShape a.1) (rawPrefixConstWidth C a)
  pointer := fun a => rawPointerWire C (rawPrefixPointerInput C a)
  first := fun _ => []
  second := fun _ => []

theorem rawPrefixWidth_pos (C : Configuration) (a : WeightKeyInput) : 0 < (rawPrefixSource C).width a := by
  change 0 < rawPrefixWidth C a
  unfold rawPrefixWidth rawWeightStart rawPrefixPowerWidth rawPrefixShareWidth rawPrefixConstWidth
  omega

def rawPrefixSteps (C : Configuration) (Q : InputParity) (P : LevelPrograms) (a : WeightKeyInput) :
    List RawStep :=
  seedRawSteps C (instanceOfShape a.1) a.2.1 ++ constantsRawSteps ++
    shareRawSteps Q C (instanceOfShape a.1) ++ rawPowerBSteps C P.reduce (a.1, rawPrefixWord a 0) ++
    weightRawSteps C P.selectors (rawPrefixWeightInput C a)

def rawPrefixPowerWires (C : Configuration) (a : WeightKeyInput) : List ℕ :=
  (List.range (rawPowerBWidth C a.1)).map (rawPrefixShareWidth C a + ·)

private theorem computable_rawPrefixInstructions :
    ComputableInPolyTime rawPrefixInstructions weightKeyEncoding instructionInputEncoding :=
  (fst shapeEncoding rawPublicKeyEncoding).prod (snd shapeEncoding rawPublicKeyEncoding).snd'.fst'

private theorem computable_rawPrefixWord (t : ℕ) :
    ComputableInPolyTime (fun a => rawPrefixWord a t) weightKeyEncoding encBits :=
  listGetDWithInput (snd shapeEncoding rawPublicKeyEncoding).snd'.snd' (const t) []

private theorem computable_rawPrefixTapeWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixTapeWidth C) weightKeyEncoding encUnary :=
  (computable_rawEncryptionTapeWidth C valid).comp computable_rawPrefixInstructions

theorem computable_rawPrefixInputs (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixInputs C) weightKeyEncoding encUnary :=
  unary_add' (fst shapeEncoding rawPublicKeyEncoding).snd'.fst' (computable_rawPrefixTapeWidth C valid)

private theorem computable_rawPrefixSeedWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixSeedWidth C) weightKeyEncoding encUnary :=
  let shape := fst shapeEncoding rawPublicKeyEncoding
  unary_add' (computable_rawPrefixInputs C valid)
    (unary_mul' ((computable_seedBlockCount C).comp shape) ((computable_nativeLength C).comp shape))

private theorem computable_rawPrefixConstWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixConstWidth C) weightKeyEncoding encUnary :=
  unary_add' (computable_rawPrefixSeedWidth C valid) (const 2)

private theorem computable_rawPrefixShareWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixShareWidth C) weightKeyEncoding encUnary :=
  unary_add' (computable_rawPrefixConstWidth C valid)
    ((computable_extendedWidth C).comp (fst shapeEncoding rawPublicKeyEncoding))

private theorem computable_rawPrefixPowerWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixPowerWidth C) weightKeyEncoding encUnary :=
  unary_add' (computable_rawPrefixShareWidth C valid)
    ((computable_rawPowerBWidth C valid).comp (fst shapeEncoding rawPublicKeyEncoding))

private theorem computable_rawPrefixWeightInput (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixWeightInput C) weightKeyEncoding weightPrinterEncoding :=
  id'.prod ((computable_rawPrefixTapeWidth C valid).prod
    (unary_to_binary.comp (computable_rawPrefixSeedWidth C valid)))

theorem computable_rawPrefixSource (C : Configuration) (valid : C.Valid) :
    (rawPrefixSource C).Uniform (enc := weightKeyEncoding) := by
  let shape := fst shapeEncoding rawPublicKeyEncoding
  let width := unary_to_binary.comp (computable_rawPrefixPowerWidth C valid)
  let off := unary_to_binary.comp (computable_rawPrefixSeedWidth C valid)
  let len := (length_list rawWeightLocationEncoding).comp (computable_rawWeightLocations C)
  let weight := computable_rawPrefixWeightInput C valid
  let parent := fst weightKeyEncoding encNat
  let a := fst weightKeyEncoding rawPointerEncoding
  let pointer := (weight.prod width).comp a
  exact ⟨computable_rawPrefixInstructions, computable_rawPrefixWord,
    (computable_rawWeightStart C valid).comp ((id'.prod width).prod len), off,
    binary_add' off (const 1), computable_weightTapeAddress.comp
      ((weight.comp parent).prod (snd weightKeyEncoding encNat)),
    computable_rawInputShareWires C shape (unary_to_binary.comp (computable_rawPrefixConstWidth C valid)),
    (computable_rawPointerWire C valid).comp
      (pointer.prod (snd weightKeyEncoding rawPointerEncoding)), const [], const []⟩

theorem computable_rawPrefixSteps (C : Configuration) (valid : C.Valid) (Q : InputParity)
    (P : LevelPrograms) (hReduce : ComputableInPolyTime (fun a => (P.reduce a).code)
      ScalarArithmetic.parameterEncoding Boolean.encCode) (hSelectors : P.selectors.Printers) :
    ComputableInPolyTime (rawPrefixSteps C Q P) weightKeyEncoding (encList rawStepEncoding) := by
  let shape := fst shapeEncoding rawPublicKeyEncoding
  let wiring := (snd shapeEncoding rawPublicKeyEncoding).fst'
  let seed := (computable_seedRawSteps C valid).comp (shape.prod wiring)
  let share := (computable_shareRawSteps Q C).comp shape
  let power := (computable_rawPowerBSteps C valid P.reduce hReduce).comp
    (shape.prod (computable_rawPrefixWord 0))
  let weight := (computable_weightRawSteps C valid P.selectors hSelectors).comp
    (computable_rawPrefixWeightInput C valid)
  have early := listAppend' (listAppend' seed (const constantsRawSteps)) share
  have blocks := listAppend' (listAppend' early power) weight
  refine blocks.of_enc_eq ?_
  intro a
  simp only [rawPrefixSteps, Function.comp_apply]

set_option maxRecDepth 2048 in
theorem computable_rawPrefixPowerWires (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPrefixPowerWires C) weightKeyEncoding (encList encNat) := by
  let count := (computable_rawPowerBWidth C valid).comp (fst shapeEncoding rawPublicKeyEncoding)
  let a := fst weightKeyEncoding encUnary
  let i := snd weightKeyEncoding encUnary
  have address : ComputableInPolyTime (fun q : WeightKeyInput × ℕ => rawPrefixShareWidth C q.1 + q.2)
      (encProd weightKeyEncoding encUnary) encNat :=
    unary_to_binary.comp (unary_add' ((computable_rawPrefixShareWidth C valid).comp a) i)
  have indices := range.comp count
  have lookup := mapWithInput (encB := encNat) (f := fun a i => rawPrefixShareWidth C a + i) indices address
  refine lookup.of_enc_eq ?_
  intro a
  simp only [rawPrefixPowerWires, Function.comp_apply]

end Obfuscation.FE1.PublicWorkNetwork

end
