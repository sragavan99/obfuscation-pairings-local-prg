module

public import Obfuscation.Lib.FE1.PaddedBudgetMachine
public import Obfuscation.Lib.FE1.PaddedEncryptionCode
public import Obfuscation.Lib.FE1.PublicWorkKeyParser
import Obfuscation.Lib.FE1.PaddedEndpoint
public import Obfuscation.Lib.FE1.PublicWorkTapeWidth
import Obfuscation.Lib.FE1.PublicWorkInstructionReadback
import Obfuscation.Lib.FE1.PublicWorkParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
Checks the uniform printer for the padded encryption circuit. It reads an issued public-key prefix, runs the native
code printer, and pads its code at the two exact public widths.
Outside Lean: cslib-frontier's option composition, list operations,
the circuit code decoder and `Circuit.ofCode_code`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Compiler
open PublicWorkNetwork WordParser

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- The printer is only specified on issued keys. It reads the native
prefix and the native tape width before invoking the native printer. -/
def paddedPrinterSource (C : Configuration) (p : PrinterInput) : Option (List Bool × ℕ) := do
  let (_, headTail) ← readRawKeyHead C p
  let (instructions, instructionTail) ← readRawInstructions headTail
  let (_, rest) ← readKeyBlocks C.levels (rawKeyLevelWidths C (p.1, instructions)) instructionTail
  pure (p.2.take (p.2.length - rest.length), rawEncryptionTapeWidth C (p.1, instructions))

theorem paddedPrinterSource_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedPrinterSource C) printerEncoding
      (encSilentOption (encProd encBits encUnary)) := by
  let head := encProd (encList encBits) encBits
  let instr := encProd rawInstructionsEncoding encBits
  let fields := encProd (encList encBits) encBits
  let afterHead := encProd printerEncoding head
  let afterInstr := encProd afterHead instr
  unfold paddedPrinterSource
  apply computable_bindOption (computable_readRawKeyHead C)
  apply computable_bindOption (computable_readRawInstructions.comp (snd printerEncoding head).snd')
  have shape := (fst afterHead instr).fst'.fst'
  have r := (snd afterHead instr).fst'
  have widths := (computable_rawKeyLevelWidths C valid).comp (shape.prod r)
  have suffix := (snd afterHead instr).snd'
  apply computable_bindOption ((computable_readKeyBlocks C.levels).comp (widths.prod suffix))
  have prev := fst afterInstr fields
  have source := prev.fst'.fst'.snd'
  have remaining := (snd afterInstr fields).snd'
  have consumed := bitsTakeWithInput source (unary_sub' (length_bits.comp source) (length_bits.comp remaining))
  have tape := (computable_rawEncryptionTapeWidth C valid).comp ((shape.prod r).comp prev)
  exact (optionSome (encProd encBits encUnary)).comp (consumed.prod tape)

theorem paddedPrinterSource_of_issued {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (suffix : List Bool) :
    paddedPrinterSource C ((I.security, I.messageWidth, I.functionCap), pk.word ++ suffix) =
      some (pk.word, pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) := by
  rcases pk with ⟨wirings, ins, levels⟩
  change ins = P.instructions at hIns
  subst ins
  let key : PublicKey C I := ⟨wirings, P.instructions, levels⟩
  let fields := (List.finRange C.levels).flatMap (fun t => List.ofFn (levels t))
  let shape := (I.security, I.messageWidth, I.functionCap)
  let widths (t : Fin C.levels) := quadPublicKeyLength C.pairing (C.groupIndex I)
    (P.instructions.firstWidth (C := C) (I := I) t)
    (P.instructions.secondWidth (C := C) (I := I) t)
  have hWidths : rawKeyLevelWidths C (shape, P.instructions.raw) = List.ofFn widths := by
    unfold rawKeyLevelWidths
    congr 1
    funext t
    exact rawLevelKeyWidth_eq_native correct t
  have hFields : readKeyBlocks C.levels (List.ofFn widths) (fields ++ suffix) =
      some (List.ofFn fun t => List.ofFn (levels t), suffix) := readKeyBlocks_word widths levels suffix
  have hHead := readRawKeyHead_word C I wirings (P.instructions.word ++ (fields ++ suffix))
  have hInstruction := readRawInstructions_word P.instructions (fields ++ suffix)
  have hHead' : readRawKeyHead C (shape, key.word ++ suffix) =
      some (List.ofFn (List.ofFn ∘ wirings), P.instructions.word ++ (fields ++ suffix)) := by
    simpa only [key, PublicKey.word, List.append_assoc] using hHead
  change paddedPrinterSource C (shape, key.word ++ suffix) = _
  simp only [paddedPrinterSource, hHead', bind, Option.bind_some, hInstruction, hWidths, hFields,
    Option.pure_def, List.length_append, Nat.add_sub_cancel, List.take_left]
  exact congrArg (fun tape => some (key.word, tape)) (rawEncryptionTapeWidth_eq_native correct)

abbrev PaddedPrinterInput := FEParameters × List Bool

abbrev paddedPrinterEncoding : PaddedPrinterInput ↪ List Bool := encProd feParameterEncoding encBits

def paddedPrinterInstance (p : FEParameters) : Shape := (p.1, p.2.1, p.2.2.1)

theorem paddedPrinterInstance_polyTime :
    ComputableInPolyTime paddedPrinterInstance feParameterEncoding shapeEncoding := by
  let p := id' (encIn := feParameterEncoding)
  exact p.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.fst')

/-- Construct the padded raw circuit directly from the native circuit code. -/
def paddedEncryptionPrinterCode (C : Configuration) (A : ℕ)
    (printNative : PrinterInput → List Bool) (p : PaddedPrinterInput) : RawCode :=
  let source := (paddedPrinterSource C (paddedPrinterInstance p.1, p.2)).getD ([], 0)
  let width := paddedBudgetWidth C.generator A 1 p.1
  let cap := paddedBudgetWidth C.generator A 5 p.1
  let code := projectCodeDecoder.decode (printNative (paddedPrinterInstance p.1, source.1))
  padEncryptionRawCode (p.1.2.1 + source.2) (p.1.2.1 + width) width cap code

theorem paddedEncryptionPrinterCode_polyTime (C : Configuration) (valid : C.Valid) (A : ℕ)
    {printNative : PrinterInput → List Bool}
    (hNative : ComputableInPolyTime printNative printerEncoding encBits) :
    ComputableInPolyTime (paddedEncryptionPrinterCode C A printNative) paddedPrinterEncoding Boolean.encCode := by
  let p := id' (encIn := paddedPrinterEncoding)
  have shape := paddedPrinterInstance_polyTime.comp p.fst'
  have source := optionGetDWithInput ((paddedPrinterSource_polyTime C valid).comp (shape.prod p.snd'))
    (const ([], 0))
  have native := computable_projectCodeDecoder.comp (hNative.comp (shape.prod source.fst'))
  have width := (paddedBudgetWidth_polyTime C.generator A 1).comp p.fst'
  have cap := (paddedBudgetWidth_polyTime C.generator A 5).comp p.fst'
  exact padEncryptionRawCode_polyTime (unary_add' p.fst'.snd'.fst' source.snd')
    (unary_add' p.fst'.snd'.fst' width) width cap native

theorem paddedEncryptionPrinterCode_of_issued (C : Configuration) (A : ℕ) {printNative : PrinterInput → List Bool}
    {P : PublicPlan C I} (correct : P.InstructionsCorrect) (pk : PublicKey C I)
    (hIns : pk.instructions = P.instructions)
    {ct : ℕ} (enc : def_circuit (I.messageWidth +
      pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) ct)
    (printed : printNative ((I.security, I.messageWidth, I.functionCap), pk.word) = circuitWord enc)
    (fit : pk.word.length ≤ paddedBudgetWidth C.generator A 1 (I.security, I.messageWidth, I.functionCap, o))
    (tapeFit : pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤
      paddedBudgetWidth C.generator A 1 (I.security, I.messageWidth, I.functionCap, o))
    (positive : 0 < I.messageWidth +
      paddedBudgetWidth C.generator A 1 (I.security, I.messageWidth, I.functionCap, o)) :
    let params := (I.security, I.messageWidth, I.functionCap, o)
    let width := paddedBudgetWidth C.generator A 1 params
    let cap := paddedBudgetWidth C.generator A 5 params
    paddedEncryptionPrinterCode C A printNative (params, List.ofFn (BitString.ofList width pk.word)) =
      (padEncryptionCircuit enc tapeFit width cap ⟨0, positive⟩).code := by
  dsimp only [paddedEncryptionPrinterCode, paddedPrinterInstance]
  rw [ofFn_ofList_of_fit fit, paddedPrinterSource_of_issued correct pk hIns, Option.getD_some, printed,
    circuitWord, Decoder.decode_enc]
  exact padEncryptionRawCode_eq enc tapeFit positive

end Obfuscation.FE1

end
