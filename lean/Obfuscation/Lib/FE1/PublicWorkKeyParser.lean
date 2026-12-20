module

public import Obfuscation.Lib.FE1.PublicWorkKeyFields
public import Obfuscation.Lib.FE1.PublicWorkKeyCounts
import Obfuscation.Lib.FE1.PublicWorkInstructionReadback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks the common polynomial-time public-key parser and exact parsing of
the native key, returning wiring blocks, instruction records and level words.
Outside Lean: cslib-frontier's polynomial-time list and option composition
rules and Lean's list-of-function and array length equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime

abbrev RawPublicKey := List (List Bool) × RawInstructions × List (List Bool)
abbrev rawPublicKeyEncoding : RawPublicKey ↪ List Bool :=
  encProd (encList encBits) (encProd rawInstructionsEncoding (encList encBits))

/-- The widths of the serialized quadratic public keys in level order. -/
def rawKeyLevelWidths (C : Configuration) (p : InstructionInput) : List ℕ :=
  List.ofFn fun t : Fin C.levels => rawLevelKeyWidth C p t.val

theorem computable_rawKeyLevelWidths (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawKeyLevelWidths C) instructionInputEncoding (encList encUnary) := by
  refine (mapConst (List.finRange C.levels) (fun t _ => computable_rawLevelKeyWidth C valid t.val)).of_enc_eq ?_
  intro p
  simp only [rawKeyLevelWidths, List.finRange, List.map_ofFn]
  rfl

/-- Parse the raw public key consumed by the uniform encryption printer. -/
def readRawPublicKey (C : Configuration) (p : PrinterInput) : Option RawPublicKey := do
  let (wirings, headTail) ← readRawKeyHead C p
  let (instructions, instructionTail) ← readRawInstructions headTail
  let (keys, rest) ← readKeyBlocks C.levels (rawKeyLevelWidths C (p.1, instructions)) instructionTail
  guard rest.isEmpty
  pure (wirings, instructions, keys)

theorem computable_readRawPublicKey (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (readRawPublicKey C) printerEncoding (encSilentOption rawPublicKeyEncoding) := by
  let head := encProd (encList encBits) encBits
  let instr := encProd rawInstructionsEncoding encBits
  let fields := encProd (encList encBits) encBits
  let afterHead := encProd printerEncoding head
  let afterInstr := encProd afterHead instr
  unfold readRawPublicKey
  apply computable_bindOption (computable_readRawKeyHead C)
  apply computable_bindOption (computable_readRawInstructions.comp (snd printerEncoding head).snd')
  have shape := (fst afterHead instr).fst'.fst'
  have r := (snd afterHead instr).fst'
  have widths := (computable_rawKeyLevelWidths C valid).comp (shape.prod r)
  have suffix := (snd afterHead instr).snd'
  apply computable_bindOption ((computable_readKeyBlocks C.levels).comp (widths.prod suffix))
  have headValue := (fst afterInstr fields).fst'.snd'.fst'
  have instructions := (fst afterInstr fields).snd'.fst'
  have keys := (snd afterInstr fields).fst'
  have rest := (snd afterInstr fields).snd'
  have accept := unary_beq (length_bits.comp rest) (const 0)
  have yes := (optionSome rawPublicKeyEncoding).comp (headValue.prod (instructions.prod keys))
  exact (accept.ite yes (const none)).of_enc_eq fun p => by
    rcases p with ⟨⟨⟨input, wirings, headTail⟩, instructions, instructionTail⟩, keys, rest⟩
    cases rest <;> rfl

theorem readRawPublicKey_word {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) :
    readRawPublicKey C ((I.security, I.messageWidth, I.functionCap), pk.word) =
      some (List.ofFn (List.ofFn ∘ pk.wirings), pk.instructions.raw,
        List.ofFn fun t => List.ofFn (pk.levels t)) := by
  rcases pk with ⟨wirings, ins, levels⟩
  change ins = P.instructions at hIns
  subst ins
  let ins := P.instructions
  let keys := (List.finRange C.levels).flatMap (fun t => List.ofFn (levels t))
  let shape := (I.security, I.messageWidth, I.functionCap)
  let widths (t : Fin C.levels) := quadPublicKeyLength C.pairing (C.groupIndex I)
    (ins.firstWidth (C := C) (I := I) t) (ins.secondWidth (C := C) (I := I) t)
  have hWidths : rawKeyLevelWidths C (shape, ins.raw) = List.ofFn widths := by
    unfold rawKeyLevelWidths
    congr 1
    funext t
    exact rawLevelKeyWidth_eq_native correct t
  have hFields : readKeyBlocks C.levels (List.ofFn widths) keys =
      some (List.ofFn fun t => List.ofFn (levels t), []) := by
    simpa only [keys, List.append_nil] using readKeyBlocks_word widths levels []
  have hHead := readRawKeyHead_word C I wirings (ins.word ++ keys)
  have hI := readRawInstructions_word ins keys
  change readRawPublicKey C (shape,
    I.word ++ (List.finRange (C.shares I)).flatMap (List.ofFn ∘ wirings) ++ ins.word ++ keys) = _
  unfold readRawPublicKey
  simp only [List.append_assoc] at hHead ⊢
  change readRawKeyHead C (shape, _) = _ at hHead
  rw [hHead]
  simp only [bind, Option.bind_some, hI, hWidths, hFields, List.isEmpty_nil, guard, ite_true, Option.pure_def]
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
