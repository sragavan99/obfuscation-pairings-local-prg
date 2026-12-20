module

public import Obfuscation.Lib.FE1.PaddedNativeParserCiphertext
import Obfuscation.Lib.FE1.PaddedNativeParserPublicKey

/-!
Checks exact polynomial-time ciphertext prefix reading for arbitrary native
instructions. The reader returns the power matrix, the packed level words,
and the remaining input bits.
Outside Lean: cslib-frontier's binary integer conversion and polynomial-time
option and list composition; Lean's `List.map_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime ExpGarbling

abbrev RawCiphertext := List Bool × List (List Bool)

abbrev rawCiphertextEncoding : RawCiphertext ↪ List Bool := encProd encBits (encList encBits)

abbrev CiphertextInput := InstructionInput × List Bool

abbrev ciphertextInputEncoding : CiphertextInput ↪ List Bool := encProd instructionInputEncoding encBits

def readRawCiphertextPrefix (C : Configuration) (p : CiphertextInput) : Option (RawCiphertext × List Bool) := do
  let (powerB, tail) ← rawFixed (rawPowerBWidth C p.1.1) p.2
  let widths := List.ofFn fun t : Fin C.levels => exactRawCiphertextLevelWidth C p.1 t.val
  let (levels, rest) ← readKeyBlocks C.levels widths tail
  pure ((powerB, levels), rest)

theorem computable_readRawCiphertextPrefix (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (readRawCiphertextPrefix C) ciphertextInputEncoding
      (resultEncoding rawCiphertextEncoding) := by
  let input := ciphertextInputEncoding
  let field := encProd encBits encBits
  let fields := encProd (encList encBits) encBits
  let start := id' (encIn := input)
  have powerWidth := unary_to_binary.comp ((computable_rawPowerBWidth C valid).comp start.fst'.fst')
  have first := computable_readBinaryFixed.comp (powerWidth.prod start.snd')
  have widths : ComputableInPolyTime (fun p => List.ofFn fun t : Fin C.levels =>
      exactRawCiphertextLevelWidth C p t.val) instructionInputEncoding (encList encNat) := by
    refine (mapConst (List.finRange C.levels) (fun t _ =>
      computable_exactRawCiphertextLevelWidth C valid t.val)).of_enc_eq ?_
    intro p
    simp only [List.finRange, List.map_ofFn]
    rfl
  have arg := (widths.comp (fst input field).fst').prod (snd input field).snd'
  have next := (computable_readBinaryKeyBlocks C.levels).comp arg
  unfold readRawCiphertextPrefix
  apply computable_bindOption first
  apply computable_bindOption next
  have powerB := (fst (encProd input field) fields).snd'.fst'
  have levels := (snd (encProd input field) fields).fst'
  have rest := (snd (encProd input field) fields).snd'
  exact (optionSome _).comp ((powerB.prod levels).prod rest)

theorem readRawCiphertextPrefix_eq (C : Configuration) (I : Instance) (ins : InstructionList C.levels)
    (word : List Bool) :
    readRawCiphertextPrefix C (((I.security, I.messageWidth, I.functionCap), ins.raw), word) =
      (do
        let (powerB, tail) ← readFixed
          (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) word
        let (levels, rest) ← readFields C.levels (fun t => readFixed
          (PartialQuadWords.wordWidth C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t)
            (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t))) tail
        pure ((List.ofFn powerB, List.ofFn (fun t => List.ofFn (levels t))), rest)) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold readRawCiphertextPrefix
  simp only [rawPowerBWidth, hI, rawFixed_eq_readFixed, exactRawCiphertextLevelWidth_eq_native,
    readKeyBlocks_eq_readFields, mapParsed]
  cases head : readFixed (groupMatrixLength C.pairing (C.groupIndex I) .two 2
      (wB (C.scalarTapeWidth I))) word with
  | none => rfl
  | some a =>
    rcases a with ⟨powerB, tail⟩
    simp only [Option.map_some, bind, Option.bind_some]
    cases h : readFields C.levels (fun t => readFixed
        (PartialQuadWords.wordWidth C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t)
          (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t))) tail <;> rfl

end Obfuscation.FE1.PublicWorkNetwork

end
