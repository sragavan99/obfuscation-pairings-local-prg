module

public import Obfuscation.Defs.FE1.Padded
public import Obfuscation.Lib.FE1.PaddedNativeParserFunctionalKey
public import Obfuscation.Lib.FE1.PaddedNativeParserCiphertext
public import Obfuscation.Lib.FE1.TerminalSelectorWords
import Obfuscation.Lib.FE1.PaddedEncryptGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
Outside Lean: cslib-frontier's polynomial-time slicing, arithmetic, and
option composition rules, and `BitString`/list conversion equations.
Checks that a polynomial-time word reader implements the frozen padded selective-view map on every input.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib WordParser Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedViewAdvice := Shape × (ℕ × ℕ) × (ℕ × ℕ × ℕ)

abbrev paddedViewAdviceEncoding : PaddedViewAdvice ↪ List Bool :=
  encProd shapeEncoding (encProd (encProd encUnary encUnary) (encProd encUnary (encProd encUnary encUnary)))

abbrev PaddedViewInput := PaddedViewAdvice × List Bool

abbrev paddedViewInputEncoding : PaddedViewInput ↪ List Bool := encProd paddedViewAdviceEncoding encBits

theorem computable_padFunctionalKey {α : Type} {enc : α ↪ List Bool}
    {cap : α → ℕ} {word : α → List Bool} (hc : ComputableInPolyTime cap enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun p => padFunctionalKey (cap p) (word p)) enc encBits := by
  have width := (unary_clog_const 2).comp (unary_add' hc (const 1))
  have size := unary_to_binary.comp (length_bits.comp hw)
  exact ComputableInPolyTime.bitsAppend (computable_pairingNatWord width size) (terminalReadWord_polyTime hc (const 0) hw)

def paddedViewFields (C : Configuration) (p : PaddedViewInput) (publicKey : RawPublicKey × List Bool)
    (ciphertext : List Bool) : List Bool :=
  let tail := publicKey.2
  let ctWidth := exactRawCiphertextWidth C (p.1.1, publicKey.1.2.1)
  let pk := p.2.take (p.2.length - tail.length)
  let sk := tail.take (tail.length - ciphertext.length)
  let ct := ciphertext.take ctWidth
  let keyBound := p.1.2.1.2
  let (pkLen, keyLen, ctLen) := p.1.2.2
  terminalReadWord pkLen 0 pk ++ terminalReadWord keyLen 0 (padFunctionalKey keyBound sk) ++
    terminalReadWord ctLen 0 ct

def paddedViewWord (C : Configuration) (p : PaddedViewInput) : List Bool :=
  (readRawPublicKeyPrefix C (p.1.1, p.2)).elim [] fun pub =>
    (readRawFunctionalKeyPrefix C ((p.1.1, p.1.2.1.1), pub.2)).elim [] fun key =>
      paddedViewFields C p pub key.2

theorem computable_paddedViewWord (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedViewWord C) paddedViewInputEncoding encBits := by
  let input := paddedViewInputEncoding
  let pub := encProd rawPublicKeyEncoding encBits
  let key := encProd rawFunctionalKeyEncoding encBits
  let afterPub := encProd input pub
  let afterKeys := encProd afterPub key
  have base := id' (encIn := input)
  have first := (computable_readRawPublicKeyPrefix C valid).comp (base.fst'.fst'.prod base.snd')
  have withPub := id' (encIn := afterPub)
  have second := (computable_readRawFunctionalKeyPrefix C valid).comp
    ((withPub.fst'.fst'.fst'.prod withPub.fst'.fst'.snd'.fst'.fst').prod withPub.snd'.snd')
  have data := id' (encIn := afterKeys)
  have params := data.fst'.fst'.fst'
  have whole := data.fst'.fst'.snd'
  have tail := data.fst'.snd'.snd'
  have ciphertext := data.snd'.snd'
  have instructions := data.fst'.snd'.fst'.snd'.fst'
  have ctWidth := (computable_exactRawCiphertextWidth C valid).comp (params.fst'.prod instructions)
  have pk := bitsTakeWithInput whole (unary_sub' (length_bits.comp whole) (length_bits.comp tail))
  have sk := bitsTakeWithInput tail (unary_sub' (length_bits.comp tail) (length_bits.comp ciphertext))
  have ct := bitsTakeBinary ctWidth ciphertext
  have paddedPK := terminalReadWord_polyTime params.snd'.snd'.fst' (const 0) pk
  have paddedSK := terminalReadWord_polyTime params.snd'.snd'.snd'.fst' (const 0)
    (computable_padFunctionalKey params.snd'.fst'.snd' sk)
  have paddedCT := terminalReadWord_polyTime params.snd'.snd'.snd'.snd' (const 0) ct
  have output := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend paddedPK paddedSK) paddedCT
  have body := optionElimWithInput (encC := encBits)
    (body := fun (p : PaddedViewInput × (RawPublicKey × List Bool)) (key : RawFunctionalKey × List Bool) =>
      paddedViewFields C p.1 p.2 key.2) second (const []) output
  unfold paddedViewWord
  apply optionElimWithInput first (const [])
  exact body

def paddedViewAdvice (I : Instance) (o cap : ℕ) (E : def_fe_1key I.security I.messageWidth I.functionCap o) :
    PaddedViewAdvice :=
  ((I.security, I.messageWidth, I.functionCap), (o, cap), (E.pkLen, E.keyLen, E.ctLen))

theorem paddedViewWord_eq (C : Configuration) (I : Instance) (o cap : ℕ)
    (E : def_fe_1key I.security I.messageWidth I.functionCap o) (word : List Bool) :
    BitString.ofList ((E.pkLen + E.keyLen) + E.ctLen) (paddedViewWord C (paddedViewAdvice I o cap E, word)) =
      padSelectiveWord C I o cap E word := by
  unfold paddedViewWord paddedViewAdvice padSelectiveWord
  simp only [readRawPublicKeyPrefix_eq, mapParsed]
  cases h₁ : PublicKey.read C I word with
  | none => rfl
  | some a =>
    rcases a with ⟨pk, tail⟩
    simp only [Option.map_some, Option.elim_some, bind, Option.bind_some, readRawFunctionalKeyPrefix_eq, mapParsed]
    cases h₂ : FunctionalKey.read C I o tail with
    | none => rfl
    | some a =>
      rcases a with ⟨sk, ciphertext⟩
      simp only [Option.map_some, Option.elim_some, Option.bind_some, paddedViewFields, rawPublicKey,
        exactRawCiphertextWidth_eq_native, Option.pure_def, terminalReadWord, tapeWord, List.drop_zero]
      rw [bitsAppend, bitsAppend, ← List.ofFn_fin_append, ← List.ofFn_fin_append, BitString.ofList_ofFn]

end Obfuscation.FE1.PublicWorkNetwork

end
