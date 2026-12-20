module

public import Obfuscation.Lib.FE1.PaddedEncryptNative
public import Obfuscation.Defs.FE1.Padded
import Obfuscation.Lib.FE1.NativeReadLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
Outside Lean: cslib-frontier's polynomial-time option composition and
bounded slicing, and `BitString.ofList_ofFn`.
Checks uniform polynomial-time encryption on every public-key word at a
valid configuration, with both native and padded parser conventions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime WordParser

def exactCipherInput (C : Configuration) (allowTail : Bool) (p : RunnerInput) (key : RawPublicKey) :
    PaddedEncryptInput :=
  let x := terminalReadWord p.1.2.1 0 p.2.2.1
  let tape := if allowTail then p.2.2.2.take (exactRawEncryptionTapeWidth C (p.1, key.2.1)) else p.2.2.2
  (p.1, key, x, tape)

private abbrev exactKeyResultEncoding : (RawPublicKey × List Bool) ↪ List Bool :=
  encProd rawPublicKeyEncoding encBits

private theorem computable_exactCipherInput (C : Configuration) (valid : C.Valid) (allowTail : Bool) :
    ComputableInPolyTime (fun p : RunnerInput × (RawPublicKey × List Bool) => exactCipherInput C allowTail p.1 p.2.1)
      (encProd runnerEncoding exactKeyResultEncoding) paddedEncryptInputEncoding := by
  let p := fst runnerEncoding exactKeyResultEncoding
  let key := (snd runnerEncoding exactKeyResultEncoding).fst'
  have x := terminalReadWord_polyTime p.fst'.snd'.fst' (const 0) p.snd'.snd'.fst'
  have tape := p.snd'.snd'.snd'
  cases allowTail
  · exact p.fst'.prod (key.prod (x.prod tape))
  · have length := (computable_exactRawEncryptionTapeWidth C valid).comp (p.fst'.prod key.snd'.fst')
    exact p.fst'.prod (key.prod (x.prod (bitsTakeBinary length tape)))

def runExactEncryption (C : Configuration) (allowTail : Bool) (p : RunnerInput) : List Bool :=
  (readRawPublicKeyPrefix C (p.1, p.2.1)).elim [] fun result =>
    if allowTail || result.2.isEmpty then paddedCipherWord C (exactCipherInput C allowTail p result.1) else []

private theorem computable_runExactEncryption (C : Configuration) (valid : C.Valid) (allowTail : Bool) :
    ComputableInPolyTime (runExactEncryption C allowTail) runnerEncoding encBits := by
  let h := id' (encIn := runnerEncoding)
  have read := (computable_readRawPublicKeyPrefix C valid).comp (h.fst'.prod h.snd'.fst')
  let result := snd runnerEncoding exactKeyResultEncoding
  have raw := (computable_paddedCipherWord C valid).comp (computable_exactCipherInput C valid allowTail)
  have tailEmpty := unary_beq (length_bits.comp result.snd') (const 0)
  have body : ComputableInPolyTime (fun a : RunnerInput × (RawPublicKey × List Bool) =>
      if allowTail || a.2.2.isEmpty then paddedCipherWord C (exactCipherInput C allowTail a.1 a.2.1) else [])
      (encProd runnerEncoding exactKeyResultEncoding) encBits := by
    cases allowTail
    · refine (tailEmpty.ite raw (const [])).of_enc_eq ?_
      rintro ⟨p, key, rest⟩
      cases rest <;> rfl
    · exact raw
  exact optionElimWithInput (body := fun (p : RunnerInput) result =>
    if allowTail || result.2.isEmpty then paddedCipherWord C (exactCipherInput C allowTail p result.1) else [])
    read (const []) body

/-- The native wrapper rejects a key with an unconsumed suffix. -/
def runExactNativeEncryption (C : Configuration) : RunnerInput → List Bool :=
  runExactEncryption C false

theorem computable_runExactNativeEncryption (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (runExactNativeEncryption C) runnerEncoding encBits :=
  computable_runExactEncryption C valid false

/-- The padded wrapper uses the key prefix and truncates to its exact native tape width. -/
def runExactPaddedSource (C : Configuration) : RunnerInput → List Bool :=
  runExactEncryption C true

theorem computable_runExactPaddedSource (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (runExactPaddedSource C) runnerEncoding encBits :=
  computable_runExactEncryption C valid true

private theorem paddedCipherWord_native (C : Configuration) (valid : C.Valid) (I : Instance)
    (word : List Bool) (x : def_bits I.messageWidth) (tape : List Bool) (key : PublicKey C I)
    (read : PublicKey.read C I word = some (key, [])) :
    paddedCipherWord C (paddedCipherInputOf C I key x tape) = encrypt C I word x tape := by
  unfold encrypt
  simp only [read, bind, Option.bind_some, guard, List.isEmpty_nil, ite_true]
  cases h : encryptionState key x tape with
  | none => simp [encryptionState, dite_eq_left (C.seedFits I valid)] at h
  | some E =>
    simpa only [Option.bind_some, Option.pure_def, Option.getD_some] using paddedCipherWord_eq valid key x tape h

private theorem exactCipherInput_ofNative (C : Configuration) (I : Instance) (allowTail : Bool) (word : List Bool)
    (key : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool) :
    exactCipherInput C allowTail ((I.security, I.messageWidth, I.functionCap), word, List.ofFn x, tape)
      (rawPublicKey key) =
      paddedCipherInputOf C I key x
        (if allowTail then tape.take (key.instructions.tapeWidth C.pairing (C.groupIndex I)
          (C.scalarTapeWidth I)) else tape) := by
  simp only [exactCipherInput, terminalReadWord, tapeWord, List.drop_zero, BitString.ofList_ofFn,
    paddedCipherInputOf, rawPublicKey]
  exact congrArg (fun r => ((I.security, I.messageWidth, I.functionCap), rawPublicKey key, List.ofFn x, r))
    (by cases allowTail <;> simp only [Bool.false_eq_true, ite_false, ite_true, exactRawEncryptionTapeWidth_eq])

set_option maxHeartbeats 1000000 in
theorem runExactNativeEncryption_eq (C : Configuration) (valid : C.Valid) (I : Instance)
    (pk : List Bool) (x : def_bits I.messageWidth) (tape : List Bool) :
    runExactNativeEncryption C ((I.security, I.messageWidth, I.functionCap), pk, List.ofFn x, tape) =
      encrypt C I pk x tape := by
  unfold runExactNativeEncryption runExactEncryption
  dsimp only
  simp only [readRawPublicKeyPrefix_eq, mapParsed]
  cases read : PublicKey.read C I pk with
  | none => simp [read, encrypt]
  | some output =>
    rcases output with ⟨key, rest⟩
    cases rest with
    | nil =>
      simp only [Option.map_some, Option.elim_some, Bool.false_or, List.isEmpty_nil, ite_true]
      rw [exactCipherInput_ofNative]
      exact paddedCipherWord_native C valid I pk x tape key read
    | cons bit rest =>
      simp only [Option.map_some, Option.elim_some, Bool.false_or, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, encrypt, read, bind, Option.bind_some, guard]
      rfl

set_option maxHeartbeats 1000000 in
theorem runExactPaddedSource_eq (C : Configuration) (valid : C.Valid) (I : Instance) (width : ℕ)
    (pk : List Bool) (x : def_bits I.messageWidth) (tape : List Bool) :
    BitString.ofList width (runExactPaddedSource C ((I.security, I.messageWidth, I.functionCap), pk, List.ofFn x, tape)) =
      paddedEncrypt C I width pk x tape := by
  unfold runExactPaddedSource runExactEncryption paddedEncrypt
  dsimp only
  simp only [readRawPublicKeyPrefix_eq, mapParsed]
  cases read : PublicKey.read C I pk with
  | none => rfl
  | some output =>
    rcases output with ⟨key, rest⟩
    simp only [Option.map_some, Option.elim_some, Bool.true_or, ite_true, bind, Option.bind_some,
      Option.pure_def, Option.getD_some, feScheme]
    rw [exactCipherInput_ofNative]
    apply congrArg (BitString.ofList width)
    have reread := key.read_word []
    simp only [List.append_nil] at reread
    exact paddedCipherWord_native C valid I key.word x _ key reread

end Obfuscation.FE1.PublicWorkNetwork

end
