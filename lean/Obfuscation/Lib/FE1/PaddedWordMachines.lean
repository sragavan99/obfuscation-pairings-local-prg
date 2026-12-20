module

public import Obfuscation.Lib.FE1.PaddedMachineCircuits
public import Obfuscation.Lib.FE1.PaddedNativeParserFunctionalKey
public import Obfuscation.Lib.FE1.PaddedNativeParserCiphertext
import Obfuscation.Lib.FE1.PaddedEncryptTape
import Obfuscation.Lib.FE1.PublicWorkMachine
import Obfuscation.Lib.FE1.SymmetricUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
Checks exact fixed-width wrappers for the uniform native setup, public
encryption, and decryption word machines, including invalid key frames.
Outside Lean: cslib-frontier's polynomial-time list slicing, option
composition, arithmetic on binary and unary naturals, and the bit-list
value equation `BitString.lsbValue_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib WordParser Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

theorem paddedJointMachine_spec (C : Configuration) (valid : C.Valid) (A : ℕ)
    (key tail : Polynomial ℕ) (native : PaddedJointInput → List Bool × List Bool)
    (exactNative : ∀ (I : Instance), C.ValidInstance I →
      ∀ o (f : BoundedCircuit I.functionCap I.messageWidth o) tape,
        native ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f), tape) =
          setup C I o (List.ofFn (def_code f)) tape) :
    ∀ p, C.ValidInstance (paddedInstance p) →
      ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tail p)),
        let raw := setup C (paddedInstance p) p.2.2.2 (List.ofFn (def_code f)) (List.ofFn j)
        paddedJointMachine C A key native (p, List.ofFn (def_code f), List.ofFn j) =
          (List.ofFn (BitString.ofList (paddedWidth C A p) raw.1), padFunctionalKey (key.eval (paddedJointScale p)) raw.2) := by
  intro p shape f tape
  rw [paddedJointMachine_eq C valid]
  rcases p with ⟨mu, N, tau, o⟩
  exact congrArg (fun word =>
    (List.ofFn (BitString.ofList (paddedWidth C A (mu, N, tau, o)) word.1),
      padFunctionalKey (key.eval (paddedJointScale (mu, N, tau, o))) word.2))
    (exactNative ⟨mu, N, tau⟩ shape o f (List.ofFn tape))

def paddedEncryptMachine (C : Configuration) (A : ℕ) (source : RunnerInput → List Bool)
    (p : PaddedEncryptInput) : List Bool :=
  List.ofFn (BitString.ofList (paddedWidth C A p.1) (source ((p.1.1, p.1.2.1, p.1.2.2.1), p.2)))

theorem paddedEncryptMachine_polyTime (C : Configuration) (valid : C.Valid) (A : ℕ)
    {source : RunnerInput → List Bool} (h : ComputableInPolyTime source runnerEncoding encBits) :
    ComputableInPolyTime (paddedEncryptMachine C A source) paddedEncryptInputEncoding encBits := by
  let p := id' (encIn := paddedEncryptInputEncoding)
  have shape := p.fst'.fst'.prod (p.fst'.snd'.fst'.prod p.fst'.snd'.snd'.fst')
  exact bitWordOfLength_polyTime ((paddedWidth_polyTime C valid A).comp p.fst') (h.comp (shape.prod p.snd'))

theorem paddedEncryptMachine_spec (C : Configuration) (A : ℕ) (source : RunnerInput → List Bool)
    (exactSource : ∀ (I : Instance) w pk (x : def_bits I.messageWidth) tape,
      BitString.ofList w (source ((I.security, I.messageWidth, I.functionCap), pk, List.ofFn x, tape)) =
        paddedEncrypt C I w pk x tape) :
    ∀ p, C.ValidInstance (paddedInstance p) →
      ∀ (pk : def_bits (paddedWidth C A p)) (x : def_bits p.2.1) (r : def_bits (paddedWidth C A p)),
        paddedEncryptMachine C A source (p, List.ofFn pk, List.ofFn x, List.ofFn r) =
          List.ofFn (paddedEncrypt C (paddedInstance p) (paddedWidth C A p) (List.ofFn pk) x (List.ofFn r)) := by
  intro p _ pk x r
  exact congrArg List.ofFn (exactSource (paddedInstance p) (paddedWidth C A p) (List.ofFn pk) x (List.ofFn r))

abbrev RawDecryptInput := (Shape × ℕ) × List Bool × List Bool

abbrev rawDecryptEncoding : RawDecryptInput ↪ List Bool :=
  encProd (encProd shapeEncoding encUnary) (encProd encBits encBits)

def readFunctionalKeyFrame (p : ℕ × List Bool) : Option (List Bool) := do
  let (field, payload) ← rawFixed (functionalKeyLengthWidth p.1) p.2
  let length := ofBits field
  guard (payload.length = p.1 ∧ length ≤ p.1)
  pure (payload.take length)

private theorem readFunctionalKeyFrame_eq (cap : ℕ) (word : List Bool) :
    readFunctionalKeyFrame (cap, word) = readPaddedFunctionalKey cap word := by
  unfold readFunctionalKeyFrame readPaddedFunctionalKey
  rw [rawFixed_eq_readFixed]
  simp only [mapParsed]
  cases h : readFixed (functionalKeyLengthWidth cap) word with
  | none => rfl
  | some a =>
    rcases a with ⟨field, payload⟩
    simp only [Option.map_some, bind, Option.bind_some, ofBits, ← BitString.lsbValue_eq_foldr_bit,
      BitString.lsbValue_ofFn, OpenPower.unsigned]

private theorem readFunctionalKeyFrame_polyTime :
    ComputableInPolyTime readFunctionalKeyFrame (encProd encUnary encBits) (encOption encBits) := by
  let frame := encProd encUnary encBits
  let bits := encProd encBits encBits
  let base := id' (encIn := frame)
  have width := (unary_clog_const 2).comp (unary_add' base.fst' (const 1))
  have split := computable_readBinaryFixed.comp ((unary_to_binary.comp width).prod base.snd')
  have cap := (fst frame bits).fst'
  have payload := (snd frame bits).snd'
  have length := bitsToNat.comp (snd frame bits).fst'
  have eqCap := unary_decide_eq (length_bits.comp payload) cap
  have fit := binary_le' length (unary_to_binary.comp cap)
  have value := bitsTakeBinary length payload
  unfold readFunctionalKeyFrame
  apply computable_bindOption split
  refine (eqCap.ite (fit.ite ((optionSome _).comp value) (const none)) (const none)).of_enc_eq ?_
  intro p
  by_cases h : p.2.2.length = p.1.1 <;> by_cases fit : ofBits p.2.1 ≤ p.1.1 <;>
    simp [h, fit, guard, Option.pure_def]

def paddedDecryptPayload (C : Configuration) (native : RawDecryptInput → List Bool)
    (p : PaddedDecryptInput) (raw : List Bool) : Option (List Bool) := do
  let shape : Shape := (p.1.1, p.1.2.1, p.1.2.2.1)
  let o := p.1.2.2.2
  let (sk, rest) ← readRawFunctionalKeyPrefix C ((shape, o), raw)
  guard rest.isEmpty
  let width := exactRawCiphertextWidth C (shape, sk.1.2.1)
  pure (native ((shape, o), raw, p.2.2.take width))

def paddedDecryptMachine (C : Configuration) (key : Polynomial ℕ) (native : RawDecryptInput → List Bool)
    (p : PaddedDecryptInput) : List Bool :=
  let output := (readFunctionalKeyFrame (key.eval (paddedJointScale p.1), p.2.1)).bind
    (paddedDecryptPayload C native p)
  output.getD (List.replicate p.1.2.2.2 false)

theorem paddedDecryptMachine_polyTime (C : Configuration) (valid : C.Valid) (key : Polynomial ℕ)
    {native : RawDecryptInput → List Bool} (time : ComputableInPolyTime native rawDecryptEncoding encBits) :
    ComputableInPolyTime (paddedDecryptMachine C key native) paddedDecryptInputEncoding encBits := by
  let input := paddedDecryptInputEncoding
  let base := id' (encIn := input)
  let outputWidth := base.fst'.snd'.snd'.snd'
  have cap := (computable_natPolynomial key).comp (paddedJointScale_polyTime.comp base.fst')
  have raw := readFunctionalKeyFrame_polyTime.comp (cap.prod base.snd'.fst')
  let parsed := encProd input encBits
  let p := fst input encBits
  have shape := p.fst'.fst'.prod (p.fst'.snd'.fst'.prod p.fst'.snd'.snd'.fst')
  have domain := shape.prod p.fst'.snd'.snd'.snd'
  have keyReader := (computable_readRawFunctionalKeyPrefix C valid).comp (domain.prod (snd input encBits))
  let keyResult := encProd rawFunctionalKeyEncoding encBits
  let info := id' (encIn := encProd parsed keyResult)
  have args := domain.comp info.fst'
  have ctWidth := (computable_exactRawCiphertextWidth C valid).comp (args.fst'.prod info.snd'.fst'.fst'.snd'.fst')
  have ct := bitsTakeBinary ctWidth info.fst'.fst'.snd'.snd'
  have run := time.comp (args.prod (info.fst'.snd'.prod ct))
  have empty := unary_decide_eq (length_bits.comp info.snd'.snd') (const 0)
  have runAccepted := empty.ite ((optionSome _).comp run) (const none)
  have body : ComputableInPolyTime (fun p => paddedDecryptPayload C native p.1 p.2) parsed (encOption encBits) := by
    unfold paddedDecryptPayload
    apply computable_bindOption keyReader
    refine runAccepted.of_enc_eq ?_
    intro p
    by_cases h : p.2.2 = [] <;> simp [h, Function.comp_def, guard, Option.pure_def]
  have accepted := computable_bindOption (g := paddedDecryptPayload C native) raw body
  refine (optionElimWithInput (body := fun _ w => w) accepted
    ((bitsReplicate false).comp outputWidth) (snd input encBits)).of_enc_eq ?_
  intro p
  unfold paddedDecryptMachine
  dsimp only [Function.comp_apply, id_eq]
  cases (readFunctionalKeyFrame (key.eval (paddedJointScale p.1), p.2.1)).bind
    (paddedDecryptPayload C native p) <;> rfl

theorem paddedDecryptMachine_spec (C : Configuration) (A : ℕ) (key : Polynomial ℕ)
    (native : RawDecryptInput → List Bool)
    (exactNative : ∀ I o sk ct, native (((I.security, I.messageWidth, I.functionCap), o), sk, ct) =
      List.ofFn (decrypt C I o sk ct)) :
    ∀ p, C.ValidInstance (paddedInstance p) →
      ∀ (sk : def_bits (paddedKeyWidth key p)) (ct : def_bits (paddedWidth C A p)),
        paddedDecryptMachine C key native (p, List.ofFn sk, List.ofFn ct) =
          List.ofFn (paddedDecrypt C (paddedInstance p) p.2.2.2 (key.eval (paddedJointScale p))
            (List.ofFn sk) (List.ofFn ct)) := by
  intro p _ sk ct
  unfold paddedDecryptMachine paddedDecrypt paddedDecryptPayload
  dsimp only
  rw [readFunctionalKeyFrame_eq]
  cases hFrame : readPaddedFunctionalKey (key.eval (paddedJointScale p)) (List.ofFn sk) with
  | none => simp
  | some raw =>
    let I := paddedInstance p
    let o := p.2.2.2
    have hRead := readRawFunctionalKeyPrefix_eq C I o raw
    simp only [bind, Option.bind_some]
    rw [hRead]
    cases parsed : FunctionalKey.read C I o raw with
    | none => simp [mapParsed, parsed]
    | some a =>
      rcases a with ⟨sk, rest⟩
      by_cases empty : rest = []
      · have rawWidth := exactRawCiphertextWidth_eq_native C I sk.publicKey.instructions
        have runs := exactNative I o raw ((List.ofFn ct).take
          (Ciphertext.wordWidth C I sk.publicKey.instructions))
        simp only [mapParsed, parsed, Option.map_some, Option.bind_some, empty, List.isEmpty_nil,
          guard, ite_true, Option.pure_def, Option.getD_some, rawFunctionalKey, rawPublicKey, feScheme]
        change native (((I.security, I.messageWidth, I.functionCap), o), raw,
          (List.ofFn ct).take (exactRawCiphertextWidth C ((I.security, I.messageWidth, I.functionCap),
            sk.publicKey.instructions.raw))) = _
        rw [rawWidth]
        exact runs
      · simp [mapParsed, parsed, empty, guard]

end Obfuscation.FE1

end
