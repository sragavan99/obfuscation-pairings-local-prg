module

public import Obfuscation.Lib.FE1.PaddedDecryptNativeRead
public import Obfuscation.Lib.FE1.PaddedWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Outside Lean: cslib-frontier's polynomial-time option, product, and
bit-list emptiness machines.
Checks native decryption's two full-word checks, including discarded
parses with a nonempty suffix.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork WordParser Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedDecryptCoreInput := (Shape × ℕ) × RawFunctionalKey × RawCiphertext
abbrev paddedDecryptCoreEncoding : PaddedDecryptCoreInput ↪ List Bool :=
  encProd (encProd shapeEncoding encUnary) (encProd rawFunctionalKeyEncoding rawCiphertextEncoding)

def paddedDecryptReadAfterKey (C : Configuration) (p : RawDecryptInput)
    (parsed : RawFunctionalKey × List Bool) : Option PaddedDecryptCoreInput := do
  guard parsed.2.isEmpty
  let sk := parsed.1
  let (ct, rest) ← readRawCiphertextPrefix C ((p.1.1, sk.1.2.1), p.2.2)
  guard rest.isEmpty
  pure (p.1, sk, ct)

def paddedDecryptParse (C : Configuration) (p : RawDecryptInput) : Option PaddedDecryptCoreInput := do
  let parsed ← readRawFunctionalKeyPrefix C (p.1, p.2.1)
  paddedDecryptReadAfterKey C p parsed

theorem paddedDecryptParse_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptParse C) rawDecryptEncoding (encSilentOption paddedDecryptCoreEncoding) := by
  let p := id' (encIn := rawDecryptEncoding)
  unfold paddedDecryptParse
  apply computable_bindOption ((computable_readRawFunctionalKeyPrefix C valid).comp (p.fst'.prod p.snd'.fst'))
  let payload := encProd rawDecryptEncoding (encProd rawFunctionalKeyEncoding encBits)
  let q := id' (encIn := payload)
  let shape := q.fst'.fst'.fst'
  let ins := q.snd'.fst'.fst'.snd'.fst'
  let ct := q.fst'.snd'.snd'
  have hCt := (computable_readRawCiphertextPrefix C valid).comp ((shape.prod ins).prod ct)
  have accepted : ComputableInPolyTime (fun q : RawDecryptInput × (RawFunctionalKey × List Bool) => do
      let (ct, rest) ← readRawCiphertextPrefix C ((q.1.1.1, q.2.1.1.2.1), q.1.2.2)
      guard rest.isEmpty
      pure (q.1.1, q.2.1, ct)) payload (encSilentOption paddedDecryptCoreEncoding) := by
    apply computable_bindOption hCt
    let r := id' (encIn := encProd payload (encProd rawCiphertextEncoding encBits))
    let args := r.fst'.fst'.fst'
    let sk := r.fst'.snd'.fst'
    let ct := r.snd'.fst'
    let empty := bitsIsEmpty.comp r.snd'.snd'
    refine (empty.ite ((optionSome paddedDecryptCoreEncoding).comp (args.prod (sk.prod ct))) (const none)).of_enc_eq ?_
    intro r
    rcases r with ⟨_, _, rest⟩
    cases rest <;> rfl
  refine ((bitsIsEmpty.comp q.snd'.snd').ite accepted (const none)).of_enc_eq ?_
  intro q
  rcases q with ⟨p, sk, rest⟩
  cases rest <;> rfl

theorem paddedDecryptParse_eq (C : Configuration) (I : Instance) (o : ℕ) (key ct : List Bool) :
    paddedDecryptParse C (((I.security, I.messageWidth, I.functionCap), o), key, ct) = (do
      let (sk, rest) ← FunctionalKey.read C I o key
      guard rest.isEmpty
      let (packed, rest) ← readPackedDecryptCiphertext sk ct
      guard rest.isEmpty
      pure (((I.security, I.messageWidth, I.functionCap), o), rawFunctionalKey sk,
        List.ofFn packed.1, List.ofFn (fun t => List.ofFn (packed.2 t)))) := by
  unfold paddedDecryptParse
  rw [readRawFunctionalKeyPrefix_eq]
  cases readKey : FunctionalKey.read C I o key with
  | none => simp only [mapParsed, readKey, Option.map_none, bind, Option.bind_none]
  | some result =>
    rcases result with ⟨sk, suffix⟩
    cases suffix with
    | cons bit suffix =>
      simp only [mapParsed, readKey, Option.map_some, bind, Option.bind_some, paddedDecryptReadAfterKey,
        List.isEmpty_cons, guard, Bool.false_eq_true, ite_false]
      rfl
    | nil =>
      simp only [mapParsed, readKey, Option.map_some, bind, Option.bind_some, List.isEmpty_nil, guard, ite_true,
        Option.pure_def, paddedDecryptReadAfterKey]
      change Option.bind (readRawCiphertextPrefix C (((I.security, I.messageWidth, I.functionCap),
        sk.publicKey.instructions.raw), ct)) _ = _
      rw [readRawCiphertextPrefix_eq_packed]
      cases readCt : readPackedDecryptCiphertext sk ct <;> simp only [mapParsed, readCt, Option.map_none,
        Option.map_some, Option.bind_none, Option.bind_some]

end Obfuscation.FE1

end
