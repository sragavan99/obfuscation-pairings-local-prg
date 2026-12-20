module

public import Obfuscation.Defs.FE1.Padded
import Obfuscation.Lib.FE1.PublicWorkSetup
import Obfuscation.Lib.FE1.Padding
import Obfuscation.Lib.FE1.NativeLengthWords
import Obfuscation.Lib.FE1.NativeReadLaw
import Obfuscation.Lib.FE1.SchemeLayoutRead
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
Checks the padded enciphering and deciphering endpoints and the public
selective-view parser on an issued key and ciphertext.
Outside Lean: cslib-frontier's `BitString.ofFn_ofList_eq_take`,
`BitString.ofList_ofFn` and `BitString.ofList_take`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib

variable {C : Configuration} {I : Instance} {o : ℕ}

theorem ofFn_ofList_of_fit {word : List Bool} {width : ℕ} (fit : word.length ≤ width) :
    List.ofFn (BitString.ofList width word) = word ++ List.replicate (width - word.length) false := by
  rw [BitString.ofFn_ofList_eq_take, List.take_append, List.take_of_length_le fit, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le ..)]

theorem take_ofFn_ofList_prefix {word : List Bool} {width : ℕ} (fit : word.length ≤ width) :
    (List.ofFn (BitString.ofList width word)).take word.length = word := by
  rw [ofFn_ofList_of_fit fit, List.take_left]

theorem ofFn_restrict {k n : ℕ} (fit : k ≤ n) (word : def_bits n) :
    List.ofFn (fun j : Fin k => word (Fin.castLE fit j)) = (List.ofFn word).take k := by
  refine List.ext_getElem (by simp [fit]) ?_
  intro i hi _
  simp only [List.getElem_ofFn, List.getElem_take]
  rfl

/-- A padded public key reaches the same native encryptor with the indicated tape prefix. -/
theorem paddedEncrypt_of_issued (key : FunctionalKey C I o) {pkWidth ctWidth : ℕ}
    (fit : key.publicKey.word.length ≤ pkWidth) (x : def_bits I.messageWidth) (tape : List Bool) :
    paddedEncrypt C I ctWidth (List.ofFn (BitString.ofList pkWidth key.publicKey.word)) x tape =
      BitString.ofList ctWidth (encrypt C I key.publicKey.word x
        (tape.take (key.publicKey.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)))) := by
  rw [ofFn_ofList_of_fit fit]
  simp only [paddedEncrypt, PublicKey.read_word, bind, Option.bind_some, Option.pure_def, Option.getD_some,
    feScheme]

theorem issuedCiphertext_length (valid : C.Valid) (S : SetupPlan C I o) (tail tape : List Bool)
    (x : def_bits I.messageWidth) :
    (encrypt C I (S.issue tail).publicKey.word x tape).length =
      Ciphertext.wordWidth C I S.plan.instructions := by
  obtain ⟨E, _, hKey, hCt⟩ := publicWork_encrypt_issued valid S x tail tape
  rw [hCt, E.ciphertext.word_length_eq_width, hKey]
  rfl

/-- A padded ciphertext and an unframed issued key give the native decryptor the original words. -/
theorem paddedDecrypt_of_issued (key : FunctionalKey C I o) {keyBound ctWidth : ℕ} {word : List Bool}
    (keyFit : key.word.length ≤ keyBound)
    (hLength : word.length = Ciphertext.wordWidth C I key.publicKey.instructions)
    (ctFit : word.length ≤ ctWidth) :
    paddedDecrypt C I o keyBound (padFunctionalKey keyBound key.word)
        (List.ofFn (BitString.ofList ctWidth word)) = decrypt C I o key.word word := by
  have hKey : FunctionalKey.read C I o key.word = some (key, []) := by
    simpa only [List.append_nil] using key.read_word [] (readLayoutWord_layoutWord key.layout)
  simp only [paddedDecrypt, read_padFunctionalKey keyFit, hKey, bind, Option.bind_some, List.isEmpty_nil,
    guard, ite_true, Option.pure_def, Option.getD_some, feScheme, ← hLength,
    take_ofFn_ofList_prefix ctFit]

/-- Pad the three fields presented by the native selective game. -/
def paddedIssuedView (E : def_fe_1key I.security I.messageWidth I.functionCap o) (keyBound : ℕ)
    (key : FunctionalKey C I o) (ciphertext : List Bool) : def_bits ((E.pkLen + E.keyLen) + E.ctLen) :=
  bitsAppend (bitsAppend (BitString.ofList E.pkLen key.publicKey.word)
    (BitString.ofList E.keyLen (padFunctionalKey keyBound key.word)))
    (BitString.ofList E.ctLen ciphertext)

theorem padSelectiveWord_of_issued (E : def_fe_1key I.security I.messageWidth I.functionCap o) (keyBound : ℕ)
    (key : FunctionalKey C I o) (ciphertext suffix : List Bool)
    (lengthCt : ciphertext.length = Ciphertext.wordWidth C I key.publicKey.instructions) :
    padSelectiveWord C I o keyBound E (key.publicKey.word ++ key.word ++ ciphertext ++ suffix) =
      paddedIssuedView E keyBound key ciphertext := by
  let remainder := ciphertext ++ suffix
  have hPublic := key.publicKey.read_word (key.word ++ remainder)
  have hSecret := key.read_word remainder (readLayoutWord_layoutWord key.layout)
  have hWidth := List.length_append (as := key.publicKey.word) (bs := key.word ++ remainder)
  have hTake₁ :
      (key.publicKey.word ++ (key.word ++ remainder)).take
        ((key.publicKey.word ++ (key.word ++ remainder)).length - (key.word ++ remainder).length) =
          key.publicKey.word := by
    rw [hWidth, Nat.add_sub_cancel, List.take_left]
  have hTake₂ : (key.word ++ remainder).take ((key.word ++ remainder).length - remainder.length) =
      key.word := by
    rw [List.length_append, Nat.add_sub_cancel, List.take_left]
  have hTake₃ : remainder.take (Ciphertext.wordWidth C I key.publicKey.instructions) = ciphertext := by
    rw [← lengthCt, List.take_left]
  simp only [List.append_assoc]
  change padSelectiveWord C I o keyBound E (key.publicKey.word ++ (key.word ++ remainder)) = _
  simp only [padSelectiveWord, hPublic, hSecret, bind, Option.bind_some, Option.pure_def,
    hTake₁, hTake₂, hTake₃, paddedIssuedView]

end Obfuscation.FE1

end
