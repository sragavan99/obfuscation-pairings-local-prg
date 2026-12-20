module

public import Obfuscation.Defs.FE1.Decrypt
import Obfuscation.Lib.FE1.NativeCiphertextRead
import Obfuscation.Lib.FE1.NativeReadLaw
import Obfuscation.Lib.FE1.SchemeLayoutRead

/-!
Outside Lean: none.
Checks that word-level decryption calls the typed decryptor on the issued layout and exactly the supplied ciphertext.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

theorem Ciphertext.cast_word {a b : PublicKey C I} (same : a = b) (ct : Ciphertext C I a.instructions) :
    (cast (congrArg (fun p : PublicKey C I => Ciphertext C I p.instructions) same) ct).word = ct.word := by
  subst b
  rfl

theorem decrypt_word_eq_getD (key : FunctionalKey C I o) (ct : Ciphertext C I key.publicKey.instructions) :
    decrypt C I o key.word ct.word = (decryptKey key ct).getD (fun _ => false) := by
  have hKey : FunctionalKey.read C I o key.word = some (key, []) := by
    simpa only [List.append_nil] using key.read_word [] (readLayoutWord_layoutWord key.layout)
  have hCt : Ciphertext.read C I key.publicKey.instructions ct.word = some (ct, []) := by
    simpa only [List.append_nil] using ct.read_word []
  simp only [decrypt, hKey, hCt, bind, Option.bind_some, List.isEmpty_nil, guard, ite_true,
    Option.pure_def]

theorem decrypt_word_eq_of_cast {key : FunctionalKey C I o} {pk : PublicKey C I}
    (ct : Ciphertext C I pk.instructions) (same : pk = key.publicKey) {output : def_bits o}
    (typed : decryptKey key
      (cast (congrArg (fun p : PublicKey C I => Ciphertext C I p.instructions) same) ct) = some output) :
    decrypt C I o key.word ct.word = output := by
  have hWord := Ciphertext.cast_word same ct
  rw [← hWord, decrypt_word_eq_getD, typed, Option.getD_some]

end Obfuscation.FE1

end
