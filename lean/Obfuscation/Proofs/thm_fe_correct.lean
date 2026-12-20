module

public import Obfuscation.Statements.thm_fe_correct
import Obfuscation.Lib.FE1.IssuedDecryptionCorrectness
import Obfuscation.Lib.FE1.PublicWorkSetup

/-!
Outside Lean: none.
Checks `thm:fe-correct` for every bounded circuit, message, and arbitrary setup
and encryption tapes. The native endpoint includes the logical arity-zero projection.
-/

@[expose] public section

namespace Obfuscation

open FE1

theorem thm_fe_correct : Statements.thm_fe_correct := by
  intro C I valid shape o f x setupTape encryptionTape
  obtain ⟨S, prepared⟩ := prepareSetup_some valid shape f setupTape
  let tail := setupTape.drop (C.setupPrefixWidth I)
  let key := S.issue tail
  have issued : setup C I o (List.ofFn (def_code f)) setupTape = (key.publicKey.word, key.word) := by
    simp only [setup, prepared, Option.map_some, Option.getD_some, key, tail]
  obtain ⟨E, encrypted, same, native⟩ := publicWork_encrypt_issued valid S x tail encryptionTape
  change decrypt C I o (setup C I o (List.ofFn (def_code f)) setupTape).2
      (encrypt C I (setup C I o (List.ofFn (def_code f)) setupTape).1 x encryptionTape) = _
  rw [issued]
  change decrypt C I o key.word (encrypt C I key.publicKey.word x encryptionTape) = _
  rw [show encrypt C I key.publicKey.word x encryptionTape = E.ciphertext.word from native]
  exact (decrypt_issued_correct valid shape f setupTape tail encryptionTape S prepared x E same encrypted).2

end Obfuscation

end
