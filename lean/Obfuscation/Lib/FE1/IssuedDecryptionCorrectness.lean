module

public import Obfuscation.Defs.FE1.Scheme
import Obfuscation.Lib.FE1.HonestRootOpening
import Obfuscation.Lib.FE1.SchemeSetupDimensions
import Obfuscation.Lib.FE1.SchemeDecryptCodec
import Obfuscation.Lib.FE1.PublicWorkIssuedKey
import Obfuscation.Lib.FE1.OrderNativeEndpoint

/-!
Outside Lean: none.
Checks the native typed and serialized decryption endpoints on the result of
actual setup and encryption, for arbitrary tapes and every requested output arity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Sharing

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- The typed and word decryptors read the circuit evaluation on every honest tape. -/
theorem decrypt_issued_correct (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (setupTape tail encryptionTape : List Bool)
    (S : SetupPlan C I o)
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) setupTape = some S)
    (x : def_bits I.messageWidth) (E : EncryptionState C I) (same : E.pk = (S.issue tail).publicKey)
    (encrypted : encryptionState (S.issue tail).publicKey x encryptionTape = some E) :
    decryptKey (S.issue tail) (cast (congrArg (fun p : PublicKey C I => Ciphertext C I p.instructions)
      same) E.ciphertext) = some (evalCircuit f.val x) ∧
    decrypt C I o (S.issue tail).word E.ciphertext.word = evalCircuit f.val x := by
  let coins : SharingInputShares (C.extendedWidth I) (C.sharingIndex I) := fun u i =>
    bitValue (encryptionTape[C.padBits I + u.val * C.extendedWidth I + i.val]?.getD false)
  have placed : E.inputShares = sharingInputSplit (globalMessage x E.rawB) coins := by
    unfold encryptionState at encrypted
    dsimp only at encrypted
    rw [dite_eq_left (C.seedFits I valid)] at encrypted
    cases Option.some.inj encrypted
    rfl
  let H : OrderHonestState S := ⟨tail, E, same⟩
  have hPlan := publicWork_prepared_plan f setupTape prepared
  have hIns := publicWork_prepared_instructions valid shape f setupTape prepared
  obtain ⟨hArity, hGroup⟩ := prepared_rows_and_groups valid shape f setupTape prepared
  have hData := (prepared_layout_sharing_eq f setupTape prepared).2
  have hTyped := H.decryptKey_eq_layout valid shape (gridLog_pos_of_shape shape) hPlan hIns hArity hGroup hData
    x coins placed
  rw [prepared_layout_eval shape f setupTape prepared x] at hTyped
  exact ⟨hTyped, decrypt_word_eq_of_cast E.ciphertext same hTyped⟩

end Obfuscation.FE1

end
