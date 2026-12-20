module

public import Obfuscation.Statements.def_fe_scheme
import Obfuscation.Lib.FE1.SchemeSetupDimensions
import Obfuscation.Lib.FE1.SchemeDecryptCodec
import Obfuscation.Lib.FE1.HonestDecryptionTraversal
import Obfuscation.Lib.FE1.PublicWorkIssuedKey

/-!
Outside Lean: none.
Checks def:fe-scheme's setup witnesses, issued words, and typed encryption and decryption endpoints.
-/

public noncomputable section

namespace Obfuscation

open FE1

theorem def_fe_scheme : Statements.def_fe_scheme := by
  intro C I valid shape
  refine ⟨I.sharingIndex_succ C.generator C.compression C.constants,
    I.routingWidth_eq C.generator C.compression C.constants, ?_⟩
  intro o f setupPrefix
  obtain ⟨S, prepared⟩ := prepareSetup_some valid shape f (List.ofFn setupPrefix)
  obtain ⟨hLayout, hSharing⟩ := prepared_layout_sharing_eq f (List.ofFn setupPrefix) prepared
  have hPlan := publicWork_prepared_plan f (List.ofFn setupPrefix) prepared
  have hInstructions := publicWork_prepared_instructions valid shape f (List.ofFn setupPrefix) prepared
  have hGroups := (prepared_rows_and_groups valid shape f (List.ofFn setupPrefix) prepared).2
  refine ⟨S, prepared, hLayout, ?_⟩
  intro tail
  refine ⟨publicWork_setup_issue valid f setupPrefix S prepared (List.ofFn tail), ?_⟩
  intro x tape
  obtain ⟨E, hState, same, hWord⟩ := publicWork_encrypt_issued valid S x (List.ofFn tail) (List.ofFn tape)
  let H : OrderHonestState S := ⟨List.ofFn tail, E, same⟩
  let key := S.issue H.setupTail
  have hSharingKey : sharingForLayout (C.formulaBound I) key.layout = some S.sharing := hSharing
  have hRoot : key.rootOutputs (publicPlan C I (C.rows I key.publicKey.wirings) S.hk) S.sharing
      H.issuedCiphertext = some (H.targetColumns ⟨0, S.hk⟩) := by
    change key.rootOutputs (publicPlan C I (C.rows I S.wirings) S.hk) S.sharing
      H.issuedCiphertext = _
    rw [← hPlan]
    exact H.rootOutputs_eq_targetColumns shape hPlan hInstructions hGroups
  have hTyped : ∃ output, decryptKey key H.issuedCiphertext = some output := by
    unfold decryptKey
    rw [dite_eq_left S.hk]
    simp only [hSharingKey, bind, Option.bind_some, hRoot]
    exact ⟨_, rfl⟩
  obtain ⟨output, typed⟩ := hTyped
  exact ⟨E, same, hState, hWord, output, typed, decrypt_word_eq_of_cast E.ciphertext same typed⟩

end Obfuscation

end
