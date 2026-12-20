module

public import Obfuscation.Statements.lem_lengths
import Obfuscation.Lib.FE1.NativeLengthTape
import Obfuscation.Lib.FE1.NativeLengthWords
import Obfuscation.Lib.FE1.PublicWorkIssuedKey

/-!
Outside Lean: none.
Checks `lem:lengths` for native setup and encryption with their issued layout,
including the arity frame.
-/

public noncomputable section

namespace Obfuscation

open FE1

theorem lem_lengths : Statements.lem_lengths := by
  intro C I valid shape o f setupPrefix
  obtain ⟨S, prepared⟩ := prepareSetup_some valid shape f (List.ofFn setupPrefix)
  have hInstructions := publicWork_prepared_instructions valid shape f (List.ofFn setupPrefix) prepared
  refine ⟨S, prepared, S.plan.columns_eq_keyColumnsAt, hInstructions.tapeWidth_eq_bound.le, ?_⟩
  intro tail
  dsimp only
  rw [publicWork_setup_issue valid f setupPrefix S prepared (List.ofFn tail)]
  let key := S.issue (List.ofFn tail)
  change key.publicKey.word.length ≤ _ ∧ key.word.length ≤ _ ∧ _
  refine ⟨key.publicKey.word_length_eq_bound.le, key.word_length_eq_bound.le, ?_⟩
  intro x tape
  obtain ⟨E, _, same, hWord⟩ := publicWork_encrypt_issued valid S x (List.ofFn tail) (List.ofFn tape)
  rw [hWord, Ciphertext.word_length_eq_bound, same]
  exact le_rfl

end Obfuscation

end
