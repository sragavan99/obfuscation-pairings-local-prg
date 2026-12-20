module

public import Obfuscation.Defs.FE1.SchemeWords
import Obfuscation.Lib.FE1.PublicWorkSizes
import Mathlib.Data.Fintype.Card

/-!
Outside Lean: Lean's `List.length_flatMap`, `List.length_ofFn`, `List.length_filterMap_eq_countP`,
and Mathlib's `Fin.sum_univ_def`, `List.toFinset_card_of_nodup`, `Finset.card_compl`,
and `Finset.sum_mul`.
Checks exact native public key, functional key and transmitted ciphertext lengths.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling

variable {C : Configuration} {I : Instance} {o : ℕ}

theorem PublicKey.word_length_eq_bound (pk : PublicKey C I) :
    let F := C.pairing
    let κ := C.groupIndex I
    let counts := pk.instructions.lengthChoice F κ (C.rootBlocks I) (C.rootColumns I)
    pk.word.length =
      counts.publicKeyBound I.word.length pk.instructions.word.length (C.shares I) (C.wiringWidth I)
        (F.descriptionLength κ) (F.elementLength .one κ) (F.elementLength .two κ) := by
  rw [PublicKey.word_length_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [LengthChoice.publicKeyBound, InstructionList.lengthChoice, quadPublicKeyLength, groupMatrixLength]
  ring

theorem FunctionalKey.word_length_eq_bound (key : FunctionalKey C I o) :
    let F := C.pairing
    let κ := C.groupIndex I
    let counts := key.publicKey.instructions.lengthChoice F κ (C.rootBlocks I) (C.rootColumns I)
    key.word.length = counts.functionalKeyBound key.publicKey.word.length key.layoutFrame.length
      (F.elementLength .two κ) := by
  dsimp only [FunctionalKey.word, LengthChoice.functionalKeyBound, InstructionList.lengthChoice]
  simp only [List.length_append, List.length_flatMap, List.length_ofFn]
  rw [← Fin.sum_univ_def]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change (_ * 3) * _ = _
  ring

namespace PartialQuadWords

private theorem easyOrder_length_eq {v : ℕ} (omissions : Finset (Fin v)) :
    (easyOrder omissions).length = v - omissions.card := by
  let easy : List (Fin v) := (List.finRange v).filter fun j => decide (j ∉ omissions)
  have hLen : (easyOrder omissions).length = easy.length := by
    simp only [easyOrder, List.length_filterMap_eq_countP, easy, List.countP_eq_length_filter]
    congr 2
    funext j
    by_cases h : j ∉ omissions <;> simp [h]
  have hSet : easy.toFinset = omissionsᶜ := by
    ext j
    simp [easy]
  rw [hLen, ← List.toFinset_card_of_nodup ((List.nodup_finRange v).filter _), hSet]
  simp [Finset.card_compl]

theorem word_length_eq_width {F : def_pairing} {κ u v : ℕ} {omissions : Finset (Fin v)}
    (level : PartialQuadWords F κ u v omissions) : level.word.length = wordWidth F κ u omissions := by
  simp only [word, wordWidth, List.length_append, List.length_flatMap, List.length_ofFn,
    Function.comp_def, List.map_const', List.sum_replicate, List.length_finRange]
  ring

end PartialQuadWords

theorem Ciphertext.word_length_eq_width {ins : InstructionList C.levels} (ct : Ciphertext C I ins) :
    ct.word.length = Ciphertext.wordWidth C I ins := by
  simp only [Ciphertext.word, ciphertextWord, List.length_append, List.length_flatMap, List.length_ofFn,
    ← Fin.sum_univ_def, Ciphertext.wordWidth]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact (ct.2 t).word_length_eq_width

theorem Ciphertext.word_length_eq_bound {ins : InstructionList C.levels} (ct : Ciphertext C I ins) :
    let F := C.pairing
    let κ := C.groupIndex I
    let counts := ins.lengthChoice F κ (C.rootBlocks I) (C.rootColumns I)
    ct.word.length = counts.ciphertextBound (wB (C.scalarTapeWidth I))
      (F.elementLength .one κ) (F.elementLength .two κ) := by
  simp only [Ciphertext.word_length_eq_width, Ciphertext.wordWidth, LengthChoice.ciphertextBound,
    InstructionList.lengthChoice, groupMatrixLength]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [PartialQuadWords.wordWidth, PartialQuadWords.easyOrder_length_eq]
  have hCard : (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t).card ≤
      ins.secondCount C.pairing (C.groupIndex I) t := by
    simpa only [Fintype.card_fin] using
      (Finset.card_le_univ (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t))
  congr 1
  congr 1
  dsimp only [InstructionList.firstWidth, InstructionList.secondWidth]
  omega

end Obfuscation.FE1

end
