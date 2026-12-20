module

public import Obfuscation.Statements.lem_root_decode
public import Obfuscation.Proofs.lem_quad_correct

/-!
Outside Lean: Mathlib ZMod residues (ZMod.val_zero, ZMod.val_one), the
zero and unit scalar actions, and Equiv.symm_apply_apply for the root
column enumeration. Quadratic correctness uses the Lean proof of the
identity of [Wee20] §1.2 and Appendix A.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1 ExpGarbling OpenPower

theorem lem_root_decode : Statements.lem_root_decode := by
  intro F κ u v d s r z₁ z₂
  dsimp only
  let G : EncodedGroup F κ := ⟨F.encodeDesc κ d⟩
  let scheme := def_quad_scheme F κ u v
  let msk := scheme.setupOnTape d s
  let ct := scheme.encryptOnTape msk.publicKey z₁ z₂ r
  let targetWord (f : QuadForm (F.Scalar κ d) u v) :=
    F.encode .target κ d (scheme.decrypt msk.publicKey f (scheme.key msk f) ct)
  have word_correct (f : QuadForm (F.Scalar κ d) u v) :
      targetWord f = F.encode .target κ d (bracketElement F .target κ d (quadValue z₁ z₂ f)) :=
    congrArg (F.encode .target κ d) (lem_quad_correct F κ u v d s r z₁ z₂ f)
  have zero_correct : G.zero .target = F.encode .target κ d (bracketElement F .target κ d 0) := by
    change evalCircuit (F.operations κ .target).zero (F.encodeDesc κ d) = _
    simpa only [bracketElement, zero_smul] using (F.operations κ .target).zeroCorrect d
  have one_correct : G.generator .target = F.encode .target κ d (bracketElement F .target κ d 1) := by
    change evalCircuit (F.operations κ .target).generator (F.encodeDesc κ d) = _
    simpa only [bracketElement, one_smul] using (F.operations κ .target).generatorCorrect d
  have one_ne_zero_word : F.encode .target κ d (bracketElement F .target κ d 1) ≠
      F.encode .target κ d (bracketElement F .target κ d 0) := by
    intro eq
    exact one_ne_zero (bracketElement_injective F .target κ d
      ((F.format κ).encode_injective .target d eq))
  have read_bit (f : QuadForm (F.Scalar κ d) u v) (b : ZMod 2)
      (bit : quadValue z₁ z₂ f = (b.val : F.Scalar κ d)) :
      (targetWord f = G.zero .target ↔ b = 0) ∧
        Sharing.bitValue (G.readBit (targetWord f)) = b := by
    have bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases bits b with rfl | rfl
    · simp [word_correct, bit, EncodedGroup.readBit, zero_correct, Sharing.bitValue]
    · rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one] at bit
      simp [word_correct, bit, EncodedGroup.readBit, zero_correct, one_correct, one_ne_zero_word,
        Sharing.bitValue]
  refine ⟨read_bit, ?_⟩
  intro q ellP W h S₀ XLen data xs output forms emitted_correct aggregate_correct
  let ordinal := rootColumnOrdinal q ellP W h S₀
  let columns := fun j : ℕ =>
    if hj : j < rootColumnCount q ellP W h S₀ then
      targetWord (forms (ordinal.symm ⟨j, hj⟩))
    else G.zero .target
  have column_correct (i : RootColumnIndex q ellP W h S₀) :
      columns (ordinal i).val = targetWord (forms i) := by
    simp only [columns, dite_eq_left (ordinal i).isLt, Fin.eta, Equiv.symm_apply_apply]
  constructor
  · funext cell f pos v
    change Sharing.bitValue (G.readBit (columns (ordinal (cell, .inl (f, pos, v))).val)) = _
    rw [column_correct]
    exact (read_bit _ _ (emitted_correct cell f pos v)).2
  · intro cell scalar
    change columns (ordinal (cell, .inr scalar)).val = _
    rw [column_correct, word_correct, aggregate_correct]

end Obfuscation

end
