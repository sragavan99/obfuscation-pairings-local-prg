module

public import Obfuscation.Defs.FE1.EncodedSelector
public import Obfuscation.Lib.TrackC.QuadCircuitCalculus

/-!
Checks the conversion from a delimited group-code word to the written
selector field, including the sentinel and zero padding.
Outside Lean: cslib's `Synthesis.and`, `Synthesis.or` and `Synthesis.not`,
its delimiter equations, and Mathlib's `List.getD` append and `ofFn` laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

private def writtenBit (word : List Bool) (j : ℕ) : Bool :=
  ((Encoding.undelimit word) ++ [true]).getD j false

private theorem writtenBit_zero (word : List Bool) :
    writtenBit word 0 = (!(word.getD 0 false && decide (1 < word.length)) || word.getD 1 false) := by
  rcases word with _ | ⟨tag, _ | ⟨b, tail⟩⟩
  · rfl
  · cases tag <;> rfl
  · cases tag <;> cases b <;> rfl

private theorem writtenBit_succ (word : List Bool) (j : ℕ) :
    writtenBit word (j + 1) =
      (word.getD 0 false && decide (1 < word.length) && writtenBit (word.drop 2) j) := by
  rcases word with _ | ⟨tag, _ | ⟨b, tail⟩⟩
  · rfl
  · cases tag <;> rfl
  · cases tag <;> rfl

private theorem writtenBit_padding (raw : List Bool) (k j : ℕ) :
    (raw ++ true :: List.replicate k false).getD j false = (raw ++ [true]).getD j false := by
  induction raw generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j =>
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  | cons bit raw ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private def readBit {w : ℕ} (raw : def_bits w) (i : ℕ) : Bool :=
  if h : i < w then raw ⟨i, h⟩ else false

private theorem readBit_eq {w : ℕ} (raw : def_bits w) (i : ℕ) :
    readBit raw i = (List.ofFn raw).getD i false := by
  simp only [readBit, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

private theorem dropped_getD (word : List Bool) (offset j : ℕ) :
    (word.drop offset).getD j false = word.getD (offset + j) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem writtenBit_synthesis {w : ℕ} (offset j : ℕ) :
    Synthesis interpretation (inputs w ∪ {fun _ => false})
      {fun raw => writtenBit ((List.ofFn raw).drop offset) j} (3 * (j + 1)) := by
  let s := inputs w ∪ {fun _ => false}
  have hread (i : ℕ) : Synthesis interpretation s {fun raw => readBit raw i} 0 := by
    apply Synthesis.of_subset
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    by_cases h : i < w
    · exact Or.inl ⟨⟨i, h⟩, funext fun raw => by simp [readBit, h]⟩
    · exact Or.inr (funext fun raw => dite_eq_right h)
  induction j generalizing offset with
  | zero =>
    by_cases h : offset + 1 < w
    · have he : (fun raw : def_bits w => writtenBit ((List.ofFn raw).drop offset) 0) =
          fun raw => !readBit raw (offset + 0) || readBit raw (offset + 1) := by
        funext raw
        rw [writtenBit_zero, dropped_getD, dropped_getD, ← readBit_eq, ← readBit_eq]
        simp only [List.length_drop, List.length_ofFn, show 1 < w - offset by omega,
          decide_true, Bool.and_true]
      rw [he]
      exact ((hread (offset + 0)).not).or (hread (offset + 1)) |>.mono Set.Subset.rfl Set.Subset.rfl (by decide)
    · have he : (fun raw : def_bits w => writtenBit ((List.ofFn raw).drop offset) 0) = fun _ => true := by
        funext raw
        rw [writtenBit_zero]
        simp only [List.length_drop, List.length_ofFn, show ¬1 < w - offset by omega,
          decide_false, Bool.and_false, Bool.not_false, Bool.true_or]
      rw [he]
      exact (Synthesis.const true).mono Set.Subset.rfl Set.Subset.rfl (by decide)
  | succ j ih =>
    by_cases h : offset + 1 < w
    · have he : (fun raw : def_bits w => writtenBit ((List.ofFn raw).drop offset) (j + 1)) =
          fun raw => readBit raw (offset + 0) && writtenBit ((List.ofFn raw).drop (offset + 2)) j := by
        funext raw
        rw [writtenBit_succ, dropped_getD, ← readBit_eq, List.drop_drop]
        simp only [List.length_drop, List.length_ofFn, show 1 < w - offset by omega,
          decide_true, Bool.and_true]
      rw [he]
      exact ((hread (offset + 0)).and (ih (offset + 2))).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    · have he : (fun raw : def_bits w => writtenBit ((List.ofFn raw).drop offset) (j + 1)) = fun _ => false := by
        funext raw
        rw [writtenBit_succ]
        simp only [List.length_drop, List.length_ofFn, show ¬1 < w - offset by omega,
          decide_false, Bool.and_false, Bool.false_and]
      rw [he]
      exact (Synthesis.of_subset (Set.singleton_subset_iff.mpr (Or.inr rfl))).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

/-- Reframe any word as required by `selectorWriteEncodedElement`, including malformed inputs. -/
theorem selectorWriteEncodedElement_computes {α : Type} {n κ cost : ℕ} {src : α → def_bits n}
    (F : def_pairing) (side : PairingSide) {raw : α → def_bits (F.elementLength side κ)}
    (hraw : QuadComputes src raw cost) :
    QuadComputes src (fun x => selectorWriteEncodedElement F κ side (raw x))
      (cost + (F.elementLength side κ + 1) * (3 * (F.elementLength side κ + 1) + 1)) := by
  let w := F.elementLength side κ
  have hword : QuadComputes (id : def_bits w → def_bits w)
      (selectorWriteEncodedElement F κ side) ((w + 1) * (3 * (w + 1))) := by
    apply QuadComputes.of_bits (F := fun raw j => writtenBit (List.ofFn raw) j.val)
    · intro raw
      funext j
      change _ = (Encoding.undelimit (List.ofFn raw) ++ true :: List.replicate _ false).getD j false
      rw [writtenBit_padding]
      rfl
    · simpa only [quadWordBits, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        Synthesis.family (I := interpretation) (fun j : Fin (w + 1) => fun raw : def_bits w =>
          writtenBit (List.ofFn raw) j.val) (fun _ => 3 * (w + 1)) (fun j => by
            have h := writtenBit_synthesis (w := w) 0 j.val
            simp only [List.drop_zero] at h
            exact h.mono Set.Subset.rfl Set.Subset.rfl (Nat.mul_le_mul_left _ j.isLt))
  obtain ⟨A, hA, he⟩ := hword.exists_circuit
  change QuadComputes src _ (cost + (w + 1) * (3 * (w + 1) + 1))
  refine hraw.via_bounded A (hA.trans ?_) (fun x => he (raw x))
  simpa only [Nat.mul_add, Nat.mul_one] using
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le w)) ((w + 1) * (3 * (w + 1))))

end Obfuscation.FE1

end
