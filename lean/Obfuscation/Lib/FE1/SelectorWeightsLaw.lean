module

public import Obfuscation.Defs.FE1.SelectorLists

/-!
Outside Lean: Cslib.Probability.PMF (uniformOfFintype_map_equiv), Mathlib's
Matrix.det_one, and Lean's finite index and XOR identities.

Checks shift permutations, full-rank repaired selector weights, and the flag and share slots.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

theorem xorSelectorDigit_cancel {r : ℕ} (x shift : SelectorDigit r) :
    xorSelectorDigit (xorSelectorDigit x shift) shift = x := by
  apply Fin.ext
  change (x.val ^^^ shift.val) ^^^ shift.val = x.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xorSelectorDigit_comm {r : ℕ} (x shift : SelectorDigit r) :
    xorSelectorDigit x shift = xorSelectorDigit shift x :=
  Fin.ext (Nat.xor_comm _ _)

theorem selectorShift_involutive {r : ℕ} (digits : SelectorGuess r) :
    Function.Involutive (fun shift : SelectorGuess r =>
      (xorSelectorDigit digits.1 shift.1, xorSelectorDigit digits.2 shift.2)) := by
  intro shift
  apply Prod.ext
  · change xorSelectorDigit digits.1 (xorSelectorDigit digits.1 shift.1) = shift.1
    rw [xorSelectorDigit_comm digits.1 shift.1, xorSelectorDigit_comm digits.1,
      xorSelectorDigit_cancel]
  · change xorSelectorDigit digits.2 (xorSelectorDigit digits.2 shift.2) = shift.2
    rw [xorSelectorDigit_comm digits.2 shift.2, xorSelectorDigit_comm digits.2,
      xorSelectorDigit_cancel]

theorem selectorUniformShifts_map {r : ℕ} (digits : SelectorGuess r) :
    (selectorUniformShifts r).map (fun shift =>
      (xorSelectorDigit digits.1 shift.1, xorSelectorDigit digits.2 shift.2)) =
      selectorUniformShifts r := by
  have : Nonempty (SelectorGuess r) :=
    ⟨(⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩)⟩
  let translate (shift : SelectorGuess r) : SelectorGuess r :=
    (xorSelectorDigit digits.1 shift.1, xorSelectorDigit digits.2 shift.2)
  let e : SelectorGuess r ≃ SelectorGuess r :=
    ⟨translate, translate, selectorShift_involutive digits, selectorShift_involutive digits⟩
  exact PMF.uniformOfFintype_map_equiv e

variable {F : def_pairing} {κ r : ℕ} {old next : F.Desc κ} {G C : Type}

theorem selectorUnshift_cancel (tape : SelectorCoins F κ old next r G C)
    (pair : G × C) (guess : SelectorGuess r) :
    tape.unshift pair (tape.unshift pair guess) = guess :=
  Prod.ext (xorSelectorDigit_cancel _ _) (xorSelectorDigit_cancel _ _)

theorem selectorMatrix_det_ne_zero (tape : SelectorCoins F κ old next r G C)
    (bit : SelectorPayloadBit F κ) (g : G) (i : SelectorDigit r) : (tape.matrix bit g i).det ≠ 0 := by
  unfold SelectorCoins.matrix repairSelectorMatrix
  split <;> rename_i h
  · simp
  · exact h

theorem selectorColumn_ne_zero (tape : SelectorCoins F κ old next r G C)
    (bit : SelectorPayloadBit F κ) (c : C) (i : SelectorDigit r) : tape.column bit c i ≠ 0 := by
  unfold SelectorCoins.column repairSelectorColumn
  split <;> rename_i h
  · intro eq
    have he := congrFun eq 0
    simp at he
  · exact h

theorem selectorJoinPayload_flag (hi lo : SelectorWrittenTriple F κ) :
    selectorJoinPayload hi lo (selectorFlagBit F κ) = false := by
  unfold selectorJoinPayload
  rw [show Fin.cast (by
    simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
      selectorPayWidth, Bilinear.payloadLength]
    omega) (selectorFlagBit F κ) = Fin.castAdd _ (0 : Fin 1) by
      apply Fin.ext
      rfl]
  exact Fin.append_left _ _ _

theorem selectorJoinPayload_high (hi lo : SelectorWrittenTriple F κ) (bit : SelectorPayloadBit F κ)
    (i : Fin (SelectorPayWidth F κ)) (h : selectorPayloadSlot bit = some (.inl i)) :
    selectorJoinPayload hi lo bit = hi i := by
  have hb : bit.val = i.val + 1 := by
    unfold selectorPayloadSlot at h
    split at h
    · simp at h
    · rename_i hflag
      split at h
      · simp only [Option.some.injEq, Sum.inl.injEq] at h
        have hv := congrArg Fin.val h
        simp only at hv
        omega
      · simp at h
  unfold selectorJoinPayload
  rw [show Fin.cast (by
    simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
      selectorPayWidth, Bilinear.payloadLength]
    omega) bit = Fin.natAdd 1 (Fin.castAdd _ i) by apply Fin.ext; simpa [Nat.add_comm] using hb]
  simp only [bitsAppend, Fin.append_right, Fin.append_left]

theorem selectorJoinPayload_low (hi lo : SelectorWrittenTriple F κ) (bit : SelectorPayloadBit F κ)
    (i : Fin (SelectorPayWidth F κ)) (h : selectorPayloadSlot bit = some (.inr i)) :
    selectorJoinPayload hi lo bit = lo i := by
  have hb : bit.val = 1 + SelectorPayWidth F κ + i.val := by
    unfold selectorPayloadSlot at h
    split at h
    · simp at h
    · rename_i hflag
      split at h
      · simp at h
      · rename_i hslot
        simp only [Option.some.injEq, Sum.inr.injEq] at h
        have hv := congrArg Fin.val h
        simp only at hv
        omega
  unfold selectorJoinPayload
  rw [show Fin.cast (by
    simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
      selectorPayWidth, Bilinear.payloadLength]
    omega) bit = Fin.natAdd 1 (Fin.natAdd _ i) by
      apply Fin.ext
      change bit.val = 1 + (SelectorPayWidth F κ + i.val)
      omega]
  simp only [bitsAppend, Fin.append_right]

end Obfuscation.FE1

end
