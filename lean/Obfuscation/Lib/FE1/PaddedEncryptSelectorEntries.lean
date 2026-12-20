module

public import Obfuscation.Lib.FE1.PaddedEncryptSelectorPayload
public import Obfuscation.Lib.FE1.PaddedEncryptSlotOrder
import Obfuscation.Lib.FE1.SelectorEntryCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time bounded list maps and binary
arithmetic, and Mathlib's integer cast laws.
Checks the row-major layout and arithmetic of every appended selector entry.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedSelectorEntryInput := PaddedQuadInput × PaddedSelectorInput
abbrev paddedSelectorEntryEncoding : PaddedSelectorEntryInput ↪ List Bool :=
  encProd paddedQuadEncoding paddedSelectorEncoding

def paddedSelectorSlotWeight (C : Configuration) (left : Bool) (p : PaddedSelectorInput)
    (slot : TerminalFormSlot) : ℤ :=
  let d := slot.getD 3 0
  let bit := slot.getD 4 0
  if left then
    paddedMatrixWeight C p bit (slot.getD 1 0) d (slot.getD 5 0) (slot.getD 6 0)
  else paddedColumnWeight C p bit (slot.getD 2 0) d (slot.getD 5 0)

def paddedSelectorSlotValue (C : Configuration) (left : Bool) (p : PaddedSelectorEntryInput)
    (slot : TerminalFormSlot) : ℤ :=
  let tag := slot.getD 0 0
  let g := slot.getD 1 0
  let m := slot.getD 2 0
  let d := slot.getD 3 0
  if tag = 0 then 1
  else if tag = 1 then
    let weight := paddedSelectorSlotWeight C left p.2 slot
    if slot.getD (if left then 7 else 6) 0 = 0 then weight
    else (paddedSelectorDigit (p.1, p.2.2) g m d (if left then 0 else 1) : ℤ) * weight
  else
    selectorBitValue ((paddedSelectorPayloadWord C (p.1, p.2.2) left g m d).getD (slot.getD 4 0) false)

def paddedSelectorEntries (C : Configuration) (left : Bool) (p : PaddedSelectorEntryInput) : List ℤ :=
  let upper := if left then p.2.1.1.2.1 else p.2.1.1.2.2
  let pay := paddedSelectorPayWidth C p.2
  let payload := paddedSelectorPayloadWidth C p.2
  (paddedSelectorEntrySlots left ((upper, payload, pay), p.2.2)).map
    (paddedSelectorSlotValue C left p)

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedSelectorEntryInput} {slot : α → TerminalFormSlot}
  (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc paddedSelectorEntryEncoding)

include hp valid

theorem computable_paddedSelectorSlotWeight (left : Bool)
    (hs : ComputableInPolyTime slot enc TerminalFormSlotEncoding) :
    ComputableInPolyTime (fun a => paddedSelectorSlotWeight C left (p a).2 (slot a)) enc encIntBin := by
  have arg (j : ℕ) := unary_to_binary.comp (listGetDWithInput hs (const j) 0)
  cases left
  · exact computable_paddedColumnWeight C hp.snd' valid (arg 4) (arg 2) (arg 3) (arg 5)
  · exact computable_paddedMatrixWeight C hp.snd' valid (arg 4) (arg 1) (arg 3) (arg 5) (arg 6)

theorem computable_paddedSelectorSlotValue (left : Bool)
    (hs : ComputableInPolyTime slot enc TerminalFormSlotEncoding) :
    ComputableInPolyTime (fun a => paddedSelectorSlotValue C left (p a) (slot a)) enc encIntBin := by
  have arg (j : ℕ) := listGetDWithInput hs (const j) 0
  have binary (j : ℕ) := unary_to_binary.comp (arg j)
  have old := hp.fst'.prod hp.snd'.snd'
  have weight := computable_paddedSelectorSlotWeight C valid hp left hs
  have shift := intBin_natCast.comp (computable_paddedSelectorDigit old (binary 1) (binary 2) (binary 3)
    (const (if left then 0 else 1)))
  have written := computable_paddedSelectorPayloadWord C valid left old (binary 1) (binary 2) (binary 3)
  have bit := (of_finite (encOut := encIntBin) (selectorBitValue : Bool → ℤ)).comp
    (bitsGetDWithInput written (arg 4) false)
  exact ite_decide (unary_beq (arg 0) (const 0)) (const 1)
    (ite_decide (unary_beq (arg 0) (const 1))
      (ite_decide (unary_beq (arg (if left then 7 else 6)) (const 0)) weight (intBin_mul' shift weight)) bit)

theorem computable_paddedSelectorEntries (left : Bool) :
    ComputableInPolyTime (fun a => paddedSelectorEntries C left (p a)) enc (encList encIntBin) := by
  have upper : ComputableInPolyTime (fun a => if left then (p a).2.1.1.2.1 else (p a).2.1.1.2.2)
      enc encUnary := by
    cases left
    · exact hp.snd'.fst'.fst'.snd'.snd'
    · exact hp.snd'.fst'.fst'.snd'.fst'
  have payload := computable_paddedSelectorPayloadWidth hp.snd' C valid
  have pay := computable_paddedSelectorPayWidth hp.snd' C valid
  have slots := (paddedSelectorEntrySlots_polyTime left).comp ((upper.prod (payload.prod pay)).prod hp.snd'.snd')
  exact mapWithInput (f := fun a slot => paddedSelectorSlotValue C left (p a) slot) slots
    (computable_paddedSelectorSlotValue C valid (hp.comp (fst enc TerminalFormSlotEncoding))
      left (snd enc TerminalFormSlotEncoding))

end Uniform

section NativeLaw

variable (C : Configuration) (p : PaddedQuadInput) (nextWord : List Bool)
  (nextU nextV nextStart : ℕ) (S : SelectionInstructions)

abbrev paddedSelectorNext : PaddedQuadInput :=
  (((p.1.1.1, nextWord), nextU, nextV), nextStart, p.2.2)

private theorem selectorBitValue_intCast {R : Type} [Ring R] (b : Bool) :
    ((selectorBitValue b : ℤ) : R) = selectorBitValue b := by
  cases b <;> simp [selectorBitValue]

private theorem paddedSelectorPayloadBit_cast (left : Bool) (pair : Fin S.grids × Fin S.matchings)
    (guess : SelectorDigit S.matchingCap) (bit : Fin (SelectorPayWidth C.pairing (quadKeyIndex C p.1))) :
    let digit := xorSelectorDigit guess (if left then ((paddedSelectorWords C p S).decodedShifts pair).1 else ((paddedSelectorWords C p S).decodedShifts pair).2)
    let share := if left then selectorEncodedHighShare (paddedQuadGroup C p) (paddedSelectorNativeBase C p S pair)
      (paddedQuadRows C p).r₁ ((paddedSelectorWords C p S).encodedMasks (paddedQuadGroup C p) pair) digit
      else selectorEncodedLowShare (paddedQuadGroup C p) (paddedQuadRows C p).r₁ ((paddedSelectorWords C p S).encodedMasks (paddedQuadGroup C p) pair) digit
    ((selectorBitValue ((paddedSelectorPayloadWord C (p, S.raw) left pair.1.val pair.2.val guess.val)
      |>.getD bit.val false) : ℤ) : (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)).Scalar) = selectorBitValue (selectorWriteEncodedShare C.pairing (quadKeyIndex C p.1) share bit) := by
  dsimp only
  rw [paddedSelectorPayloadWord_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left bit.isLt, Option.getD_some]
  apply selectorBitValue_intCast

private theorem paddedSelectorLeftSlot_cast (slot : SelectorLeftSlot C.pairing (quadKeyIndex C p.1) S.matchingCap (Fin S.grids) (Fin S.matchings)) :
    (paddedSelectorSlotValue C true (p, (paddedSelectorNext p nextWord nextU nextV nextStart), S.raw) (terminalLeftSlotRaw slot) : (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)).Scalar) =
      selectorLeftSlotValue (paddedSelectorWords C p S).decodedShifts ((paddedSelectorWords C p S).encodedMatrix (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)))
        (fun pair guess => selectorWriteEncodedShare C.pairing (quadKeyIndex C p.1)
          (selectorEncodedHighShare (paddedQuadGroup C p) (paddedSelectorNativeBase C p S pair) (paddedQuadRows C p).r₁
            ((paddedSelectorWords C p S).encodedMasks (paddedQuadGroup C p) pair) (xorSelectorDigit guess ((paddedSelectorWords C p S).decodedShifts pair).1))) slot := by
  cases slot with
  | one => exact Int.cast_one
  | matrix pair guess bit out inner shifted =>
    have hW := paddedMatrixWeight_cast C (paddedSelectorNext p nextWord nextU nextV nextStart) S bit pair.1 guess out inner
    have hD := paddedSelectorDigit_eq C p S pair guess true
    simp only [ite_true] at hD
    cases shifted
    · exact hW
    · simp only [terminalLeftSlotRaw, paddedSelectorSlotValue, paddedSelectorSlotWeight,
        List.getD_cons_zero, List.getD_cons_succ, ite_true, OfNat.ofNat, Bool.toNat_true,
        Nat.one_ne_zero, ite_false, Int.cast_mul, Int.cast_natCast]
      rw [hW, hD]
      rfl
  | payload pair guess bit => exact paddedSelectorPayloadBit_cast C p nextWord nextU nextV nextStart S true pair guess bit

private theorem paddedSelectorRightSlot_cast (slot : SelectorRightSlot C.pairing (quadKeyIndex C p.1) S.matchingCap (Fin S.grids) (Fin S.matchings)) :
    (paddedSelectorSlotValue C false (p, (paddedSelectorNext p nextWord nextU nextV nextStart), S.raw) (terminalRightSlotRaw slot) : (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)).Scalar) =
      selectorRightSlotValue (paddedSelectorWords C p S).decodedShifts ((paddedSelectorWords C p S).encodedColumn (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)))
        (fun pair guess => selectorWriteEncodedShare C.pairing (quadKeyIndex C p.1)
          (selectorEncodedLowShare (paddedQuadGroup C p) (paddedQuadRows C p).r₁
            ((paddedSelectorWords C p S).encodedMasks (paddedQuadGroup C p) pair) (xorSelectorDigit guess ((paddedSelectorWords C p S).decodedShifts pair).2))) slot := by
  cases slot with
  | one => exact Int.cast_one
  | column pair guess bit inner shifted =>
    have hW := paddedColumnWeight_cast C (paddedSelectorNext p nextWord nextU nextV nextStart) S bit pair.2 guess inner
    have hD := paddedSelectorDigit_eq C p S pair guess false
    simp only [Bool.false_eq_true, ite_false] at hD
    cases shifted
    · exact hW
    · simp only [terminalRightSlotRaw, paddedSelectorSlotValue, paddedSelectorSlotWeight,
        List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ite_true, OfNat.ofNat,
        Bool.toNat_true, Nat.one_ne_zero, ite_false, Int.cast_mul, Int.cast_natCast]
      rw [hW, hD]
      rfl
  | payload pair guess bit => exact paddedSelectorPayloadBit_cast C p nextWord nextU nextV nextStart S false pair guess bit

abbrev paddedSelectorNativeEntries :=
  selectorEncodedEntries (paddedQuadGroup C p) (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)) S (paddedSelectorWords C p S) (paddedSelectorNativeBase C p S) (paddedQuadRows C p).r₁

theorem paddedSelectorEntries_left_eq (bound : S.leftCount C.pairing (quadKeyIndex C p.1) ≤ nextU) :
    (paddedSelectorEntries C true (p, (paddedSelectorNext p nextWord nextU nextV nextStart), S.raw)).map (Int.cast : ℤ → (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)).Scalar) =
      (paddedSelectorNativeEntries C p nextWord nextU nextV nextStart S).1 := by
  unfold paddedSelectorEntries
  simp only [ite_true]
  rw [paddedSelectorEntrySlots_left_eq C.pairing (quadKeyIndex C p.1) nextU S bound, paddedSelectorNativeEntries, selectorEncodedEntries_eq_maps,
    List.map_map, List.map_map]
  apply congrArg (fun f => (S.leftOrder C.pairing (quadKeyIndex C p.1)).map f)
  funext slot
  exact paddedSelectorLeftSlot_cast C p nextWord nextU nextV nextStart S slot

theorem paddedSelectorEntries_right_eq (bound : S.rightCount C.pairing (quadKeyIndex C p.1) ≤ nextV) :
    (paddedSelectorEntries C false (p, (paddedSelectorNext p nextWord nextU nextV nextStart), S.raw)).map (Int.cast : ℤ → (paddedQuadGroup C (paddedSelectorNext p nextWord nextU nextV nextStart)).Scalar) =
      (paddedSelectorNativeEntries C p nextWord nextU nextV nextStart S).2 := by
  unfold paddedSelectorEntries
  simp only [Bool.false_eq_true, ite_false]
  rw [paddedSelectorEntrySlots_right_eq C.pairing (quadKeyIndex C p.1) nextV S bound, paddedSelectorNativeEntries, selectorEncodedEntries_eq_maps,
    List.map_map, List.map_map]
  apply congrArg (fun f => (S.rightOrder C.pairing (quadKeyIndex C p.1)).map f)
  funext slot
  exact paddedSelectorRightSlot_cast C p nextWord nextU nextV nextStart S slot

end NativeLaw

end Obfuscation.FE1.PublicWorkNetwork

end
