module

public import Obfuscation.Lib.FE1.PublicWorkLevelGroup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Tactic.Ring

/-!
Checks the slices of the serialized level key used by the quadratic
ciphertext jobs and their agreement with `quadSplitPublicKey`.
Outside Lean: cslib-frontier's `BitString.block_apply`, `BitString.ofList_ofFn`,
`BitString.ofFn_ofList_eq_take`, and polynomial-time bit string slicing,
and Mathlib's `finProdFinEquiv_apply_val` and `finSumFinEquiv`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev QuadKeyInput := PrinterInput × ℕ × ℕ
abbrev quadKeyEncoding : QuadKeyInput ↪ List Bool := encProd printerEncoding (encProd encUnary encUnary)

abbrev quadKeyIndex (C : Configuration) (p : QuadKeyInput) := C.groupIndex (instanceOfShape p.1.1)

def quadKeyFromWord (C : Configuration) (p : QuadKeyInput) :
    QuadEncodedPublicKey C.pairing (quadKeyIndex C p) p.2.1 p.2.2 :=
  quadSplitPublicKey (BitString.ofList _ p.1.2)

theorem quadKeyFromWord_eq {C : Configuration} {I : Instance} (pk : PublicKey C I) (t : Fin C.levels) :
    quadKeyFromWord C
      (((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)),
        pk.instructions.firstWidth (C := C) (I := I) t, pk.instructions.secondWidth (C := C) (I := I) t) =
      pk.quad t := by
  cases I
  exact congrArg quadSplitPublicKey (BitString.ofList_ofFn (pk.levels t))

theorem quadKeyFromWord_group (C : Configuration) (p : QuadKeyInput) :
    (quadKeyFromWord C p).group = groupFromLevelWord C p.1 := rfl

theorem computable_quadKeyIndex (C : Configuration) :
    ComputableInPolyTime (quadKeyIndex C) quadKeyEncoding encUnary :=
  (computable_groupIndex C).comp ((fst printerEncoding (encProd encUnary encUnary)).fst')

/-- Read a group word at the given bit offset, padding if the public key is short. -/
def quadKeySlice (C : Configuration) (p : QuadKeyInput) (s : PairingSide) (offset : ℕ) :
    def_bits (C.pairing.elementLength s (quadKeyIndex C p)) :=
  tapeWord (C.pairing.elementLength s (quadKeyIndex C p)) offset p.1.2

theorem computable_quadKeySlice {α : Type} {enc : α ↪ List Bool} {p : α → QuadKeyInput} {offset : α → ℕ}
    (C : Configuration) (valid : C.Valid) (s : PairingSide)
    (hp : ComputableInPolyTime p enc quadKeyEncoding) (hOffset : ComputableInPolyTime offset enc encUnary) :
    ComputableInPolyTime (fun a => List.ofFn (quadKeySlice C (p a) s (offset a))) enc encBits := by
  have width := ((computable_pairingWidths valid.2.1).2.2 s).comp ((computable_quadKeyIndex C).comp hp)
  have tail := bitsDropWithInput hp.fst'.snd' hOffset
  apply (bitsTakeWithInput (ComputableInPolyTime.bitsAppend tail ((bitsReplicate false).comp width)) width).of_enc_eq
  intro a
  simp only [quadKeySlice, tapeWord, BitString.ofFn_ofList_eq_take, Function.comp_apply]

def quadKeyA0Start (C : Configuration) (p : QuadKeyInput) : ℕ :=
  C.pairing.descriptionLength (quadKeyIndex C p)

def quadKeyStackStart (C : Configuration) (p : QuadKeyInput) : ℕ :=
  quadKeyA0Start C p + 2 * 3 * C.pairing.elementLength .one (quadKeyIndex C p)

def quadKeyA1OneStart (C : Configuration) (p : QuadKeyInput) : ℕ :=
  quadKeyStackStart C p + 2 * (2 * p.2.2 + 2 * p.2.1) * C.pairing.elementLength .one (quadKeyIndex C p)

def quadKeyA2Start (C : Configuration) (p : QuadKeyInput) : ℕ :=
  quadKeyA1OneStart C p + 2 * p.2.1 * C.pairing.elementLength .one (quadKeyIndex C p) +
    2 * p.2.1 * C.pairing.elementLength .two (quadKeyIndex C p)

/-- Read a matrix element in the row-major serialization. -/
def quadKeyEntry (C : Configuration) (p : QuadKeyInput) (s : PairingSide) (start columns row col : ℕ) :
    def_bits (C.pairing.elementLength s (quadKeyIndex C p)) :=
  quadKeySlice C p s (start + (row * columns + col) * C.pairing.elementLength s (quadKeyIndex C p))

theorem computable_quadKeyA0Start (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadKeyA0Start C) quadKeyEncoding encUnary :=
  (computable_pairingWidths valid.2.1).1.comp (computable_quadKeyIndex C)

theorem computable_quadKeyStackStart (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadKeyStackStart C) quadKeyEncoding encUnary :=
  unary_add' (computable_quadKeyA0Start C valid)
    (unary_mul' (const (2 * 3)) (((computable_pairingWidths valid.2.1).2.2 .one).comp (computable_quadKeyIndex C)))

theorem computable_quadKeyA1OneStart (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadKeyA1OneStart C) quadKeyEncoding encUnary := by
  have width := ((computable_pairingWidths valid.2.1).2.2 .one).comp (computable_quadKeyIndex C)
  have params := snd printerEncoding (encProd encUnary encUnary)
  have columns := unary_add' (unary_mul' (const 2) params.snd') (unary_mul' (const 2) params.fst')
  exact unary_add' (computable_quadKeyStackStart C valid) (unary_mul' (unary_mul' (const 2) columns) width)

theorem computable_quadKeyA2Start (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadKeyA2Start C) quadKeyEncoding encUnary := by
  have width (s : PairingSide) := ((computable_pairingWidths valid.2.1).2.2 s).comp (computable_quadKeyIndex C)
  have count := unary_mul' (const 2) (snd printerEncoding (encProd encUnary encUnary)).fst'
  exact unary_add' (unary_add' (computable_quadKeyA1OneStart C valid) (unary_mul' count (width .one)))
    (unary_mul' count (width .two))

theorem computable_quadKeyEntry {α : Type} {enc : α ↪ List Bool} {p : α → QuadKeyInput} {start columns row col : α → ℕ}
    (C : Configuration) (valid : C.Valid) (s : PairingSide) (hp : ComputableInPolyTime p enc quadKeyEncoding)
    (hStart : ComputableInPolyTime start enc encUnary) (hColumns : ComputableInPolyTime columns enc encUnary)
    (hRow : ComputableInPolyTime row enc encUnary) (hCol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun a => List.ofFn (quadKeyEntry C (p a) s (start a) (columns a) (row a) (col a)))
      enc encBits := by
  have width := ((computable_pairingWidths valid.2.1).2.2 s).comp ((computable_quadKeyIndex C).comp hp)
  exact computable_quadKeySlice C valid s hp
    (unary_add' hStart (unary_mul' (unary_add' (unary_mul' hRow hColumns) hCol) width))

theorem quadKeyEntry_a0 (C : Configuration) (p : QuadKeyInput) (i : Fin 2) (j : Fin 3) :
    quadKeyEntry C p .one (quadKeyA0Start C p) 3 i.val j.val = (quadKeyFromWord C p).a₀ i j := by
  funext bit
  simp only [quadKeyEntry, quadKeySlice, quadKeyA0Start, quadKeyFromWord, quadSplitPublicKey, readGroupMatrix,
    BitString.block_apply, tapeWord, BitString.ofList, bitsRight, bitsLeft, Fin.val_natAdd, Fin.val_castAdd,
    finProdFinEquiv_apply_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
  apply congrArg (fun j => (p.1.2[j]?).getD false)
  ring

theorem quadStackIndexEquiv_left_val {u v : ℕ} (i : Fin 2) (j : Fin v) :
    (quadStackIndexEquiv u v (.inl (i, j))).val = i.val * v + j.val := by
  simp [quadStackIndexEquiv, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

theorem quadStackIndexEquiv_right_val {u v : ℕ} (j : Fin u) (i : Fin 2) :
    (quadStackIndexEquiv u v (.inr (j, i))).val = 2 * v + 2 * j.val + i.val := by
  simp [quadStackIndexEquiv, finProdFinEquiv_apply_val]
  ring

theorem quadKeyEntry_stack (C : Configuration) (p : QuadKeyInput) (i : Fin 2) (j : QuadStackIndex p.2.1 p.2.2) :
    quadKeyEntry C p .one (quadKeyStackStart C p) (2 * p.2.2 + 2 * p.2.1) i.val
      (quadStackIndexEquiv p.2.1 p.2.2 j).val = (quadKeyFromWord C p).a₀w₀ i j := by
  funext bit
  simp only [quadKeyEntry, quadKeySlice, quadKeyStackStart, quadKeyA0Start, quadKeyFromWord, quadSplitPublicKey,
    readGroupMatrix, BitString.block_apply, tapeWord, BitString.ofList, bitsRight, bitsLeft,
    Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
  apply congrArg (fun j => (p.1.2[j]?).getD false)
  simp only [groupMatrixLength]
  ring

theorem quadKeyEntry_a1One (C : Configuration) (p : QuadKeyInput) (i : Fin 2) (j : Fin p.2.1) :
    quadKeyEntry C p .one (quadKeyA1OneStart C p) p.2.1 i.val j.val = (quadKeyFromWord C p).a₁One i j := by
  funext bit
  simp only [quadKeyEntry, quadKeySlice, quadKeyA1OneStart, quadKeyStackStart, quadKeyA0Start, quadKeyFromWord,
    quadSplitPublicKey, readGroupMatrix, BitString.block_apply, tapeWord, BitString.ofList, bitsRight, bitsLeft,
    Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
  apply congrArg (fun j => (p.1.2[j]?).getD false)
  simp only [groupMatrixLength]
  ring

theorem quadKeyEntry_a2 (C : Configuration) (p : QuadKeyInput) (i : Fin 2) (j : Fin p.2.2) :
    quadKeyEntry C p .two (quadKeyA2Start C p) p.2.2 i.val j.val = (quadKeyFromWord C p).a₂ i j := by
  funext bit
  simp only [quadKeyEntry, quadKeySlice, quadKeyA2Start, quadKeyA1OneStart, quadKeyStackStart, quadKeyA0Start,
    quadKeyFromWord, quadSplitPublicKey, readGroupMatrix, BitString.block_apply, tapeWord, BitString.ofList,
    bitsRight, Fin.val_natAdd, finProdFinEquiv_apply_val, List.getD_eq_getElem?_getD,
    List.getElem?_drop]
  apply congrArg (fun j => (p.1.2[j]?).getD false)
  simp only [groupMatrixLength]
  ring

end Obfuscation.FE1.PublicWorkNetwork

end
