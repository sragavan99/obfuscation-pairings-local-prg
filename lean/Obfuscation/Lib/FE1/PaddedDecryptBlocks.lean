module

public import Obfuscation.Lib.FE1.PaddedDecryptRecoverLevel
public import Obfuscation.Lib.FE1.PublicWorkQuadFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `BitString.block_apply`, `range` and
`mapWithInput` and Mathlib's `finProdFinEquiv_apply_val`.
Checks the bounded slice tables for group descriptions, quadratic public
arrays and function-key entries.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

abbrev PaddedDecryptBlocksInput := (ℕ × ℕ × ℕ) × List Bool
abbrev PaddedDecryptBlocksEncoding := encProd (encProd encUnary (encProd encUnary encUnary)) encBits

def paddedDecryptBlocks (p : PaddedDecryptBlocksInput) : List (List Bool) :=
  let (width, start, count) := p.1
  (List.range count).map fun i => paddedDecryptSlice (width, start + i * width, p.2)

theorem paddedDecryptBlocks_polyTime :
    ComputableInPolyTime paddedDecryptBlocks PaddedDecryptBlocksEncoding (encList encBits) := by
  let p := id' (encIn := PaddedDecryptBlocksEncoding)
  let indices := range.comp p.fst'.snd'.snd'
  let q := id' (encIn := encProd PaddedDecryptBlocksEncoding encUnary)
  let width := q.fst'.fst'.fst'
  let start := unary_add' q.fst'.fst'.snd'.fst' (unary_mul' q.snd' width)
  exact mapWithInput (f := fun a i => paddedDecryptSlice (a.1.1, a.1.2.1 + i * a.1.1, a.2))
    indices (paddedDecryptSlice_polyTime.comp (width.prod (start.prod q.fst'.snd')))

theorem paddedDecryptBlocks_eq (width start count : ℕ) (word : List Bool) :
    paddedDecryptBlocks ((width, start, count), word) =
      List.ofFn (fun i : Fin count => List.ofFn (tapeWord width (start + i.val * width) word)) := by
  unfold paddedDecryptBlocks
  dsimp only
  rw [← selector_finValues, List.map_map, List.ofFn_eq_map]
  simp only [Function.comp_def, paddedDecryptSlice_eq]

theorem paddedDecryptGroupMatrix_eq {r c w : ℕ} (word : def_bits (r * c * w))
    (i : Fin r) (j : Fin c) :
    paddedDecryptSlice (w, (i.val * c + j.val) * w, List.ofFn word) =
      List.ofFn (readGroupMatrix word i j) := by
  rw [paddedDecryptSlice_eq]
  apply congrArg List.ofFn
  funext bit
  unfold tapeWord readGroupMatrix BitString.ofList
  simp only [BitString.block_apply, List.getD_eq_getElem?_getD,
    List.getElem?_drop, List.getElem?_ofFn]
  have fit : (i.val * c + j.val) * w + bit.val < r * c * w := by
    have h := (finProdFinEquiv (finProdFinEquiv (i, j), bit)).isLt
    simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using h
  simp only [fit, dite_true, Option.getD_some]
  congr 1
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  ring

def paddedDecryptLevelGroup (C : Configuration) (p : PrinterInput) : PaddedDecryptGroup :=
  (groupFromLevelWord C p).paddedDecryptGroup

theorem paddedDecryptLevelGroup_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptLevelGroup C) printerEncoding PaddedDecryptGroupEncoding :=
  ((computable_groupIndex C).comp (fst shapeEncoding encBits)).prod
    (computable_groupFromLevelWord_description C valid)

theorem paddedDecryptLevelGroup_eq {C : Configuration} {I : Instance}
    (pk : PublicKey C I) (t : Fin C.levels) :
    paddedDecryptLevelGroup C ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)) =
      (pk.quad t).group.paddedDecryptGroup :=
  congrArg EncodedGroup.paddedDecryptGroup (groupFromLevelWord_eq pk t)

def paddedDecryptPublicA1Two (C : Configuration) (p : QuadKeyInput) : List (List Bool) :=
  let κ := quadKeyIndex C p
  let start := quadKeyA1OneStart C p + 2 * p.2.1 * C.pairing.elementLength .one κ
  paddedDecryptBlocks ((C.pairing.elementLength .two κ, start, 2 * p.2.1), p.1.2)

theorem paddedDecryptPublicA1Two_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptPublicA1Two C) quadKeyEncoding (encList encBits) := by
  let p := id' (encIn := quadKeyEncoding)
  let k := computable_quadKeyIndex C
  let width (s : PairingSide) := ((computable_pairingWidths valid.2.1).2.2 s).comp k
  let count := unary_mul' (const 2) p.snd'.fst'
  let start := unary_add' (computable_quadKeyA1OneStart C valid) (unary_mul' count (width .one))
  exact paddedDecryptBlocks_polyTime.comp (( (width .two).prod (start.prod count)).prod p.fst'.snd')

theorem paddedDecryptPublicA1Two_eq (C : Configuration) (p : QuadKeyInput) :
    paddedDecryptPublicA1Two C p = List.ofFn (fun j : Fin (2 * p.2.1) =>
      List.ofFn ((quadKeyFromWord C p).a₁Two (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
  unfold paddedDecryptPublicA1Two
  rw [paddedDecryptBlocks_eq]
  apply congrArg List.ofFn
  funext j
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply]
  apply congrArg List.ofFn
  funext bit
  simp only [quadKeyA1OneStart, quadKeyStackStart, quadKeyA0Start, quadKeyFromWord,
    quadSplitPublicKey, readGroupMatrix, BitString.block_apply, tapeWord, BitString.ofList,
    bitsRight, bitsLeft, Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val,
    List.getD_eq_getElem?_getD, List.getElem?_drop, groupMatrixLength]
  apply congrArg (fun q => (p.1.2[q]?).getD false)
  ring

def paddedDecryptPublicA2 (C : Configuration) (p : QuadKeyInput) : List (List Bool) :=
  paddedDecryptBlocks ((C.pairing.elementLength .two (quadKeyIndex C p),
    quadKeyA2Start C p, 2 * p.2.2), p.1.2)

theorem paddedDecryptPublicA2_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptPublicA2 C) quadKeyEncoding (encList encBits) := by
  let p := id' (encIn := quadKeyEncoding)
  let width := ((computable_pairingWidths valid.2.1).2.2 .two).comp (computable_quadKeyIndex C)
  let count := unary_mul' (const 2) p.snd'.snd'
  exact paddedDecryptBlocks_polyTime.comp
    ((width.prod ((computable_quadKeyA2Start C valid).prod count)).prod p.fst'.snd')

theorem paddedDecryptPublicA2_eq (C : Configuration) (p : QuadKeyInput) :
    paddedDecryptPublicA2 C p = List.ofFn (fun j : Fin (2 * p.2.2) =>
      List.ofFn ((quadKeyFromWord C p).a₂ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
  unfold paddedDecryptPublicA2
  rw [paddedDecryptBlocks_eq]
  apply congrArg List.ofFn
  funext j
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  simpa only [quadKeyEntry, quadKeySlice, Nat.mul_comm, Nat.add_comm] using
    congrArg List.ofFn (quadKeyEntry_a2 C p i a)

def paddedDecryptSecretColumn (F : def_pairing) (p : (ℕ × ℕ) × List Bool) : List (List Bool) :=
  let width := F.elementLength .two p.1.1
  paddedDecryptBlocks ((width, p.1.2 * 3 * width, 3), p.2)

theorem paddedDecryptSecretColumn_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptSecretColumn F)
      (encProd (encProd encUnary encUnary) encBits) (encList encBits) := by
  let p := id' (encIn := encProd (encProd encUnary encUnary) encBits)
  let width := ((computable_pairingWidths valid).2.2 .two).comp p.fst'.fst'
  let start := unary_mul' (unary_mul' p.fst'.snd' (const 3)) width
  exact paddedDecryptBlocks_polyTime.comp ((width.prod (start.prod (const 3))).prod p.snd')

theorem paddedDecryptSecretColumn_eq {F : def_pairing} {κ n : ℕ}
    (word : def_bits (groupMatrixLength F κ .two n 3)) (j : Fin n) :
    paddedDecryptSecretColumn F ((κ, j.val), List.ofFn word) =
      List.ofFn (fun k : Fin 3 => List.ofFn (readGroupMatrix word j k)) := by
  unfold paddedDecryptSecretColumn
  rw [paddedDecryptBlocks_eq]
  apply congrArg List.ofFn
  funext k
  rw [← paddedDecryptSlice_eq]
  rw [← Nat.add_mul]
  exact paddedDecryptGroupMatrix_eq word j k

end Obfuscation.FE1

end
