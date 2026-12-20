module

public import Obfuscation.Lib.Bilinear.RoundPublicSegments
public import Obfuscation.Lib.Bilinear.TileProgramInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
Outside Lean: Mathlib's finite sigma enumeration (`finSigmaFinEquiv_apply`)
and cslib-frontier's polynomial-time list and arithmetic composition
(`zipIdx`, `range`, `mapWithInput`, `flatMapWithInput`,
`listGetDWithInput`, `unary_div'`, `unary_mod'`, `ite'`).

Checks the recovery of a cross child's parent bucket, first column and
segment position from the public integer bucket address.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding
open scoped BigOperators

def tileSegmentSlots (B B' : ℕ) (parts : PartitionDescription) (x : ℕ) : List (ℕ × ℕ) :=
  (rawSegmentRow B B' parts x).zipIdx.flatMap fun (n, y) =>
    (List.range n).map (y, ·)

theorem tileSegmentSlots_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × PartitionDescription) × ℕ => tileSegmentSlots p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd encUnary partitionOutputEncoding)) encUnary)
      (encList PublicRowEncoding) := by
  let hP := ComputableInPolyTime.id' (encIn :=
    encProd (encProd encUnary (encProd encUnary partitionOutputEncoding)) encUnary)
  have hRow := rawSegmentRow_polyTime.comp (hP.fst'.fst'.prod
    (hP.fst'.snd'.fst'.prod (hP.fst'.snd'.snd'.prod hP.snd')))
  have hIndexed := (ComputableInPolyTime.zipIdx encUnary).comp hRow
  have hOne : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map (p.2, ·)) PublicRowEncoding
      (encList PublicRowEncoding) := by
    let hP := ComputableInPolyTime.fst PublicRowEncoding encUnary
    let hI := ComputableInPolyTime.snd PublicRowEncoding encUnary
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary))
      (hP.snd'.prod hI)
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun _ p => (List.range p.1).map (p.2, ·)) hIndexed
    (hOne.comp (ComputableInPolyTime.snd _ _))

private theorem getD_segmentSlots_offset (l : List ℕ) (start y z : ℕ)
    (hy : y < l.length) (hz : z < l.getD y 0) :
    ( (l.zipIdx start).flatMap fun (n, i) =>
      (List.range n).map (i, ·)).getD ((l.take y).sum + z) (0, 0) =
      (start + y, z) := by
  induction l generalizing start y with
  | nil => simp at hy
  | cons n rest ih =>
    cases y with
    | zero =>
      have hz' : z < n := by simpa using hz
      have hi : z < ((List.range n).map (start, ·)).length := by simpa using hz'
      simp only [List.take_zero, List.sum_nil, Nat.zero_add, Nat.add_zero,
        List.zipIdx_cons, List.flatMap_cons]
      rw [List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range]
    | succ y =>
      have hy' : y < rest.length := by simpa using hy
      have hz' : z < rest.getD y 0 := by simpa using hz
      simp only [List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons, List.sum_cons]
      have hIdx : n + (rest.take y).sum + z = ((List.range n).map (start, ·)).length +
          ((rest.take y).sum + z) := by simp [Nat.add_assoc]
      rw [hIdx, List.getD_append_right]
      · simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
        exact (ih (start + 1) y hy' hz').trans (by congr 1; omega)
      · omega

theorem tileSegmentSlots_get {B : ℕ} (P : Partition B) (B' : ℕ) (x y : Fin B)
    (z : Fin (P.segmentCount (x, y) B')) :
    (tileSegmentSlots B B' (partitionDescription P) x.val).getD
      (finSigmaFinEquiv (⟨y, z⟩ : Σ p : Fin B, Fin (P.segmentCount (x, p) B'))).val
      (0, 0) = (y.val, z.val) := by
  unfold tileSegmentSlots
  rw [finSigmaFinEquiv_apply, ← rawSegmentRow_prefix B' P x y]
  simpa only [Nat.zero_add] using getD_segmentSlots_offset
    (rawSegmentRow B B' (partitionDescription P) x.val) 0 y.val z.val (by
      rw [rawSegmentRow, List.length_map, List.length_range]
      exact y.isLt) (by
        rw [rawSegmentRow_eq]
        have h : y.val < ((List.finRange B).map (fun p => P.segmentCount (x, p) B')).length := by
          simpa only [List.length_map, List.length_finRange] using y.isLt
        rw [List.getD_eq_getElem _ _ h, List.getElem_map, List.getElem_finRange]
        exact z.isLt)

def tileCrossColumns (B B' : ℕ) (parts : PartitionDescription) (x b : ℕ) : ℕ × ℕ × ℕ :=
  let slots := tileSegmentSlots B B' parts x
  let yz := slots.getD (b % slots.length) (0, 0)
  (b / slots.length, yz.1, yz.2)

theorem tileCrossColumns_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × PartitionDescription) × ℕ × ℕ =>
        tileCrossColumns p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encProd encUnary partitionOutputEncoding)) PublicRowEncoding)
      (encProd encUnary PublicRowEncoding) := by
  let hP := ComputableInPolyTime.id' (encIn :=
    encProd (encProd encUnary (encProd encUnary partitionOutputEncoding)) PublicRowEncoding)
  have hSlots := tileSegmentSlots_polyTime.comp (hP.fst'.prod hP.snd'.fst')
  have hLen := (ComputableInPolyTime.length_list PublicRowEncoding).comp hSlots
  have hBucket := ComputableInPolyTime.unary_div' hP.snd'.snd' hLen
  have hOffset := ComputableInPolyTime.unary_mod' hP.snd'.snd' hLen
  exact hBucket.prod (ComputableInPolyTime.listGetDWithInput hSlots hOffset (0, 0))

theorem tileSegmentSlots_length {B : ℕ} (P : Partition B) (B' : ℕ) (x : Fin B) :
    (tileSegmentSlots B B' (partitionDescription P) x.val).length =
      crossBucketsPerOriginal P B' x := by
  unfold tileSegmentSlots
  rw [List.length_flatMap]
  have hLen : (fun (p : ℕ × ℕ) => ((List.range p.1).map (p.2, ·)).length) = Prod.fst := by
    funext p
    simp
  rw [hLen]
  rw [List.zipIdx_map_fst, rawSegmentRow_eq, List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

theorem tileCrossColumns_eq {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (b : (crossRawShape sh addr P B').Bucket) :
    let d := crossRawBucket b
    tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val =
      (d.2.1.val, d.2.2.1.val, d.2.2.2.val) := by
  let d := crossRawBucket b
  let q := (finProdFinEquiv.symm b.2 :
    Fin (sh.buckets d.1.1) × Fin (crossBucketsPerOriginal P B' d.1.2))
  have hMod : b.2.val % crossBucketsPerOriginal P B' d.1.2 = q.2.val := rfl
  have hDiv : b.2.val / crossBucketsPerOriginal P B' d.1.2 = q.1.val := rfl
  have hSig : finSigmaFinEquiv d.2.2 = q.2 := finSigmaFinEquiv.apply_symm_apply q.2
  change tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val = _
  dsimp only [tileCrossColumns]
  rw [tileSegmentSlots_length, hDiv, hMod, ← hSig, tileSegmentSlots_get]
  rfl

def tileSegmentColumn (B B' : ℕ) (parts : PartitionDescription) (x y z col : ℕ) : ℕ :=
  let l := rawCrossList B parts (x, y)
  l.getD (z * B' + col) (l.getD (z * B') 0)

theorem tileSegmentColumn_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × PartitionDescription) × ℕ × ℕ × ℕ × ℕ =>
        tileSegmentColumn p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd encUnary (encProd encUnary partitionOutputEncoding))
        (encProd encUnary (encProd encUnary PublicRowEncoding))) encUnary := by
  let hP := ComputableInPolyTime.id' (encIn :=
    encProd (encProd encUnary (encProd encUnary partitionOutputEncoding))
      (encProd encUnary (encProd encUnary PublicRowEncoding)))
  let hX := hP.snd'.fst'
  let hY := hP.snd'.snd'.fst'
  have hX' := ComputableInPolyTime.unary_to_binary.comp hX
  have hY' := ComputableInPolyTime.unary_to_binary.comp hY
  have hList := rawCrossList_polyTime.comp
    (hP.fst'.fst'.prod (hP.fst'.snd'.snd'.prod (hX'.prod hY')))
  have hStart := ComputableInPolyTime.unary_mul' hP.snd'.snd'.snd'.fst' hP.fst'.snd'.fst'
  have hFirst := ComputableInPolyTime.listGetDWithInput hList hStart 0
  have hIndex := ComputableInPolyTime.unary_add' hStart hP.snd'.snd'.snd'.snd'
  have hAt := ComputableInPolyTime.listGetDWithInput hList hIndex 0
  have hIn := ComputableInPolyTime.unary_lt' hIndex
    ((ComputableInPolyTime.length_list encUnary).comp hList)
  refine (hIn.ite' hAt hFirst).of_enc_eq fun p => congrArg encUnary ?_
  unfold tileSegmentColumn
  simp only [Function.comp_apply]
  split
  · rename_i h
    have h' := of_decide_eq_true h
    rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h']
  · rename_i h
    rw [decide_eq_true_eq] at h
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]

theorem tileSegmentColumn_eq {B B' : ℕ} (P : Partition B) (x y : Fin B)
    (z : Fin (P.segmentCount (x, y) B')) (col : Fin B') :
    tileSegmentColumn B B' (partitionDescription P) x.val y.val z.val col.val =
      (P.segmentEntry (x, y) B' z col).val := by
  dsimp only [tileSegmentColumn, Partition.segmentEntry]
  rw [rawCrossList_eq P (x, y)]
  have hStart := P.segmentStart_lt (x, y) (Fin.pos col) z
  by_cases h : z.val * B' + col.val < (P.crossList (x, y)).length
  · rw [dite_eq_left h, List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h), List.getElem_map]
  · rw [dite_eq_right h, List.getD_eq_default _ _ (by simpa only [List.length_map] using Nat.le_of_not_gt h),
      List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hStart), List.getElem_map]

end Obfuscation.Bilinear

end
