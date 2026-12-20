module

public import Obfuscation.Lib.Bilinear.RoundPublicSegments
public import Obfuscation.Lib.Bilinear.CrossCellFacts
public import Obfuscation.Lib.Bilinear.WeightedCellFacts
public import Obfuscation.Lib.Bilinear.CrossListFacts
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange

/-!
Outside Lean: Mathlib.Logic.Equiv.Fin.Basic (`finProdFinEquiv`),
Mathlib.Algebra.BigOperators.Fin (`finSigmaFinEquiv_apply`), and
Mathlib.Data.List.FinRange (`List.idxOf_finRange`).

Checks the natural-number coordinates of the cross and weighted child addresses
in lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding
open scoped BigOperators

def rawReducedHistoryIndex (children : List PublicSplitHistory) (history place : ℕ) : ℕ :=
  (children.map Prod.fst).idxOf (history, place)

theorem rawReducedHistoryIndex_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (counts : List ℕ) (bucketCount : Fin B → ℕ) (hCount : ∀ x : Fin B, counts.getD x.val 0 = bucketCount x)
    (i : (splitShape sh addr B (fun p => sh.buckets p.1 * bucketCount p.2)).reduce.History) :
    let raw := splitShape sh addr B fun p => sh.buckets p.1 * bucketCount p.2
    let t : sh.History × Fin B := finProdFinEquiv.symm (raw.liveHistory i)
    rawReducedHistoryIndex (rawReducedHistories B counts (publicHistories sh addr)) t.1.val t.2.val =
      i.val := by
  let raw := splitShape sh addr B fun p => sh.buckets p.1 * bucketCount p.2
  let f (j : raw.reduce.History) : ℕ × ℕ :=
    let s : sh.History × Fin B := finProdFinEquiv.symm (raw.liveHistory j)
    (s.1.val, s.2.val)
  have hf : Function.Injective f := by
    intro j j' he
    apply raw.liveHistory.injective
    apply (finProdFinEquiv.symm : raw.History ≃ sh.History × Fin B).injective
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  unfold rawReducedHistoryIndex
  rw [rawReducedHistories_eq sh addr counts bucketCount hCount, List.map_map]
  change ((List.finRange raw.reduce.historyCount).map f).idxOf (f i) = _
  rw [idxOf_map_injective hf, List.idxOf_finRange]

theorem publicGroup_get_row {M m B : ℕ} {sh : Shape M} {addr : Fin M → Fin m} {h : sh.History}
    (g : RowGroup sh addr B h) (x : Fin B) :
    (publicGroup g).2.2.getD x.val 0 = (g.row x).val.val := by
  unfold publicGroup
  rw [List.getD_eq_getElem, List.getElem_map, List.getElem_finRange]
  · congr 2
  · simpa only [List.length_map, List.length_finRange] using x.isLt

def rawWeightedTarget (B B' : ℕ) (children : List PublicSplitHistory)
    (g : PublicGrid) (c : PartitionCell) : List ℕ :=
  [rawReducedHistoryIndex children g.1.1 c.1,
    g.1.2 * (B / B') + c.2 / B',
    g.2.2.2.getD c.1 0, c.2 % B']

def rawCrossTarget (B B' : ℕ) (parts : PartitionDescription) (children : List PublicSplitHistory)
    (g : PublicGrid) (c c' : PartitionCell) : List ℕ :=
  let segmentRow := rawSegmentRow B B' parts c'.1
  let i := (rawCrossList B parts (c'.1, c.2)).idxOf c'.2
  [rawReducedHistoryIndex children g.1.1 c'.1,
    g.1.2 * segmentRow.sum + ((segmentRow.take c.2).sum + i / B'),
    g.2.2.2.getD c'.1 0, i % B']

private theorem finProdFinEquiv_inv_val {A B : ℕ} (i : Fin (A * B)) :
    i.val = B * (finProdFinEquiv.symm i).1.val + (finProdFinEquiv.symm i).2.val := by
  have hi := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  simpa only [finProdFinEquiv_apply_val, Nat.add_comm] using hi.symm

theorem rawWeightedTarget_eq {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (hdiv : B' ∣ B) (g : Grid sh addr B) (c : GridCell B) :
    rawWeightedTarget B B' (rawReducedHistories B (rawWeightedBucketCounts B B') (publicHistories sh addr))
      (publicGrid g) (c.1.val, c.2.val) =
      (weightedCellUsing sh addr hdiv g c).elim [] Shape.Cell.code := by
  let raw := weightedRawShape sh addr B B'
  obtain ⟨t, ht⟩ := weightedCell_total hdiv g c
  let d := weightedRawBucket (raw.liftBucket t.bucket)
  let p := (weightedColumn B B' hdiv).symm c.2
  have hc : d.1 = (g.bucket.1, c.1) ∧ d.2.1.val = g.bucket.2.val ∧ d.2.2 = p.1 ∧
      t.column = p.2 ∧ t.row.val = (g.group.row c.1).val := by
    have hFind := List.find?_some (show _ = some t from ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at hFind
    tauto
  obtain ⟨hHist, hBucket, hPlace, hColumn, hRow⟩ := hc
  have hHistory := rawReducedHistoryIndex_eq sh addr (rawWeightedBucketCounts B B') (fun _ => B / B')
    (rawWeightedBucketCounts_eq B') t.bucket.1
  change rawReducedHistoryIndex (rawReducedHistories B (rawWeightedBucketCounts B B')
    (publicHistories sh addr)) d.1.1.val d.1.2.val = t.bucket.1.val at hHistory
  rw [hHist] at hHistory
  have hSlot : t.bucket.2.val = (B / B') * d.2.1.val + d.2.2.val := by
    have := finProdFinEquiv_inv_val (A := sh.buckets d.1.1) (B := B / B') (raw.liftBucket t.bucket).2
    exact this
  have hY : p.1.val = c.2.val / B' := rfl
  have hZ : p.2.val = c.2.val % B' := rfl
  rw [ht]
  simp only [Option.elim_some, rawWeightedTarget, publicGrid, Shape.Cell.code]
  rw [hHistory, publicGroup_get_row, hSlot, hBucket, hPlace, hY, hColumn, hZ, hRow, Nat.mul_comm]

theorem rawCrossTarget_eq {M m B B' r : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (hB' : 0 < B') (g : Grid sh addr B) (c c' : GridCell B)
    (hc : c'.2 ∈ (partition B r).crossList (c'.1, c.2)) :
    let P := partition B r
    let parts := partitionDescription P
    let children := rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh addr)
    rawCrossTarget B B' parts children (publicGrid g) (c.1.val, c.2.val) (c'.1.val, c'.2.val) =
      (crossCellUsing sh addr P B' g c c').elim [] Shape.Cell.code := by
  let P := partition B r
  let parts := partitionDescription P
  let raw := crossRawShape sh addr P B'
  obtain ⟨t, ht⟩ := crossCellUsing_total hB' g c c' hc
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hc)
  let d := crossRawBucket (raw.liftBucket t.bucket)
  obtain ⟨hHist, hBucket, hY, hZ, hColumn, hRow⟩ := crossCellUsing_coords hi ht
  change d.1 = (g.bucket.1, c'.1) at hHist
  change d.2.1.val = g.bucket.2.val at hBucket
  change d.2.2.1 = c.2 at hY
  change d.2.2.2.val = i / B' at hZ
  have hHistory := rawReducedHistoryIndex_eq sh addr (rawCrossBucketCounts B B' parts)
    (crossBucketsPerOriginal P B') (rawCrossBucketCounts_eq B' P) t.bucket.1
  change rawReducedHistoryIndex (rawReducedHistories B (rawCrossBucketCounts B B' parts)
    (publicHistories sh addr)) d.1.1.val d.1.2.val = t.bucket.1.val at hHistory
  rw [hHist] at hHistory
  have hIdx : (rawCrossList B parts (c'.1.val, c.2.val)).idxOf c'.2.val = i := by
    rw [show parts = partitionDescription P from rfl, rawCrossList_eq P (c'.1, c.2),
      idxOf_map_injective Fin.val_injective]
    obtain ⟨hlt, hGet, _⟩ := List.idxOf?_eq_some_iff.mp hi
    rw [← hGet]
    exact (P.crossList_nodup (c'.1, c.2)).idxOf_getElem _ hlt
  have hSlot : t.bucket.2.val = crossBucketsPerOriginal P B' d.1.2 * d.2.1.val +
      (∑ j : Fin d.2.2.1.val, P.segmentCount (d.1.2, Fin.castLE d.2.2.1.isLt.le j) B') +
      d.2.2.2.val := by
    let pair : Fin (sh.buckets d.1.1) × Fin (crossBucketsPerOriginal P B' d.1.2) :=
      finProdFinEquiv.symm (raw.liftBucket t.bucket).2
    have hProd : t.bucket.2.val = crossBucketsPerOriginal P B' d.1.2 * d.2.1.val + pair.2.val :=
      finProdFinEquiv_inv_val (raw.liftBucket t.bucket).2
    have hSigma : (finSigmaFinEquiv d.2.2).val = pair.2.val :=
      congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply pair.2)
    rw [← hSigma, finSigmaFinEquiv_apply] at hProd
    exact hProd.trans (Nat.add_assoc _ _ _).symm
  have hSlots' : t.bucket.2.val = g.bucket.2.val * (rawSegmentRow B B' parts c'.1.val).sum +
      (((rawSegmentRow B B' parts c'.1.val).take c.2.val).sum + i / B') := by
    rw [rawSegmentRow_prefix, rawSegmentRow_eq]
    have hs : ((List.finRange B).map fun y => P.segmentCount (c'.1, y) B').sum =
        crossBucketsPerOriginal P B' c'.1 := by
      rw [List.finRange, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hs, hSlot, hBucket, hZ]
    have hp : d.1.2 = c'.1 := congrArg Prod.snd hHist
    have hPrefix := congrArg₂ (fun (x y : Fin B) =>
      ∑ j : Fin y.val, P.segmentCount (x, Fin.castLE y.isLt.le j) B') hp hY
    rw [hPrefix, hp]
    ac_rfl
  change rawCrossTarget B B' parts
    (rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh addr))
    (publicGrid g) (c.1.val, c.2.val) (c'.1.val, c'.2.val) =
      (crossCellUsing sh addr P B' g c c').elim [] Shape.Cell.code
  rw [ht]
  simp only [Option.elim_some, rawCrossTarget, publicGrid, Shape.Cell.code]
  rw [hIdx, hHistory, publicGroup_get_row, hSlots', hColumn, hRow]

end Obfuscation.Bilinear

end
