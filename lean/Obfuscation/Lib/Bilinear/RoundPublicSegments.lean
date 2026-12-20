module

public import Obfuscation.Lib.Bilinear.RoundPublicDirect
public import Obfuscation.Lib.Bilinear.LayerPositions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange

/-!
Outside Lean: cslib-frontier polynomial-time composition (`anyWithInput`, `filterWithInput`,
`contains`, `binary_to_unary_bounded`, `unary_sum`, `unary_div'`, `range`,
`replicate`), Mathlib.Algebra.BigOperators.Fin (`List.sum_ofFn`) and
Mathlib.Algebra.Order.Floor.Div (`Nat.ceilDiv_eq_add_pred_div`).

Checks the explicit cross lists and segment counts used in the publicly computed child
shapes and index maps of lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding
open scoped BigOperators

def describeGridCells {B : ℕ} (S : Finset (GridCell B)) : List PartitionCell :=
  ((gridCellOrder B).filter fun c => decide (c ∈ S)).map fun c => (c.1.val, c.2.val)

theorem describeGridCells_mem {B : ℕ} (S : Finset (GridCell B)) (c : GridCell B) :
    (c.1.val, c.2.val) ∈ describeGridCells S ↔ c ∈ S := by
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    have hdc : d = c :=
      Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
    exact hdc ▸ of_decide_eq_true (List.mem_filter.mp hd).2
  · intro h
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨gridCell_mem_order c, decide_eq_true h⟩)

def rawCrossList (B : ℕ) (parts : PartitionDescription) (c : PartitionCell) : List ℕ :=
  if parts.1.contains c then
    (List.range B).filter fun y =>
      parts.2.any fun C => C.contains (c.1, y) && C.any fun d => d.2 == c.2
  else []

abbrev CrossListInputEncoding :=
  encProd encUnary (encProd partitionOutputEncoding PartitionCellEncoding)

theorem rawCrossList_polyTime :
    ComputableInPolyTime (fun p : ℕ × PartitionDescription × PartitionCell =>
      rawCrossList p.1 p.2.1 p.2.2) CrossListInputEncoding (encList encUnary) := by
  let hIn := ComputableInPolyTime.id' (encIn := CrossListInputEncoding)
  have hExceptional := ComputableInPolyTime.contains hIn.snd'.fst'.fst' hIn.snd'.snd'
  let hBase := ComputableInPolyTime.fst CrossListInputEncoding encUnary
  let hY := ComputableInPolyTime.snd CrossListInputEncoding encUnary
  let hArg := ComputableInPolyTime.fst (encProd CrossListInputEncoding encUnary) PartitionGridEncoding
  let hMatch := ComputableInPolyTime.snd (encProd CrossListInputEncoding encUnary) PartitionGridEncoding
  let hPair := ComputableInPolyTime.fst (encProd (encProd CrossListInputEncoding encUnary)
    PartitionGridEncoding) PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd (encProd (encProd CrossListInputEncoding encUnary)
    PartitionGridEncoding) PartitionCellEncoding
  have hPos := hArg.fst'.snd'.snd'.fst'.prod (ComputableInPolyTime.unary_to_binary.comp hArg.snd')
  have hMembership := ComputableInPolyTime.contains hMatch hPos
  have hColumnTest : ComputableInPolyTime (fun p : (((ℕ × PartitionDescription × PartitionCell) × ℕ) ×
      List PartitionCell) × PartitionCell => p.2.2 == p.1.1.1.2.2.2)
      (encProd (encProd (encProd CrossListInputEncoding encUnary) PartitionGridEncoding)
        PartitionCellEncoding) encBool :=
    (ComputableInPolyTime.decide_eq' hCell.snd' hPair.fst'.fst'.snd'.snd'.snd').of_enc_eq
      fun _ => by simp only [Bool.beq_eq_decide_eq]
  have hColumn := ComputableInPolyTime.anyWithInput
    (test := fun (p : ((ℕ × PartitionDescription × PartitionCell) × ℕ) × List PartitionCell) d =>
      d.2 == p.1.1.2.2.2) hMatch hColumnTest
  have hMatchTest : ComputableInPolyTime
      (fun p : ((ℕ × PartitionDescription × PartitionCell) × ℕ) × List PartitionCell =>
        p.2.contains (p.1.1.2.2.1, p.1.2) && p.2.any fun d => d.2 == p.1.1.2.2.2)
      (encProd (encProd CrossListInputEncoding encUnary) PartitionGridEncoding) encBool :=
    ComputableInPolyTime.bool_and.comp (hMembership.prod hColumn)
  have hSome := ComputableInPolyTime.anyWithInput
    (test := fun (p : (ℕ × PartitionDescription × PartitionCell) × ℕ) C =>
      C.contains (p.1.2.2.1, p.2) && C.any fun d => d.2 == p.1.2.2.2)
    hBase.snd'.fst'.snd' hMatchTest
  have hFiltered := ComputableInPolyTime.filterWithInput
    (test := fun (p : ℕ × PartitionDescription × PartitionCell) y =>
      p.2.1.2.any fun C => C.contains (p.2.2.1, y) && C.any fun d => d.2 == p.2.2.2)
    (ComputableInPolyTime.range.comp hIn.fst') hSome
  exact hExceptional.ite hFiltered (ComputableInPolyTime.const [])

theorem rawCrossList_eq {B : ℕ} (P : Partition B) (c : GridCell B) :
    rawCrossList B (partitionDescription P) (c.1.val, c.2.val) =
      (P.crossList c).map Fin.val := by
  unfold rawCrossList Partition.crossList
  have hExc : ((partitionDescription P).1.contains (c.1.val, c.2.val)) = true ↔ c ∈ P.exceptional :=
    List.contains_iff_mem.trans (describeGridCells_mem P.exceptional c)
  by_cases hc : c ∈ P.exceptional
  · rw [ite_eq_left hc, ite_eq_left (hExc.mpr hc), range_eq_finRange, List.filter_map]
    congr 1
    apply List.filter_congr
    intro y _
    simp only [Function.comp_apply, partitionDescription]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, List.mem_map, List.contains_iff_mem,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, hcy, d, hd, hCol⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      let A : Finset (GridCell B) := C
      have hPair : (c.1, y) ∈ A := (describeGridCells_mem A (c.1, y)).1 hcy
      have hOther := of_decide_eq_true (List.mem_filter.mp hp).2
      exact ⟨A, List.mem_toFinset.mpr hC, hPair, p, hOther, Fin.ext hCol⟩
    · rintro ⟨C, hC, hcy, d, hd, hCol⟩
      refine ⟨describeGridCells C, ⟨C, List.mem_toFinset.mp hC, rfl⟩,
        (describeGridCells_mem C (c.1, y)).2 hcy, (d.1.val, d.2.val), ?_, congrArg Fin.val hCol⟩
      exact (describeGridCells_mem C d).2 hd
  · have hExc' : ¬(partitionDescription P).1.contains (c.1.val, c.2.val) = true := fun h => hc (hExc.mp h)
    rw [ite_eq_right hc, ite_eq_right hExc']
    rfl

def rawSegmentRow (B B' : ℕ) (parts : PartitionDescription) (x : ℕ) : List ℕ :=
  (List.range B).map fun y => (rawCrossList B parts (x, y)).length ⌈/⌉ B'

private abbrev SegmentInputEncoding :=
  encProd encUnary (encProd encUnary (encProd partitionOutputEncoding encUnary))

theorem rawSegmentRow_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × PartitionDescription × ℕ => rawSegmentRow p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd partitionOutputEncoding encUnary))) (encList encUnary) := by
  let hInput := ComputableInPolyTime.id' (encIn := SegmentInputEncoding)
  let hRow := ComputableInPolyTime.fst SegmentInputEncoding encUnary
  let hY := ComputableInPolyTime.snd SegmentInputEncoding encUnary
  have hX := ComputableInPolyTime.unary_to_binary.comp hRow.snd'.snd'.snd'
  have hCol := ComputableInPolyTime.unary_to_binary.comp hY
  have hList := rawCrossList_polyTime.comp (hRow.fst'.prod (hRow.snd'.snd'.fst'.prod (hX.prod hCol)))
  have hLen := (ComputableInPolyTime.length_list encUnary).comp hList
  have hWidth := hRow.snd'.fst'
  have hCount : ComputableInPolyTime (fun p : (ℕ × ℕ × PartitionDescription × ℕ) × ℕ =>
      (rawCrossList p.1.1 p.1.2.2.1 (p.1.2.2.2, p.2)).length ⌈/⌉ p.1.2.1)
      (encProd SegmentInputEncoding encUnary) encUnary := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    exact ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.unary_add' hLen hWidth).prod (ComputableInPolyTime.const 1))) hWidth
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ × PartitionDescription × ℕ) y =>
      (rawCrossList p.1 p.2.2.1 (p.2.2.2, y)).length ⌈/⌉ p.2.1)
    (ComputableInPolyTime.range.comp hInput.fst') hCount

theorem rawSegmentRow_eq {B : ℕ} (B' : ℕ) (P : Partition B) (x : Fin B) :
    rawSegmentRow B B' (partitionDescription P) x.val =
      (List.finRange B).map fun y => P.segmentCount (x, y) B' := by
  rw [rawSegmentRow, range_eq_finRange, List.map_map]
  apply List.map_congr_left
  intro y _
  have hLength := congrArg List.length (rawCrossList_eq P (x, y))
  simp only [List.length_map] at hLength
  change (rawCrossList B (partitionDescription P) (x.val, y.val)).length ⌈/⌉ B' = _
  rw [hLength]
  rfl

def rawCrossBucketCounts (B B' : ℕ) (parts : PartitionDescription) : List ℕ :=
  (List.range B).map fun x => (rawSegmentRow B B' parts x).sum

theorem rawCrossBucketCounts_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × PartitionDescription => rawCrossBucketCounts p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary partitionOutputEncoding)) (encList encUnary) := by
  let input := encProd encUnary (encProd encUnary partitionOutputEncoding)
  let hB := ComputableInPolyTime.fst encUnary (encProd encUnary partitionOutputEncoding)
  let hInput := ComputableInPolyTime.fst input encUnary
  let hX := ComputableInPolyTime.snd input encUnary
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ × PartitionDescription) x => (rawSegmentRow p.1 p.2.1 p.2.2 x).sum)
    (ComputableInPolyTime.range.comp hB)
    (ComputableInPolyTime.unary_sum.comp
      (rawSegmentRow_polyTime.comp (hInput.fst'.prod (hInput.snd'.fst'.prod (hInput.snd'.snd'.prod hX)))))

theorem rawCrossBucketCounts_eq {B : ℕ} (B' : ℕ) (P : Partition B) (x : Fin B) :
    (rawCrossBucketCounts B B' (partitionDescription P)).getD x.val 0 = crossBucketsPerOriginal P B' x := by
  unfold rawCrossBucketCounts
  rw [List.getD_eq_getElem, List.getElem_map, List.getElem_range, rawSegmentRow_eq]
  · rw [List.finRange, List.map_ofFn, List.sum_ofFn, crossBucketsPerOriginal]
    rfl
  · simpa only [List.length_map, List.length_range] using x.isLt

theorem rawSegmentRow_prefix {B : ℕ} (B' : ℕ) (P : Partition B) (x y : Fin B) :
    ((rawSegmentRow B B' (partitionDescription P) x.val).take y.val).sum =
      ∑ j : Fin y.val, P.segmentCount (x, Fin.castLE y.isLt.le j) B' := by
  have hRead (j : Fin y.val) :
      (rawCrossList B (partitionDescription P) (x.val, j.val)).length ⌈/⌉ B' =
        P.segmentCount (x, Fin.castLE y.isLt.le j) B' := by
    have hl := congrArg List.length (rawCrossList_eq P (x, Fin.castLE y.isLt.le j))
    simp only [List.length_map, Fin.val_castLE] at hl
    rw [hl]
    rfl
  rw [rawSegmentRow, ← List.map_take, List.take_range, Nat.min_eq_left y.isLt.le, range_eq_finRange,
    List.map_map, List.finRange, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun j _ => hRead j

def rawWeightedBucketCounts (B B' : ℕ) : List ℕ :=
  List.replicate B (B / B')

theorem rawWeightedBucketCounts_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawWeightedBucketCounts p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) :=
  ComputableInPolyTime.replicate (ComputableInPolyTime.fst _ _) ComputableInPolyTime.unary_div

theorem rawWeightedBucketCounts_eq {B : ℕ} (B' : ℕ) (x : Fin B) :
    (rawWeightedBucketCounts B B').getD x.val 0 = B / B' := by
  rw [rawWeightedBucketCounts, List.getD_eq_getElem, List.getElem_replicate]
  simpa only [List.length_replicate] using x.isLt

end Obfuscation.Bilinear

end
