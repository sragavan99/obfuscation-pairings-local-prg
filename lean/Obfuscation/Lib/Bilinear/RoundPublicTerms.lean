module

public import Obfuscation.Lib.Bilinear.RoundPublicTargetPrograms
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier polynomial-time list composition (`zipIdx`, `mapWithInput`,
`flatMapWithInput`, `filterWithInput`, `listAppend'`, `cons'`), and the Lean list
ordering lemmas (`List.zipIdx_map`, `List.map_flatMap`, `List.filter_map`).

Checks enumeration and public encoding of the matching, weighted and cross records in
lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev PublicMatchingTerm := ℕ × PartitionCell
abbrev PublicCrossTerm := ℕ × PartitionCell × PartitionCell
abbrev PublicMatchingTermEncoding := encProd encUnary PartitionCellEncoding
abbrev PublicCrossTermEncoding := encProd encUnary (encProd PartitionCellEncoding PartitionCellEncoding)

def rawMatchingTerms (pieces : List (List PartitionCell)) : List PublicMatchingTerm :=
  pieces.zipIdx.flatMap fun (C, j) => C.map fun c => (j, c)

def rawCrossTerms (pieces : List (List PartitionCell)) : List PublicCrossTerm :=
  pieces.zipIdx.flatMap fun (C, j) =>
    C.flatMap fun c => (C.filter (· != c)).map fun c' => (j, c, c')

theorem rawMatchingTerms_polyTime :
    ComputableInPolyTime rawMatchingTerms (encList PartitionGridEncoding) (encList PublicMatchingTermEncoding) := by
  let eTag := encProd PartitionGridEncoding encUnary
  let hTag := ComputableInPolyTime.fst eTag PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd eTag PartitionCellEncoding
  have hPiece := ComputableInPolyTime.mapWithInput
    (f := fun (p : List PartitionCell × ℕ) c => (p.2, c))
    (ComputableInPolyTime.fst PartitionGridEncoding encUnary) (hTag.snd'.prod hCell)
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : List (List PartitionCell)) (p : List PartitionCell × ℕ) => p.1.map fun c => (p.2, c))
    (ComputableInPolyTime.zipIdx PartitionGridEncoding) (hPiece.comp (ComputableInPolyTime.snd _ _))

theorem rawCrossTerms_polyTime :
    ComputableInPolyTime rawCrossTerms (encList PartitionGridEncoding) (encList PublicCrossTermEncoding) := by
  let eTag := encProd PartitionGridEncoding encUnary
  let eOne := encProd eTag PartitionCellEncoding
  let hTag := ComputableInPolyTime.fst eTag PartitionCellEncoding
  let hOne := ComputableInPolyTime.snd eTag PartitionCellEncoding
  let hPrefix := ComputableInPolyTime.fst eOne PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd eOne PartitionCellEncoding
  have hDifferent : ComputableInPolyTime (fun p : ((List PartitionCell × ℕ) × PartitionCell) × PartitionCell =>
      p.2 != p.1.2) (encProd eOne PartitionCellEncoding) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hCell hPrefix.snd')).of_enc_eq
      fun _ => by simp only [Function.comp_apply, bne, Bool.beq_eq_decide_eq]
  have hOther := ComputableInPolyTime.filterWithInput
    (test := fun (p : (List PartitionCell × ℕ) × PartitionCell) c => c != p.2)
    hTag.fst' hDifferent
  have hPartners := ComputableInPolyTime.mapWithInput
    (f := fun (p : (List PartitionCell × ℕ) × PartitionCell) c' => (p.1.2, p.2, c'))
    hOther (hPrefix.fst'.snd'.prod (hPrefix.snd'.prod hCell))
  have hPiece := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : List PartitionCell × ℕ) c => (p.1.filter (· != c)).map fun c' => (p.2, c, c'))
    (ComputableInPolyTime.fst PartitionGridEncoding encUnary) hPartners
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : List (List PartitionCell)) (p : List PartitionCell × ℕ) =>
      p.1.flatMap fun c => (p.1.filter (· != c)).map fun c' => (p.2, c, c'))
    (ComputableInPolyTime.zipIdx PartitionGridEncoding) (hPiece.comp (ComputableInPolyTime.snd _ _))

def rawMatchingRecord (B : ℕ) (g : PublicGrid) (t : PublicMatchingTerm) : List ℕ :=
  let c := boundedGridCell B t.2
  rawGridCode g ++ [t.1, c.1, c.2]

def rawWeightedRecord (B B' : ℕ) (children : List PublicSplitHistory) (g : PublicGrid)
    (t : PublicMatchingTerm) : List ℕ :=
  rawMatchingRecord B g t ++ rawWeightedTarget B B' children g (boundedGridCell B t.2)

def rawCrossRecord (B B' : ℕ) (parts : PartitionDescription) (children : List PublicSplitHistory)
    (g : PublicGrid) (t : PublicCrossTerm) : List ℕ :=
  let c := boundedGridCell B t.2.1
  let c' := boundedGridCell B t.2.2
  rawGridCode g ++ [t.1, c.1, c.2, c'.1, c'.2] ++ rawCrossTarget B B' parts children g c c'

abbrev MatchingRecordEncoding := encProd encUnary (encProd PublicGridEncoding PublicMatchingTermEncoding)

theorem rawMatchingRecord_polyTime :
    ComputableInPolyTime (fun p : ℕ × PublicGrid × PublicMatchingTerm => rawMatchingRecord p.1 p.2.1 p.2.2)
      MatchingRecordEncoding (encList encUnary) := by
  let hPar := ComputableInPolyTime.id' (encIn := MatchingRecordEncoding)
  have hGrid := rawGridCode_polyTime.comp hPar.snd'.fst'
  have hCell := boundedGridCell_polyTime.comp (hPar.fst'.prod hPar.snd'.snd'.snd')
  have hTags := ComputableInPolyTime.cons' hPar.snd'.snd'.fst'
    (ComputableInPolyTime.cons' hCell.fst' (ComputableInPolyTime.cons' hCell.snd' (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.listAppend' hGrid hTags

abbrev WeightedRecordEncoding := encProd encUnary (encProd encUnary (encProd
  (encList PublicSplitHistoryEncoding) (encProd PublicGridEncoding PublicMatchingTermEncoding)))

theorem rawWeightedRecord_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List PublicSplitHistory × PublicGrid × PublicMatchingTerm =>
      rawWeightedRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      WeightedRecordEncoding (encList encUnary) := by
  let hP := ComputableInPolyTime.id' (encIn := WeightedRecordEncoding)
  have hTags := rawMatchingRecord_polyTime.comp (hP.fst'.prod hP.snd'.snd'.snd')
  have hCell := boundedGridCell_polyTime.comp (hP.fst'.prod hP.snd'.snd'.snd'.snd'.snd')
  have hTarget := rawWeightedTarget_polyTime.comp
    (hP.fst'.prod (hP.snd'.fst'.prod (hP.snd'.snd'.fst'.prod (hP.snd'.snd'.snd'.fst'.prod hCell))))
  exact ComputableInPolyTime.listAppend' hTags hTarget

abbrev CrossRecordEncoding :=
  encProd (encProd encUnary (encProd encUnary partitionOutputEncoding))
    (encProd (encList PublicSplitHistoryEncoding) (encProd PublicGridEncoding PublicCrossTermEncoding))

theorem rawCrossRecord_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × PartitionDescription) ×
        List PublicSplitHistory × PublicGrid × PublicCrossTerm =>
      rawCrossRecord p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      CrossRecordEncoding (encList encUnary) := by
  let hP := ComputableInPolyTime.id' (encIn := CrossRecordEncoding)
  let hG := hP.snd'.snd'.fst'
  let hT := hP.snd'.snd'.snd'
  have hCell := boundedGridCell_polyTime.comp (hP.fst'.fst'.prod hT.snd'.fst')
  have hCell' := boundedGridCell_polyTime.comp (hP.fst'.fst'.prod hT.snd'.snd')
  have hTags := ComputableInPolyTime.cons' hT.fst'
    (ComputableInPolyTime.cons' hCell.fst' (ComputableInPolyTime.cons' hCell.snd'
      (ComputableInPolyTime.cons' hCell'.fst' (ComputableInPolyTime.cons' hCell'.snd'
        (ComputableInPolyTime.const [])))))
  have hTarget := rawCrossTarget_polyTime.comp
    (hP.fst'.prod (hP.snd'.fst'.prod (hG.prod (hCell.prod hCell'))))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (rawGridCode_polyTime.comp hG) hTags) hTarget

/-- Traverse grids in grid order, emitting their records in the supplied term order. -/
def rawTermRecords {Source : Type} (grids : List PublicGrid) (terms : List Source)
    (record : PublicGrid → Source → List ℕ) : List (List ℕ) :=
  grids.flatMap fun g => terms.map (record g)

theorem rawTermRecords_polyTime {Input Source : Type}
    {encIn : Input ↪ List Bool} {encSource : Source ↪ List Bool}
    {grids : Input → List PublicGrid} {terms : Input → List Source}
    {record : Input → PublicGrid → Source → List ℕ}
    (hGrids : ComputableInPolyTime grids encIn (encList PublicGridEncoding))
    (hTerms : ComputableInPolyTime terms encIn (encList encSource))
    (hRecord : ComputableInPolyTime (fun p : (Input × PublicGrid) × Source => record p.1.1 p.1.2 p.2)
      (encProd (encProd encIn PublicGridEncoding) encSource) (encList encUnary)) :
    ComputableInPolyTime (fun p => rawTermRecords (grids p) (terms p) (record p))
      encIn (encList (encList encUnary)) :=
  ComputableInPolyTime.flatMapWithInput
    (f := fun p g => (terms p).map (record p g)) hGrids
    (ComputableInPolyTime.mapWithInput (f := fun p t => record p.1 p.2 t)
      (hTerms.comp (ComputableInPolyTime.fst _ _)) hRecord)

theorem describeGridCells_erase {B : ℕ} (C : Finset (GridCell B)) (c : GridCell B) :
    (describeGridCells C).filter (· != (c.1.val, c.2.val)) = describeGridCells (C.erase c) := by
  unfold describeGridCells
  rw [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro d _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Function.comp_apply, decide_eq_true_eq, bne_iff_ne, Finset.mem_erase]
  have hEq : (d.1.val, d.2.val) = (c.1.val, c.2.val) ↔ d = c := by
    constructor
    · intro h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · rintro rfl
      rfl
  simp only [Ne, hEq]

theorem rawMatchingData_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) :
    rawTermRecords (rawPublicGrids (rawGroupedHistories m B (publicHistories sh addr)))
      (rawMatchingTerms (partitionDescription P).2) (rawMatchingRecord B) =
        (gridOrder sh addr B).flatMap fun g => P.matchingOrder.zipIdx.flatMap fun (C, j) =>
          ((gridCellOrder B).filter fun c => decide (c ∈ C)).map fun c =>
            g.code ++ [j, c.1.val, c.2.val] := by
  rw [rawTermRecords, rawPublicGrids_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  unfold rawMatchingTerms
  rw [List.map_flatMap]
  change (((P.matchingOrder.map describeGridCells).zipIdx).flatMap _) = _
  rw [List.zipIdx_map, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨C, j⟩ _
  unfold describeGridCells
  simp only [Prod.map, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, rawMatchingRecord, boundedGridCell_eq, rawGridCode_eq, id_eq]

theorem rawWeightedData_eq {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B)
    (hdiv : B' ∣ B) :
    let children := rawReducedHistories B (rawWeightedBucketCounts B B') (publicHistories sh addr)
    rawTermRecords (rawPublicGrids (rawGroupedHistories m B (publicHistories sh addr)))
      (rawMatchingTerms (partitionDescription P).2) (rawWeightedRecord B B' children) =
        (gridOrder sh addr B).flatMap fun g => P.matchingOrder.zipIdx.flatMap fun (C, j) =>
          ((gridCellOrder B).filter fun c => decide (c ∈ C)).map fun c =>
            g.code ++ [j, c.1.val, c.2.val] ++
              (weightedCellUsing sh addr hdiv g c).elim [] Shape.Cell.code := by
  dsimp only
  rw [rawTermRecords, rawPublicGrids_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  unfold rawMatchingTerms
  rw [List.map_flatMap]
  change (((P.matchingOrder.map describeGridCells).zipIdx).flatMap _) = _
  rw [List.zipIdx_map, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨C, j⟩ _
  unfold describeGridCells
  simp only [Prod.map, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, rawWeightedRecord, rawMatchingRecord, boundedGridCell_eq,
    rawGridCode_eq, id_eq]
  rw [rawWeightedTarget_eq sh addr hdiv g c]

theorem rawCrossData_eq {M m B B' r : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (hB' : 0 < B') {s : ℕ} (hB : B = 2 ^ s) :
    let P := partition B r
    let parts := partitionDescription P
    let children := rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh addr)
    rawTermRecords (rawPublicGrids (rawGroupedHistories m B (publicHistories sh addr)))
      (rawCrossTerms parts.2) (rawCrossRecord B B' parts children) =
        (gridOrder sh addr B).flatMap fun g => P.matchingOrder.zipIdx.flatMap fun (C, j) =>
          ((gridCellOrder B).filter fun c => decide (c ∈ C)).flatMap fun c =>
            ((gridCellOrder B).filter fun c' => decide (c' ∈ C.erase c)).map fun c' =>
              g.code ++ [j, c.1.val, c.2.val, c'.1.val, c'.2.val] ++
                (crossCellUsing sh addr P B' g c c').elim [] Shape.Cell.code := by
  let P := partition B r
  dsimp only
  rw [rawTermRecords, rawPublicGrids_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  unfold rawCrossTerms
  rw [List.map_flatMap]
  change (((P.matchingOrder.map describeGridCells).zipIdx).flatMap _) = _
  rw [List.zipIdx_map, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨C, j⟩ hj
  have hC : C ∈ P.matchings := List.mem_toFinset.mpr (List.fst_mem_of_mem_zipIdx hj)
  simp only [Prod.map, List.map_flatMap]
  conv_lhs =>
    arg 2
    unfold describeGridCells
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro c hc
  rw [describeGridCells_erase]
  unfold describeGridCells
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro c' hc'
  have hMem := Finset.mem_erase.mp (of_decide_eq_true (List.mem_filter.mp hc').2)
  have hCross : (c, c') ∈ P.crossTerms := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hMem.1.symm, C, hC, of_decide_eq_true (List.mem_filter.mp hc).2, hMem.2⟩
  have hColumn := column_mem_crossList_of_crossTerm hB hCross
  simp only [Function.comp_apply, rawCrossRecord, boundedGridCell_eq, rawGridCode_eq, id_eq]
  rw [rawCrossTarget_eq sh addr hB' g c c' hColumn]

end Obfuscation.Bilinear

end
