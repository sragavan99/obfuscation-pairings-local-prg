module

public import Obfuscation.Lib.Bilinear.RoundPublicPositions
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's polynomial-time list and option composition (`flatMapWithInput`,
`mapWithInput`, `filterWithInput`, `optionElimWithInput`, `contains`, `cons'`), and Lean's
`List.attach_map_subtype_val`, `List.filter_map` and `List.flatMap_congr`.

Checks that the public machine enumerates exactly the direct addresses of lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev PublicCellDatum := (ℕ × ℕ) × List PublicRow × PublicRow × ℕ
abbrev PublicCellDatumEncoding :=
  encProd PublicRowEncoding (encProd (encList PublicRowEncoding) (encProd PublicRowEncoding encUnary))

def rawRoundCells (B : ℕ) (histories : List PublicHistory) : List PublicCellDatum :=
  histories.zipIdx.flatMap fun (hist, h) =>
    (List.range hist.1).flatMap fun b =>
      hist.2.flatMap fun row =>
        (List.range B).map fun y => ((h, b), hist.2, row, y)

def publicCellDatum {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (c : sh.Cell B) :
    PublicCellDatum :=
  ((c.bucket.1.val, c.bucket.2.val), (publicHistory sh addr c.bucket.1).2,
    (c.row.val.val, (addr c.row.val).val), c.column.val)

theorem rawRoundCells_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) :
    rawRoundCells B (publicHistories sh addr) = (sh.cells B).map (publicCellDatum sh addr) := by
  rw [rawRoundCells, publicHistories, zipIdx_map_finRange, List.flatMap_map, Shape.cells, List.map_flatMap]
  apply List.flatMap_congr
  intro h _
  change ((List.range (sh.buckets h)).flatMap fun b =>
    (publicHistory sh addr h).2.flatMap fun row =>
      (List.range B).map fun y => ((h.val, b), (publicHistory sh addr h).2, row, y)) = _
  rw [range_eq_finRange (sh.buckets h), List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  have hRows : (publicHistory sh addr h).2 =
      ((sh.rows h).sort.attach).map fun i => (i.val.val, (addr i.val).val) := by
    exact List.attach_map_val.symm
  rw [hRows, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [range_eq_finRange B, List.map_map, List.map_map]
  rw [← hRows]
  rfl

private abbrev CellOuterEncoding := encProd encUnary (encList PublicHistoryEncoding)
private abbrev CellHistoryEncoding := encProd CellOuterEncoding (encProd PublicHistoryEncoding encUnary)

theorem rawRoundCells_polyTime :
    ComputableInPolyTime (fun p : ℕ × List PublicHistory => rawRoundCells p.1 p.2)
      (encProd encUnary (encList PublicHistoryEncoding)) (encList PublicCellDatumEncoding) := by
  let hB := ComputableInPolyTime.fst encUnary (encList PublicHistoryEncoding)
  let hHistories := ComputableInPolyTime.snd encUnary (encList PublicHistoryEncoding)
  let hMeta := ComputableInPolyTime.fst CellOuterEncoding (encProd PublicHistoryEncoding encUnary)
  let hHist := ComputableInPolyTime.snd CellOuterEncoding (encProd PublicHistoryEncoding encUnary)
  let hHR := ComputableInPolyTime.fst CellHistoryEncoding encUnary
  let hBucket := ComputableInPolyTime.snd CellHistoryEncoding encUnary
  let hBR := ComputableInPolyTime.fst (encProd CellHistoryEncoding encUnary) PublicRowEncoding
  let hRow := ComputableInPolyTime.snd (encProd CellHistoryEncoding encUnary) PublicRowEncoding
  let hCR := ComputableInPolyTime.fst (encProd (encProd CellHistoryEncoding encUnary) PublicRowEncoding)
    encUnary
  let hCol := ComputableInPolyTime.snd (encProd (encProd CellHistoryEncoding encUnary) PublicRowEncoding)
    encUnary
  have hRecord := (hCR.fst'.fst'.snd'.snd'.prod hCR.fst'.snd').prod
    (hCR.fst'.fst'.snd'.fst'.snd'.prod (hCR.snd'.prod hCol))
  have hRowCells := ComputableInPolyTime.mapWithInput
    (f := fun (p : (((ℕ × List PublicHistory) × (PublicHistory × ℕ)) × ℕ) × PublicRow) y =>
      ((p.1.1.2.2, p.1.2), p.1.1.2.1.2, p.2, y))
    (list := fun p => List.range p.1.1.1.1)
    (ComputableInPolyTime.range.comp hBR.fst'.fst'.fst') hRecord
  have hBucketCells := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ((ℕ × List PublicHistory) × (PublicHistory × ℕ)) × ℕ) row =>
      (List.range p.1.1.1).map fun y => ((p.1.2.2, p.2), p.1.2.1.2, row, y))
    hHR.snd'.fst'.snd' hRowCells
  have hHistoryCells := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (ℕ × List PublicHistory) × (PublicHistory × ℕ)) b =>
      p.2.1.2.flatMap fun row =>
        (List.range p.1.1).map fun y => ((p.2.2, b), p.2.1.2, row, y))
    (ComputableInPolyTime.range.comp hHist.fst'.fst') hBucketCells
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ℕ × List PublicHistory) hist =>
      (List.range hist.1.1).flatMap fun b => hist.1.2.flatMap fun row =>
        (List.range p.1).map fun y => ((hist.2, b), hist.1.2, row, y))
    ((ComputableInPolyTime.zipIdx PublicHistoryEncoding).comp hHistories) hHistoryCells

def rawIsDirect (B : ℕ) (exceptional : List PartitionCell) (p : PublicCellDatum) : Bool :=
  (rawRowGroupAt B p.2.1 p.2.2.1).elim true fun g => exceptional.contains (g.2, p.2.2.2)

abbrev IsDirectInputEncoding :=
  encProd (encProd encUnary (encList PartitionCellEncoding)) PublicCellDatumEncoding

theorem rawIsDirect_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List PartitionCell) × PublicCellDatum =>
      rawIsDirect p.1.1 p.1.2 p.2) IsDirectInputEncoding encBool := by
  let hInput := ComputableInPolyTime.fst (encProd encUnary (encList PartitionCellEncoding)) PublicCellDatumEncoding
  let hCell := ComputableInPolyTime.snd (encProd encUnary (encList PartitionCellEncoding)) PublicCellDatumEncoding
  have hG := rawRowGroupAt_polyTime.comp (hInput.fst'.prod (hCell.snd'.fst'.prod hCell.snd'.snd'.fst'))
  let hCase := ComputableInPolyTime.fst IsDirectInputEncoding PublicRowEncoding
  let hGroup := ComputableInPolyTime.snd IsDirectInputEncoding PublicRowEncoding
  have hCoord := (ComputableInPolyTime.unary_to_binary.comp hGroup.snd').prod
    (ComputableInPolyTime.unary_to_binary.comp hCase.snd'.snd'.snd'.snd')
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (ℕ × List PartitionCell) × PublicCellDatum) g => p.1.2.contains (g.2, p.2.2.2.2))
    hG (ComputableInPolyTime.const true) (ComputableInPolyTime.contains hCase.fst'.snd' hCoord)

theorem mem_partitionDescription_exceptional {B : ℕ} (P : Partition B) (c : GridCell B) :
    (c.1.val, c.2.val) ∈ (partitionDescription P).1 ↔ c ∈ P.exceptional := by
  unfold partitionDescription
  dsimp only
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    have hdc : d = c :=
      Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
    exact hdc ▸ of_decide_eq_true (List.mem_filter.mp hd).2
  · intro h
    apply List.mem_map_of_mem
    apply List.mem_filter.mpr
    refine ⟨?_, by simpa⟩
    exact List.mem_flatMap.mpr ⟨c.1, List.mem_finRange c.1,
      List.mem_map.mpr ⟨c.2, List.mem_finRange c.2, rfl⟩⟩

theorem rawIsDirect_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (c : sh.Cell B) :
    rawIsDirect B (partitionDescription P).1 (publicCellDatum sh addr c) = isDirectCell sh addr P c := by
  unfold rawIsDirect publicCellDatum isDirectCell gridAt
  dsimp only
  rw [rawRowGroupAt_eq]
  cases h : rowGroupAt sh addr B c.bucket.1 c.row with
  | none => rfl
  | some gp =>
    obtain ⟨g, x⟩ := gp
    simp only [Option.map_some, Option.elim_some, List.contains_eq_mem]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact mem_partitionDescription_exceptional P (x, c.column))

def rawCellCode (c : PublicCellDatum) : List ℕ := [c.1.1, c.1.2, c.2.2.1.1, c.2.2.2]

def rawDirectData (B : ℕ) (exceptional : List PartitionCell) (histories : List PublicHistory) :
    List (List ℕ) :=
  ((rawRoundCells B histories).filter (rawIsDirect B exceptional)).map rawCellCode

theorem rawDirectData_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) :
    rawDirectData B (partitionDescription P).1 (publicHistories sh addr) =
      (directCells sh addr P).map Shape.Cell.code := by
  rw [rawDirectData, rawRoundCells_eq, List.filter_map, List.map_map, directCells]
  have hPred : rawIsDirect B (partitionDescription P).1 ∘ publicCellDatum sh addr = isDirectCell sh addr P :=
    funext (rawIsDirect_eq sh addr P)
  rw [hPred]
  rfl

theorem rawDirectData_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List PartitionCell) × List PublicHistory =>
      rawDirectData p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList PartitionCellEncoding)) (encList PublicHistoryEncoding))
      (encList (encList encUnary)) := by
  let input := encProd (encProd encUnary (encList PartitionCellEncoding)) (encList PublicHistoryEncoding)
  let hPar := ComputableInPolyTime.fst (encProd encUnary (encList PartitionCellEncoding))
    (encList PublicHistoryEncoding)
  let hHist := ComputableInPolyTime.snd (encProd encUnary (encList PartitionCellEncoding))
    (encList PublicHistoryEncoding)
  have hCells := rawRoundCells_polyTime.comp (hPar.fst'.prod hHist)
  have hKeep := rawIsDirect_polyTime.comp ((ComputableInPolyTime.fst input PublicCellDatumEncoding).fst'.prod
    (ComputableInPolyTime.snd input PublicCellDatumEncoding))
  have hDirect := ComputableInPolyTime.filterWithInput
    (test := fun (p : (ℕ × List PartitionCell) × List PublicHistory) c => rawIsDirect p.1.1 p.1.2 c)
    hCells hKeep
  let hCode := ComputableInPolyTime.id' (encIn := PublicCellDatumEncoding)
  have hRecord : ComputableInPolyTime rawCellCode PublicCellDatumEncoding (encList encUnary) :=
    ComputableInPolyTime.cons' hCode.fst'.fst' (ComputableInPolyTime.cons' hCode.fst'.snd'
      (ComputableInPolyTime.cons' hCode.snd'.snd'.fst'.fst'
        (ComputableInPolyTime.cons' hCode.snd'.snd'.snd' (ComputableInPolyTime.const []))))
  exact (ComputableInPolyTime.map hRecord).comp hDirect

end Obfuscation.Bilinear

end
