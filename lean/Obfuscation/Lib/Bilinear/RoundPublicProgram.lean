module

public import Obfuscation.Lib.Bilinear.RoundPublicTerms
public import Obfuscation.Lib.Bilinear.LayerPublicBounds
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier polynomial-time composition rules (`fst'`, `snd'`, `prod`,
`comp`, `cons'`).

Checks the single polynomial-time round machine in lem:layer (vi) and its exact agreement
with the public data of every admissible round.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

def roundPublicProgram (p : RoundPublicInput) : RoundPublicOutput :=
  let m := p.2.1
  let B := p.2.2.1
  let B' := p.2.2.2.1
  let r := p.2.2.2.2.1
  let histories := p.2.2.2.2.2
  let parts := partitionProgram (B, r)
  let grouped := rawGroupedHistories m B histories
  let grids := rawPublicGrids grouped
  let crossChildren := rawReducedHistories B (rawCrossBucketCounts B B' parts) histories
  let weightedChildren := rawReducedHistories B (rawWeightedBucketCounts B B') histories
  let matchingTerms := rawMatchingTerms parts.2
  let crossTerms := rawCrossTerms parts.2
  [rawGroupData grouped,
    rawDirectData B parts.1 histories,
    rawTermRecords grids matchingTerms (rawMatchingRecord B),
    rawShapeCode crossChildren,
    rawShapeCode weightedChildren,
    rawTermRecords grids crossTerms (rawCrossRecord B B' parts crossChildren),
    rawTermRecords grids matchingTerms (rawWeightedRecord B B' weightedChildren)]

theorem roundPublicProgram_polyTime :
    ComputableInPolyTime roundPublicProgram roundPublicInputEncoding roundPublicOutputEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := roundPublicInputEncoding)
  let hM := hP.snd'.fst'
  let hB := hP.snd'.snd'.fst'
  let hB' := hP.snd'.snd'.snd'.fst'
  let hR := hP.snd'.snd'.snd'.snd'.fst'
  let hHist := hP.snd'.snd'.snd'.snd'.snd'
  have hParts := partitionProgram_polyTime.comp (hB.prod hR)
  have hGrouped := rawGroupedHistories_polyTime.comp (hM.prod (hB.prod hHist))
  have hGrids := rawPublicGrids_polyTime.comp hGrouped
  have hCrossCounts := rawCrossBucketCounts_polyTime.comp (hB.prod (hB'.prod hParts))
  have hWeightedCounts := rawWeightedBucketCounts_polyTime.comp (hB.prod hB')
  have hCrossChildren := rawReducedHistories_polyTime.comp (hB.prod (hCrossCounts.prod hHist))
  have hWeightedChildren := rawReducedHistories_polyTime.comp (hB.prod (hWeightedCounts.prod hHist))
  have hMatchingTerms := rawMatchingTerms_polyTime.comp hParts.snd'
  have hCrossTerms := rawCrossTerms_polyTime.comp hParts.snd'
  have hGroups := rawGroupData_polyTime.comp hGrouped
  have hDirect := rawDirectData_polyTime.comp ((hB.prod hParts.fst').prod hHist)
  let hMatchPar := ComputableInPolyTime.fst (encProd roundPublicInputEncoding PublicGridEncoding)
    PublicMatchingTermEncoding
  let hMatchTerm := ComputableInPolyTime.snd (encProd roundPublicInputEncoding PublicGridEncoding)
    PublicMatchingTermEncoding
  let hCrossPar := ComputableInPolyTime.fst (encProd roundPublicInputEncoding PublicGridEncoding)
    PublicCrossTermEncoding
  let hCrossTerm := ComputableInPolyTime.snd (encProd roundPublicInputEncoding PublicGridEncoding)
    PublicCrossTermEncoding
  have hMatchRecord := rawMatchingRecord_polyTime.comp
    ((hB.comp hMatchPar.fst').prod (hMatchPar.snd'.prod hMatchTerm))
  have hWeightedRecord := rawWeightedRecord_polyTime.comp
    ((hB.comp hMatchPar.fst').prod ((hB'.comp hMatchPar.fst').prod
      ((hWeightedChildren.comp hMatchPar.fst').prod (hMatchPar.snd'.prod hMatchTerm))))
  have hCrossRecord := rawCrossRecord_polyTime.comp
    (((hB.prod (hB'.prod hParts)).comp hCrossPar.fst').prod
      ((hCrossChildren.comp hCrossPar.fst').prod (hCrossPar.snd'.prod hCrossTerm)))
  have hMatching := rawTermRecords_polyTime
    (record := fun (p : RoundPublicInput) g t => rawMatchingRecord p.2.2.1 g t) hGrids hMatchingTerms hMatchRecord
  have hWeighted := rawTermRecords_polyTime
    (record := fun (p : RoundPublicInput) g t => rawWeightedRecord p.2.2.1 p.2.2.2.1
      (rawReducedHistories p.2.2.1 (rawWeightedBucketCounts p.2.2.1 p.2.2.2.1)
        p.2.2.2.2.2) g t) hGrids hMatchingTerms hWeightedRecord
  have hCross := rawTermRecords_polyTime
    (record := fun (p : RoundPublicInput) g t =>
      let parts := partitionProgram (p.2.2.1, p.2.2.2.2.1)
      let children := rawReducedHistories p.2.2.1 (rawCrossBucketCounts p.2.2.1 p.2.2.2.1 parts)
        p.2.2.2.2.2
      rawCrossRecord p.2.2.1 p.2.2.2.1 parts children g t) hGrids hCrossTerms hCrossRecord
  have hCrossShape := rawShapeCode_polyTime.comp hCrossChildren
  have hWeightedShape := rawShapeCode_polyTime.comp hWeightedChildren
  exact ComputableInPolyTime.cons' hGroups (ComputableInPolyTime.cons' hDirect
    (ComputableInPolyTime.cons' hMatching (ComputableInPolyTime.cons' hCrossShape
      (ComputableInPolyTime.cons' hWeightedShape (ComputableInPolyTime.cons' hCross
        (ComputableInPolyTime.cons' hWeighted (ComputableInPolyTime.const [])))))))

theorem roundPublicProgram_eq {M m B B' r : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (hB : ∃ s, B = 2 ^ s) (hB' : 0 < B') (hdiv : B' ∣ B) :
    roundPublicProgram (roundPublicInput sh addr B B' r) = roundPublicData sh addr B B' r hdiv := by
  let P := partition B r
  let parts := partitionDescription P
  let histories := publicHistories sh addr
  let grouped := rawGroupedHistories m B histories
  let grids := rawPublicGrids grouped
  have hParts : partitionProgram (B, r) = parts := partitionProgram_eq B r
  let crossChildren := rawReducedHistories B (rawCrossBucketCounts B B' parts) histories
  let weightedChildren := rawReducedHistories B (rawWeightedBucketCounts B B') histories
  have hShapeCross : rawShapeCode crossChildren = (crossRawShape sh addr P B').reduce.code :=
    rawShapeCode_eq sh addr (rawCrossBucketCounts B B' parts) (crossBucketsPerOriginal P B')
      (rawCrossBucketCounts_eq B' P)
  have hShapeWeighted : rawShapeCode weightedChildren = (weightedRawShape sh addr B B').reduce.code :=
    rawShapeCode_eq sh addr (rawWeightedBucketCounts B B') (fun _ => B / B') (rawWeightedBucketCounts_eq B')
  obtain ⟨s, hB⟩ := hB
  have hCross := rawCrossData_eq (r := r) sh addr hB' hB
  dsimp only at hCross
  rw [show partition B r = P from rfl] at hCross
  have hWeighted := rawWeightedData_eq sh addr P hdiv
  have hMatch := rawMatchingData_eq sh addr P
  have hGroup := rawGroupData_eq (B := B) sh addr
  have hDirect := rawDirectData_eq sh addr P
  unfold roundPublicProgram
  dsimp only
  change [rawGroupData grouped, rawDirectData B (partitionProgram (B, r)).1 histories,
    rawTermRecords grids (rawMatchingTerms (partitionProgram (B, r)).2) (rawMatchingRecord B),
    rawShapeCode (rawReducedHistories B (rawCrossBucketCounts B B' (partitionProgram (B, r))) histories),
    rawShapeCode weightedChildren,
    rawTermRecords grids (rawCrossTerms (partitionProgram (B, r)).2)
      (rawCrossRecord B B' (partitionProgram (B, r))
        (rawReducedHistories B (rawCrossBucketCounts B B' (partitionProgram (B, r))) histories)),
    rawTermRecords grids (rawMatchingTerms (partitionProgram (B, r)).2) (rawWeightedRecord B B' weightedChildren)] = _
  rw [hParts]
  change [rawGroupData grouped, rawDirectData B parts.1 histories,
    rawTermRecords grids (rawMatchingTerms parts.2) (rawMatchingRecord B), rawShapeCode crossChildren,
    rawShapeCode weightedChildren, rawTermRecords grids (rawCrossTerms parts.2)
      (rawCrossRecord B B' parts crossChildren),
    rawTermRecords grids (rawMatchingTerms parts.2) (rawWeightedRecord B B' weightedChildren)] = _
  rw [hShapeCross, hShapeWeighted]
  simp only [grids, grouped, histories, parts, crossChildren, weightedChildren, hGroup, hDirect, hMatch, hCross, hWeighted]
  rfl

theorem layerPublicUniform : LayerPublicUniform := by
  refine ⟨roundPublicProgram, roundPublicProgram_polyTime, 20, 2, ?_⟩
  intro k M m α H s ν addr sh hA hReduced
  let hd := s.B_dvd_of_admissible M H.rows_pos hA ν
  exact ⟨roundPublicInput_len H s ν addr sh hA hReduced,
    hd, roundPublicProgram_eq sh addr ⟨_, rfl⟩ (s.B_pos M ν.next) hd⟩

end Obfuscation.Bilinear

end
