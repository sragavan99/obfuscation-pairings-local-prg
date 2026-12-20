module

public import Obfuscation.Lib.Bilinear.RoundPublicTargets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier polynomial-time composition (`map`, `idxOfWithInput`,
`listGetDWithInput`, `listTakeWithInput`, `unary_sum`, `unary_mul'`, `unary_add'`,
`unary_div'`, `unary_mod'`, `cons'`, `binary_min_unary'`).

Checks polynomial-time computation of the reduced history lookup and the weighted and
cross target addresses in lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev ReducedHistoryIndexEncoding :=
  encProd (encList PublicSplitHistoryEncoding) PublicRowEncoding

theorem rawReducedHistoryIndex_polyTime :
    ComputableInPolyTime (fun p : List PublicSplitHistory × (ℕ × ℕ) =>
      rawReducedHistoryIndex p.1 p.2.1 p.2.2) ReducedHistoryIndexEncoding encUnary := by
  have hKeys := (ComputableInPolyTime.map (ComputableInPolyTime.fst PublicRowEncoding
    (encProd encUnary (encList encUnary)))).comp
    (ComputableInPolyTime.fst (encList PublicSplitHistoryEncoding) PublicRowEncoding)
  exact ComputableInPolyTime.idxOfWithInput hKeys (ComputableInPolyTime.snd _ _)

abbrev WeightedTargetEncoding := encProd encUnary (encProd encUnary (encProd
  (encList PublicSplitHistoryEncoding) (encProd PublicGridEncoding PublicRowEncoding)))

theorem rawWeightedTarget_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List PublicSplitHistory × PublicGrid × PartitionCell =>
      rawWeightedTarget p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) WeightedTargetEncoding (encList encUnary) := by
  let hArg := ComputableInPolyTime.id' (encIn := WeightedTargetEncoding)
  let hB := hArg.fst'
  let hNext := hArg.snd'.fst'
  let hHistories := hArg.snd'.snd'.fst'
  let hGrid := hArg.snd'.snd'.snd'.fst'
  let hCell := hArg.snd'.snd'.snd'.snd'
  have hHistory := rawReducedHistoryIndex_polyTime.comp
    (hHistories.prod (hGrid.fst'.fst'.prod hCell.fst'))
  have hBucket := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hGrid.fst'.snd' (ComputableInPolyTime.unary_div' hB hNext))
    (ComputableInPolyTime.unary_div' hCell.snd' hNext)
  have hRow := ComputableInPolyTime.listGetDWithInput hGrid.snd'.snd'.snd' hCell.fst' 0
  have hColumn := ComputableInPolyTime.unary_mod' hCell.snd' hNext
  exact ComputableInPolyTime.cons' hHistory (ComputableInPolyTime.cons' hBucket
    (ComputableInPolyTime.cons' hRow (ComputableInPolyTime.cons' hColumn (ComputableInPolyTime.const []))))

abbrev CrossTargetEncoding :=
  encProd (encProd encUnary (encProd encUnary partitionOutputEncoding))
    (encProd (encList PublicSplitHistoryEncoding) (encProd PublicGridEncoding
      (encProd PublicRowEncoding PublicRowEncoding)))

theorem rawCrossTarget_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × PartitionDescription) ×
        List PublicSplitHistory × PublicGrid × PartitionCell × PartitionCell =>
      rawCrossTarget p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      CrossTargetEncoding (encList encUnary) := by
  let hArg := ComputableInPolyTime.id' (encIn := CrossTargetEncoding)
  let hB := hArg.fst'.fst'
  let hNext := hArg.fst'.snd'.fst'
  let hParts := hArg.fst'.snd'.snd'
  let hHistories := hArg.snd'.fst'
  let hGrid := hArg.snd'.snd'.fst'
  let hCell := hArg.snd'.snd'.snd'.fst'
  let hCell' := hArg.snd'.snd'.snd'.snd'
  have hHistory := rawReducedHistoryIndex_polyTime.comp
    (hHistories.prod (hGrid.fst'.fst'.prod hCell'.fst'))
  have hCrossList := rawCrossList_polyTime.comp (hB.prod (hParts.prod
    ((ComputableInPolyTime.unary_to_binary.comp hCell'.fst').prod
      (ComputableInPolyTime.unary_to_binary.comp hCell.snd'))))
  have hPos := ComputableInPolyTime.idxOfWithInput hCrossList hCell'.snd'
  have hSegments := rawSegmentRow_polyTime.comp
    (hB.prod (hNext.prod (hParts.prod hCell'.fst')))
  have hSum := ComputableInPolyTime.unary_sum.comp hSegments
  have hPrefix := ComputableInPolyTime.unary_sum.comp
    (ComputableInPolyTime.listTakeWithInput hSegments hCell.snd')
  have hBucket := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hGrid.fst'.snd' hSum)
    (ComputableInPolyTime.unary_add' hPrefix (ComputableInPolyTime.unary_div' hPos hNext))
  have hRow := ComputableInPolyTime.listGetDWithInput hGrid.snd'.snd'.snd' hCell'.fst' 0
  have hColumn := ComputableInPolyTime.unary_mod' hPos hNext
  exact ComputableInPolyTime.cons' hHistory (ComputableInPolyTime.cons' hBucket
    (ComputableInPolyTime.cons' hRow (ComputableInPolyTime.cons' hColumn (ComputableInPolyTime.const []))))

/-- Change the numeric representation of coordinates while bounding the unary output by the grid. -/
def boundedGridCell (B : ℕ) (c : PartitionCell) : PartitionCell :=
  (min B c.1, min B c.2)

theorem boundedGridCell_polyTime :
    ComputableInPolyTime (fun p : ℕ × PartitionCell => boundedGridCell p.1 p.2)
      PartitionWordEncoding PublicRowEncoding :=
  (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _).fst').prod
    (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _).snd')

theorem boundedGridCell_eq {B : ℕ} (c : GridCell B) :
    boundedGridCell B (c.1.val, c.2.val) = (c.1.val, c.2.val) := by
  simp only [boundedGridCell, Nat.min_eq_right c.1.isLt.le, Nat.min_eq_right c.2.isLt.le]

end Obfuscation.Bilinear

end
