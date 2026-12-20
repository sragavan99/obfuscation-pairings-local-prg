module

public import Obfuscation.Lib.Bilinear.TileProgramState
public import Obfuscation.Lib.Bilinear.TileProgramSegments
public import Obfuscation.Lib.FE1.TerminalRawHistories
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's polynomial-time `listGetDWithInput`,
`ite'`, `unary_div'`, `unary_mod'`, `unary_mul'`, and `unary_add'`.
Checks that live cross and weighted cells recover the exact parent history,
bucket, column, and recorded grid coordinates.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalSourceInput :=
  (Bool × ℕ × ℕ × PartitionDescription) × List PublicHistory × ℕ × ℕ × ℕ
abbrev TerminalSourceInputEncoding := encProd
  (encProd encBool (encProd encUnary (encProd encUnary partitionOutputEncoding)))
  (encProd (encList PublicHistoryEncoding) (encProd encUnary (encProd encUnary encUnary)))
abbrev TerminalSourceCell := (ℕ × ℕ) × ℕ × ℕ × ℕ
abbrev TerminalSourceCellEncoding := encProd (encProd encUnary encUnary)
  (encProd encUnary (encProd encUnary encUnary))

def terminalParentCell (p : TerminalSourceInput) : TerminalSourceCell :=
  let (weighted, B, B', parts) := p.1
  let (histories, h, b, y) := p.2
  let counts := if weighted then rawWeightedBucketCounts B B' else rawCrossBucketCounts B B' parts
  let src := ((rawReducedHistories B counts histories).getD h ((0, 0), 0, [])).1
  if weighted then
    let width := B / B'
    (src, b / width, (b % width) * B' + y, 0)
  else
    let (bucket, col, segment) := tileCrossColumns B B' parts src.2 b
    (src, bucket, tileSegmentColumn B B' parts src.2 col segment y, col)

theorem terminalParentCell_polyTime :
    ComputableInPolyTime terminalParentCell TerminalSourceInputEncoding TerminalSourceCellEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalSourceInputEncoding)
  let hW := h.fst'.fst'
  let hB := h.fst'.snd'.fst'
  let hB' := h.fst'.snd'.snd'.fst'
  let hParts := h.fst'.snd'.snd'.snd'
  let hRound := hB.prod (hB'.prod hParts)
  let hHist := h.snd'.fst'
  let hIndex := h.snd'.snd'.fst'
  let hBucket := h.snd'.snd'.snd'.fst'
  let hCol := h.snd'.snd'.snd'.snd'
  have hCounts := hW.ite' (rawWeightedBucketCounts_polyTime.comp (hB.prod hB'))
    (rawCrossBucketCounts_polyTime.comp hRound)
  have hChildren := rawReducedHistories_polyTime.comp (hB.prod (hCounts.prod hHist))
  have hSrc := (ComputableInPolyTime.listGetDWithInput hChildren hIndex ((0, 0), 0, [])).fst'
  have hWidth := ComputableInPolyTime.unary_div' hB hB'
  have hWBucket := ComputableInPolyTime.unary_div' hBucket hWidth
  have hWCol := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mod' hBucket hWidth) hB') hCol
  have hWeighted := hSrc.prod (hWBucket.prod (hWCol.prod (ComputableInPolyTime.const (encOut := encUnary) 0)))
  have hCross := tileCrossColumns_polyTime.comp (hRound.prod (hSrc.snd'.prod hBucket))
  have hCCol := tileSegmentColumn_polyTime.comp (hRound.prod
    (hSrc.snd'.prod (hCross.snd'.fst'.prod (hCross.snd'.snd'.prod hCol))))
  exact hW.ite' hWeighted (hSrc.prod (hCross.fst'.prod (hCCol.prod hCross.snd'.fst')))

theorem terminalParentCell_cross {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B)
    (b : (crossRawShape sh addr P B').reduce.Bucket) (y : Fin B') :
    let raw := crossRawShape sh addr P B'
    let d := crossRawBucket (raw.liftBucket b)
    let src := crossTableRecipe sh addr P B' (raw.liftBucket b) y
    terminalParentCell ((false, B, B', partitionDescription P), publicHistories sh addr, b.1.val, b.2.val, y.val) =
      ((d.1.1.val, d.1.2.val), d.2.1.val, src.2.val, d.2.2.1.val) := by
  let raw := crossRawShape sh addr P B'
  let d := crossRawBucket (raw.liftBucket b)
  have hHist := rawReducedHistories_eq sh addr (rawCrossBucketCounts B B' (partitionDescription P))
    (crossBucketsPerOriginal P B') (rawCrossBucketCounts_eq B' P)
  have hSource := tileCrossColumns_eq sh addr P (raw.liftBucket b)
  unfold terminalParentCell
  simp only [Bool.false_eq_true, ite_false]
  rw [hHist]
  dsimp only
  rw [getD_map_finRange (publicSplitHistory sh addr (fun p => sh.buckets p.1 * crossBucketsPerOriginal P B' p.2))
    b.1 ((0, 0), 0, [])]
  change ((d.1.1.val, d.1.2.val), _) = _
  have hCross : tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val =
      (d.2.1.val, d.2.2.1.val, d.2.2.2.val) := hSource
  change ((d.1.1.val, d.1.2.val), (tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val).1,
    tileSegmentColumn B B' (partitionDescription P) d.1.2.val
      (tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val).2.1
      (tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val).2.2 y.val,
    (tileCrossColumns B B' (partitionDescription P) d.1.2.val b.2.val).2.1) = _
  rw [hCross, tileSegmentColumn_eq]
  rfl

theorem terminalParentCell_weighted {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (divides : B' ∣ B) (b : (weightedRawShape sh addr B B').reduce.Bucket) (y : Fin B') :
    let raw := weightedRawShape sh addr B B'
    let d := weightedRawBucket (raw.liftBucket b)
    let src := weightedTableRecipe sh addr B B' divides (raw.liftBucket b) y
    terminalParentCell ((true, B, B', partitionDescription P), publicHistories sh addr, b.1.val, b.2.val, y.val) =
      ((d.1.1.val, d.1.2.val), d.2.1.val, src.2.2.val, 0) := by
  let raw := weightedRawShape sh addr B B'
  let d := weightedRawBucket (raw.liftBucket b)
  have hHist := rawReducedHistories_eq sh addr (rawWeightedBucketCounts B B') (fun _ => B / B')
    (rawWeightedBucketCounts_eq B')
  unfold terminalParentCell
  simp only [ite_true]
  rw [hHist]
  dsimp only
  rw [getD_map_finRange (publicSplitHistory sh addr (fun p => sh.buckets p.1 * (B / B')))
    b.1 ((0, 0), 0, [])]
  change ((d.1.1.val, d.1.2.val), d.2.1.val, d.2.2.val * B' + y.val, 0) =
    ((d.1.1.val, d.1.2.val), d.2.1.val, (weightedColumn B B' divides (d.2.2, y)).val, 0)
  simp only [weightedColumn, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  rw [Nat.add_comm, Nat.mul_comm]

end Obfuscation.FE1

end
