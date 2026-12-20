module

public import Obfuscation.Lib.Bilinear.TileProgramCross
public import Obfuscation.Lib.Bilinear.RoundPublicPositions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's polynomial-time product and list composition
(`flatMapWithInput`, `mapWithInput`, `zipIdx`, `cons'`, `flatten`),
and unary arithmetic (`unary_mul'`, `unary_add'`).

Checks the recursive tile printer's left recipe keys and the original array
ordinals of their values, in layout order.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileRawFirstEntry := List ℕ × ℕ
abbrev TileRawFirstEntryEncoding := encProd (encList encUnary) encUnary

def tileRawFirstColumn (p : TileInput) (q h b y col : ℕ) : List TileRawFirstEntry :=
  (List.range p.2.1).map fun addr =>
    ([q, 1, h, b, y, addr], 1 + (q * p.2.1 + addr) * p.1 + col)

abbrev TileFirstColumnEncoding := encProd TileNaturalInputEncoding
  (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))

theorem tileRawFirstColumn_polyTime :
    ComputableInPolyTime
      (fun p : TileInput × ℕ × ℕ × ℕ × ℕ × ℕ =>
        tileRawFirstColumn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      TileFirstColumnEncoding (encList TileRawFirstEntryEncoding) := by
  let hMain := ComputableInPolyTime.id' (encIn := TileFirstColumnEncoding)
  let hP := ComputableInPolyTime.fst TileFirstColumnEncoding encUnary
  let hA := ComputableInPolyTime.snd TileFirstColumnEncoding encUnary
  let hM := hP.fst'.fst'
  let hAddrCount := hP.fst'.snd'.fst'
  let hQ := hP.snd'.fst'
  let hH := hP.snd'.snd'.fst'
  let hB := hP.snd'.snd'.snd'.fst'
  let hY := hP.snd'.snd'.snd'.snd'.fst'
  let hCol := hP.snd'.snd'.snd'.snd'.snd'
  have hKey := ComputableInPolyTime.cons' hQ
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.cons' hH (ComputableInPolyTime.cons' hB
        (ComputableInPolyTime.cons' hY (ComputableInPolyTime.cons' hA (ComputableInPolyTime.const []))))))
  have hBlock := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hQ hAddrCount) hA
  have hOrdinal := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' hBlock hM)) hCol
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : TileInput × ℕ × ℕ × ℕ × ℕ × ℕ) addr =>
      ([p.2.1, 1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, addr],
        1 + (p.2.1 * p.1.2.1 + addr) * p.1.1 + p.2.2.2.2.2))
    (ComputableInPolyTime.range.comp hMain.fst'.snd'.fst') (hKey.prod hOrdinal)

def tileRawFirstRound (p : TileInput) (q : ℕ) (S : TileRawState) : List TileRawFirstEntry :=
  ([q, 0], 0) :: S.zipIdx.flatMap fun (history, h) =>
    history.2.zipIdx.flatMap fun (bucket, b) =>
      bucket.1.zipIdx.flatMap fun (col, y) => tileRawFirstColumn p q h b y col

abbrev TileFirstRoundEncoding := encProd TileNaturalInputEncoding (encProd encUnary TileRawStateEncoding)

theorem tileRawFirstRound_polyTime :
    ComputableInPolyTime (fun p : TileInput × ℕ × TileRawState => tileRawFirstRound p.1 p.2.1 p.2.2)
      TileFirstRoundEncoding (encList TileRawFirstEntryEncoding) := by
  let hP := ComputableInPolyTime.id' (encIn := TileFirstRoundEncoding)
  let inputHist := encProd TileFirstRoundEncoding (encProd TileRawHistoryEncoding encUnary)
  let inputBucket := encProd inputHist (encProd TileRawBucketEncoding encUnary)
  let hHist := ComputableInPolyTime.snd TileFirstRoundEncoding (encProd TileRawHistoryEncoding encUnary)
  let hWithHist := ComputableInPolyTime.fst inputHist (encProd TileRawBucketEncoding encUnary)
  let hBucket := ComputableInPolyTime.snd inputHist (encProd TileRawBucketEncoding encUnary)
  let hWithBucket := ComputableInPolyTime.fst inputBucket PublicRowEncoding
  let hColumn := ComputableInPolyTime.snd inputBucket PublicRowEncoding
  have hAddrs := tileRawFirstColumn_polyTime.comp
    (hWithBucket.fst'.fst'.fst'.prod (hWithBucket.fst'.fst'.snd'.fst'.prod
      (hWithBucket.fst'.snd'.snd'.prod (hWithBucket.snd'.snd'.prod (hColumn.snd'.prod hColumn.fst')))))
  have hColumns := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ((TileInput × ℕ × TileRawState) × (TileRawHistory × ℕ)) × (TileRawBucket × ℕ))
      (c : ℕ × ℕ) => tileRawFirstColumn p.1.1.1 p.1.1.2.1 p.1.2.2 p.2.2 c.2 c.1)
    ((ComputableInPolyTime.zipIdx encUnary).comp hBucket.fst'.fst') hAddrs
  have hBuckets := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (TileInput × ℕ × TileRawState) × (TileRawHistory × ℕ)) (b : TileRawBucket × ℕ) =>
      b.1.1.zipIdx.flatMap fun c => tileRawFirstColumn p.1.1 p.1.2.1 p.2.2 b.2 c.2 c.1)
    ((ComputableInPolyTime.zipIdx TileRawBucketEncoding).comp hHist.fst'.snd') hColumns
  have hHistories := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TileInput × ℕ × TileRawState) (hist : TileRawHistory × ℕ) =>
      hist.1.2.zipIdx.flatMap fun b =>
        b.1.1.zipIdx.flatMap fun c => tileRawFirstColumn p.1 p.2.1 hist.2 b.2 c.2 c.1)
    ((ComputableInPolyTime.zipIdx TileRawHistoryEncoding).comp hP.snd'.snd') hBuckets
  have hConst := (ComputableInPolyTime.cons' hP.snd'.fst' (ComputableInPolyTime.const [0])).prod
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  exact ComputableInPolyTime.cons' hConst hHistories

def tileFirstRoundCode {k M m B : ℕ} {q : Fin k} (T : TileSymbolicState M m q B) : List TileRawFirstEntry :=
  ([q.val, 0], 0) :: (List.finRange T.shape.historyCount).flatMap fun h =>
    (List.finRange (T.shape.buckets h)).flatMap fun b =>
      (List.finRange B).flatMap fun y =>
        (List.finRange m).map fun addr =>
          ([q.val, 1, h.val, b.val, y.val, addr.val],
            tileArrayOrdinal q addr (T.column ⟨h, b⟩ y))

theorem tileRawFirstRound_eq {k M m B : ℕ} {q : Fin k} (a : Addresses k M m)
    (T : TileSymbolicState M m q B) :
    tileRawFirstRound (tileInput a) q.val (tileEncodeState T) = tileFirstRoundCode T := by
  unfold tileRawFirstRound tileFirstRoundCode tileEncodeState
  simp only [List.cons.injEq, true_and]
  rw [zipIdx_map_finRange, List.flatMap_map]
  apply List.flatMap_congr
  intro h _
  simp only [tileEncodeHistory]
  rw [zipIdx_map_finRange, List.flatMap_map]
  apply List.flatMap_congr
  intro b _
  simp only [tileEncodeBucket]
  rw [zipIdx_map_finRange, List.flatMap_map]
  apply List.flatMap_congr
  intro y _
  change tileRawFirstColumn (tileInput a) q.val h.val b.val y.val (T.column ⟨h, b⟩ y).val = _
  unfold tileRawFirstColumn
  change (List.range m).map _ = _
  rw [range_eq_finRange m, List.map_map]
  apply List.map_congr_left
  intro addr _
  refine Prod.ext rfl ?_
  change 1 + (q.val * m + addr.val) * M + (T.column ⟨h, b⟩ y).val =
    1 + q.val * (m * M) + addr.val * M + (T.column ⟨h, b⟩ y).val
  ring

def tileNaturalFirst (k : ℕ) (p : TileInput) : List TileRawFirstEntry :=
  ((List.range k).map (fun q => tileRawFirstRound p q (tileNaturalRound k q p))).flatten

theorem tileNaturalFirst_polyTime (k : ℕ) :
    ComputableInPolyTime (tileNaturalFirst k) TileNaturalInputEncoding (encList TileRawFirstEntryEncoding) := by
  let hP := ComputableInPolyTime.id' (encIn := TileNaturalInputEncoding)
  exact (ComputableInPolyTime.flatten TileRawFirstEntryEncoding).comp
    (tileFixedList_polyTime (fun q p => tileRawFirstRound p q (tileNaturalRound k q p)) _
      (fun q _ => tileRawFirstRound_polyTime.comp
        (hP.prod ((ComputableInPolyTime.const q).prod (tileNaturalRound_polyTime k q)))))

theorem tileNaturalFirst_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (a : Addresses k M m) :
    let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
    let L := tileLayout s H.rounds_pos H.rows_pos a
    let T := tileLabels s H.rounds_pos H.rows_pos a
    (tileNaturalFirst k (tileInput a)).map Prod.fst = (L.firstRecipes m).map Prod.fst ∧
      (tileNaturalFirst k (tileInput a)).map Prod.snd = T.firstOrdinals := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  let L := tileLayout s H.rounds_pos H.rows_pos a
  let T : TileLayoutLabels L m := tileLabels s H.rounds_pos H.rows_pos a
  have hExact : tileNaturalFirst k (tileInput a) =
      (List.finRange L.count).flatMap fun q => tileFirstRoundCode (T.member q) := by
    change (List.range L.count).flatMap _ = _
    rw [range_eq_finRange L.count, List.flatMap_map]
    apply List.flatMap_congr
    intro q _
    have hq : q.val < k := q.isLt
    rw [tileNaturalRound_eq H a q.val hq]
    exact tileRawFirstRound_eq a (T.member q)
  change _ = (L.firstRecipes m).map Prod.fst ∧ _ = T.firstOrdinals
  rw [hExact]
  constructor
  · simp only [RealisationLayout.firstRecipes, List.map_flatMap]
    apply List.flatMap_congr
    intro q _
    simp only [tileFirstRoundCode, List.map_cons, List.map_flatMap, List.map_map, Function.comp_def,
      RealisationLayout.constantKey, RealisationLayout.tableKey]
    rfl
  · simp only [TileLayoutLabels.firstOrdinals, List.map_flatMap]
    apply List.flatMap_congr
    intro q _
    simp only [tileFirstRoundCode, List.map_cons, List.map_flatMap, List.map_map, Function.comp_def]
    rfl

end Obfuscation.Bilinear

end
