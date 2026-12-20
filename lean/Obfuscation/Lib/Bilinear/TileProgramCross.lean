module

public import Obfuscation.Lib.Bilinear.TileProgramState
public import Obfuscation.Lib.Bilinear.TileProgramSegments
public import Obfuscation.Lib.Bilinear.TileChain

/-!
Outside Lean: cslib-frontier's polynomial-time composition on products and lists
(`comp`, `mapWithInput`, `listAppend'`, `range`, `cons'`) and Lean's finite
ordinal and list map identities.

Checks the successive cross-state transitions, their column and multiplier
labels, and the fixed-round polynomial-time construction of each state.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileRawCrossInput := (TileInput × ℕ × TileRawState) × ℕ × ℕ × PartitionDescription
abbrev TileRawCrossInputEncoding := encProd
  (encProd TileNaturalInputEncoding (encProd encUnary TileRawStateEncoding))
  (encProd encUnary (encProd encUnary partitionOutputEncoding))

def tileRawCrossBucket (p : TileRawCrossInput) (history : PublicSplitHistory) (b : ℕ) : TileRawBucket :=
  let h := history.1.1
  let x := history.1.2
  let B := p.2.1
  let B' := p.2.2.1
  let parts := p.2.2.2
  let (parent, y, segment) := tileCrossColumns B B' parts x b
  let col := fun y' => tileRawColumn p.1.2.2 h parent y'
  ((List.range B').map fun y' => col (tileSegmentColumn B B' parts x y segment y'),
    history.2.2.map fun row => tileRawMultiplier p.1.2.2 h parent row ++
      [(p.1.2.1, tileAddress p.1.1 p.1.2.1 row, col y)])

theorem tileRawCrossBucket_polyTime :
    ComputableInPolyTime (fun t : (TileRawCrossInput × PublicSplitHistory) × ℕ =>
      tileRawCrossBucket t.1.1 t.1.2 t.2)
      (encProd (encProd TileRawCrossInputEncoding PublicSplitHistoryEncoding) encUnary)
      TileRawBucketEncoding := by
  let input := encProd (encProd TileRawCrossInputEncoding PublicSplitHistoryEncoding) encUnary
  let hP := ComputableInPolyTime.id' (encIn := input)
  let p := hP.fst'.fst'
  let hist := hP.fst'.snd'
  let hX := hist.fst'.snd'
  have hSources := tileCrossColumns_polyTime.comp (p.snd'.prod (hX.prod hP.snd'))
  let data := ComputableInPolyTime.fst input encUnary
  let index := ComputableInPolyTime.snd input encUnary
  have hItem := hSources.comp data
  have hColIndex := tileSegmentColumn_polyTime.comp
    ((p.snd'.comp data).prod ((hX.comp data).prod (hItem.snd'.fst'.prod (hItem.snd'.snd'.prod index))))
  have hLookup := tileRawColumn_polyTime.comp
    ((p.fst'.snd'.snd'.comp data).prod
      ((hist.fst'.fst'.comp data).prod (hItem.fst'.prod hColIndex)))
  have hCols := ComputableInPolyTime.mapWithInput
    (f := fun (t : (TileRawCrossInput × PublicSplitHistory) × ℕ) j =>
      let p := t.1.1
      let x := t.1.2.1.2
      let s := tileCrossColumns p.2.1 p.2.2.1 p.2.2.2 x t.2
      tileRawColumn p.1.2.2 t.1.2.1.1 s.1
        (tileSegmentColumn p.2.1 p.2.2.1 p.2.2.2 x s.2.1 s.2.2 j))
    (ComputableInPolyTime.range.comp p.snd'.snd'.fst') hLookup
  have hPrev := tileRawMultiplier_polyTime.comp
    ((p.fst'.snd'.snd'.comp data).prod ((hist.fst'.fst'.comp data).prod (hItem.fst'.prod index)))
  have hY := tileRawColumn_polyTime.comp
    ((p.fst'.snd'.snd'.comp data).prod ((hist.fst'.fst'.comp data).prod (hItem.fst'.prod hItem.snd'.fst')))
  have hAddr := tileAddress_polyTime.comp
    ((p.fst'.fst'.comp data).prod ((p.fst'.snd'.fst'.comp data).prod index))
  have hEntry := (p.fst'.snd'.fst'.comp data).prod (hAddr.prod hY)
  have hWords := ComputableInPolyTime.mapWithInput
    (f := fun (t : (TileRawCrossInput × PublicSplitHistory) × ℕ) row =>
      let p := t.1.1
      let (h, x) := t.1.2.1
      let s := tileCrossColumns p.2.1 p.2.2.1 p.2.2.2 x t.2
      tileRawMultiplier p.1.2.2 h s.1 row ++
        [(p.1.2.1, tileAddress p.1.1 p.1.2.1 row, tileRawColumn p.1.2.2 h s.1 s.2.1)])
    hist.snd'.snd'
    (ComputableInPolyTime.listAppend' hPrev (ComputableInPolyTime.cons' hEntry (ComputableInPolyTime.const [])))
  exact hCols.prod hWords

def tileRawCrossHistory (p : TileRawCrossInput) (h : PublicSplitHistory) : TileRawHistory :=
  (h.2.2, (List.range h.2.1).map (tileRawCrossBucket p h))

theorem tileRawCrossHistory_polyTime :
    ComputableInPolyTime (fun p : TileRawCrossInput × PublicSplitHistory => tileRawCrossHistory p.1 p.2)
      (encProd TileRawCrossInputEncoding PublicSplitHistoryEncoding) TileRawHistoryEncoding := by
  let hH := ComputableInPolyTime.snd TileRawCrossInputEncoding PublicSplitHistoryEncoding
  exact hH.snd'.snd'.prod (ComputableInPolyTime.mapWithInput
    (f := fun (p : TileRawCrossInput × PublicSplitHistory) b => tileRawCrossBucket p.1 p.2 b)
    (ComputableInPolyTime.range.comp hH.snd'.fst') tileRawCrossBucket_polyTime)

def tileRawCross (p : TileRawCrossInput) : TileRawState :=
  let histories := tileRawHistories p.1.1 p.1.2.1 p.1.2.2
  let counts := rawCrossBucketCounts p.2.1 p.2.2.1 p.2.2.2
  (rawReducedHistories p.2.1 counts histories).map (tileRawCrossHistory p)

theorem tileRawCross_polyTime :
    ComputableInPolyTime tileRawCross TileRawCrossInputEncoding TileRawStateEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileRawCrossInputEncoding)
  have hCounts := rawCrossBucketCounts_polyTime.comp hP.snd'
  have hHist := tileRawHistories_polyTime.comp hP.fst'
  have hReduction := rawReducedHistories_polyTime.comp (hP.snd'.fst'.prod (hCounts.prod hHist))
  exact ComputableInPolyTime.mapWithInput
    (f := fun p h => tileRawCrossHistory p h) hReduction tileRawCrossHistory_polyTime

theorem tileRawCross_eq {k M m B B' : ℕ} (q : Step k) (a : Addresses k M m)
    (T : TileSymbolicState M m q.round B) (P : Partition B) (hB' : 0 < B') :
    tileRawCross ((tileInput a, q.round.val, tileEncodeState T), B, B', partitionDescription P) =
      tileEncodeState (T.cross q a P hB') := by
  let raw := crossRawShape T.shape (a q.round) P B'
  let U := T.cross q a P hB'
  let p : TileRawCrossInput := ((tileInput a, q.round.val, tileEncodeState T), B, B', partitionDescription P)
  have hRead := rawReducedHistories_eq T.shape (a q.round) (rawCrossBucketCounts B B' (partitionDescription P))
    (crossBucketsPerOriginal P B') (rawCrossBucketCounts_eq B' P)
  change (rawReducedHistories B (rawCrossBucketCounts B B' (partitionDescription P))
      (tileRawHistories (tileInput a) q.round.val (tileEncodeState T))).map (tileRawCrossHistory p) =
    (List.finRange raw.reduce.historyCount).map (tileEncodeHistory U)
  rw [tileRawHistories_eq, hRead, List.map_map]
  apply List.map_congr_left
  intro h _
  let src : T.shape.History × Fin B := finProdFinEquiv.symm (raw.liveHistory h)
  let hist : PublicSplitHistory := ((src.1.val, src.2.val), raw.reduce.buckets h,
    (raw.reduce.rows h).sort.map Fin.val)
  change tileRawCrossHistory p hist = tileEncodeHistory U h
  simp only [tileRawCrossHistory, tileEncodeHistory]
  congr 1
  rw [range_eq_finRange (raw.reduce.buckets h), List.map_map]
  apply List.map_congr_left
  intro b _
  let child : U.shape.Bucket := ⟨h, b⟩
  let d := crossRawBucket (raw.liftBucket child)
  let parent : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
  have hs : src = d.1 := rfl
  have hSource := tileCrossColumns_eq T.shape (a q.round) P (raw.liftBucket child)
  change tileCrossColumns B B' (partitionDescription P) src.2.val b.val =
    (d.2.1.val, d.2.2.1.val, d.2.2.2.val) at hSource
  change tileRawCrossBucket p hist b.val = tileEncodeBucket U child
  dsimp only [tileRawCrossBucket, tileEncodeBucket, p, hist]
  rw [hSource]
  dsimp only
  rw [hs]
  congr 1
  · rw [range_eq_finRange B', List.map_map]
    apply List.map_congr_left
    intro y _
    rw [Function.comp_apply, tileSegmentColumn_eq, tileRawColumn_eq T parent]
    rfl
  · have hRows : (((raw.reduce.rows h).sort).attach.map fun i => i.val.val) =
        ((raw.reduce.rows h).sort).map Fin.val := List.attach_map_val
    rw [← hRows, List.map_map]
    apply List.map_congr_left
    intro row _
    let i : U.shape.Row h := ⟨row.val, (Finset.mem_sort _).mp row.property⟩
    let j : T.shape.Row parent.1 := originalRow
      (buckets := fun t => T.shape.buckets t.1 * crossBucketsPerOriginal P B' t.2)
      (show raw.Row (raw.liftBucket child).1 from i)
    change tileRawMultiplier (tileEncodeState T) parent.1.val parent.2.val j.val.val ++
      [(q.round.val, tileAddress (tileInput a) q.round.val j.val.val,
        tileRawColumn (tileEncodeState T) parent.1.val parent.2.val d.2.2.1.val)] = _
    rw [tileRawMultiplier_eq T parent j, tileAddress_eq, tileRawColumn_eq T parent]
    change _ = (T.multiplier parent j ++ [(q.round, a q.round j.val,
      T.column parent d.2.2.1)]).map TileArrayIndex.code
    rw [List.map_append]
    rfl

def tileNaturalRound (k : ℕ) : ℕ → TileInput → TileRawState
  | 0, p => tileRawRoot p.1 (tileNaturalPower p (tileGridDenominator 0))
  | n + 1, p =>
    let B := tileNaturalPower p (tileGridDenominator n)
    let B' := tileNaturalPower p (tileGridDenominator (n + 1))
    let r := tileNaturalPower p (tileCapDenominator k n)
    tileRawCross ((p, n, tileNaturalRound k n p), B, B', partitionProgram (B, r))

theorem tileNaturalRound_polyTime (k n : ℕ) :
    ComputableInPolyTime (tileNaturalRound k n) TileNaturalInputEncoding TileRawStateEncoding := by
  induction n with
  | zero =>
    exact tileRawRoot_polyTime.comp ((ComputableInPolyTime.id' (encIn := TileNaturalInputEncoding)).fst'.prod
      (tileNaturalPower_polyTime (tileGridDenominator 0)))
  | succ n ih =>
    let hP := ComputableInPolyTime.id' (encIn := TileNaturalInputEncoding)
    have hB := tileNaturalPower_polyTime (tileGridDenominator n)
    have hB' := tileNaturalPower_polyTime (tileGridDenominator (n + 1))
    have hr := tileNaturalPower_polyTime (tileCapDenominator k n)
    have hParts := partitionProgram_polyTime.comp (hB.prod hr)
    exact tileRawCross_polyTime.comp
      ((hP.prod ((ComputableInPolyTime.const n).prod ih)).prod (hB.prod (hB'.prod hParts)))

theorem tileNaturalRound_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (a : Addresses k M m) (n : ℕ) (hn : n < k) :
    tileNaturalRound k n (tileInput a) =
      tileEncodeState (tileRound (tileSchedule H.rounds_pos (tileEndpoint_pos H)) H.rounds_pos H.rows_pos a n hn) := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  induction n with
  | zero =>
    change tileRawRoot M (tileNaturalPower (tileInput a) (tileGridDenominator 0)) =
      tileEncodeState (TileSymbolicState.root _ _ (s.B_pos M (firstRound H.rounds_pos)))
    have hW := tileNaturalWidth_eq H a (firstRound H.rounds_pos)
    change tileNaturalPower (tileInput a) (tileGridDenominator 0) = s.B M (firstRound H.rounds_pos) at hW
    rw [hW]
    exact tileRawRoot_eq H.rounds_pos H.rows_pos (s.B_pos M (firstRound H.rounds_pos))
  | succ n ih =>
    let q : Step k := ⟨n, by omega⟩
    change tileRawCross ((tileInput a, q.round.val, tileNaturalRound k n (tileInput a)),
      tileNaturalPower (tileInput a) (tileGridDenominator q.round.val),
      tileNaturalPower (tileInput a) (tileGridDenominator q.next.val),
      partitionProgram (tileNaturalPower (tileInput a) (tileGridDenominator q.round.val),
        tileNaturalPower (tileInput a) (tileCapDenominator k q.round.val))) =
      tileEncodeState ((tileRound s H.rounds_pos H.rows_pos a n q.round.isLt).cross q a
        (roundPartition s q) (s.B_pos M q.next))
    rw [ih (show n < k from q.round.isLt), tileNaturalWidth_eq H a q.round, tileNaturalWidth_eq H a q.next,
      tileNaturalCap_eq H a q, partitionProgram_eq]
    exact tileRawCross_eq q a (tileRound s H.rounds_pos H.rows_pos a n (show n < k from q.round.isLt))
      (roundPartition s q) (s.B_pos M q.next)

theorem tileFixedList_polyTime {A X : Type} {encA : A ↪ List Bool} {encX : X ↪ List Bool}
    (f : ℕ → X → A) (l : List ℕ)
    (hf : ∀ i ∈ l, ComputableInPolyTime (f i) encX encA) :
    ComputableInPolyTime (fun x => l.map fun i => f i x) encX (encList encA) := by
  induction l with
  | nil => exact ComputableInPolyTime.const []
  | cons i l ih =>
    exact ComputableInPolyTime.cons' (hf i List.mem_cons_self) (ih fun j hj => hf j (List.mem_cons_of_mem i hj))

end Obfuscation.Bilinear

end
