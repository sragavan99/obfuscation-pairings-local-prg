module

public import Obfuscation.Lib.Bilinear.TileProgramWords
public import Obfuscation.Lib.Bilinear.TileProgramCross
public import Obfuscation.Lib.Bilinear.RoundPublicProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD

/-!
Outside Lean: Lean's list order and indexing laws (`List.map_map`, `List.flatMap_congr`,
`List.getD_eq_getElem`) and cslib-frontier's polynomial-time list and option composition
(`mapWithInput`, `flatMapWithInput`, `flatten`, `optionSome`, `ite_decide`).

Checks the polynomial-time second recipe enumeration and its exact agreement with the
recursively constructed tile descriptions.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileSecondDescription := List ℕ × Option TileSum
abbrev TileSecondDescriptionEncoding := encProd (encList encUnary)
  (Turing.MultiTapeTM.encOption (encList (encList TileRawEntryEncoding)))

/-- Read a product by appending the remaining factors to the multiplier at the cell. -/
def tileRawCellWord (k : ℕ) (p : TileInput) (q : ℕ) (S : TileRawState)
    (h b row col : ℕ) : List TileEntry :=
  tileRawMultiplier S h b row ++ tileRawRemainingWord k p q row (tileRawColumn S h b col)

def tileRawDirectRecipe (k : ℕ) (p : TileInput) (q : ℕ) (S : TileRawState)
    (code : List ℕ) : TileSecondDescription :=
  (q :: 1 :: code,
    some [tileRawCellWord k p q S (code.getD 0 0) (code.getD 1 0) (code.getD 2 0) (code.getD 3 0)])

def tileRawPrivateRecipe (k : ℕ) (p : TileInput) (q B : ℕ) (S : TileRawState)
    (g : PublicGrid) (C : List PartitionCell) : TileSecondDescription :=
  let bounded := C.map (boundedGridCell B)
  (q :: 2 :: rawGridCode g ++ bounded.flatMap (fun c => [c.1, c.2]),
    some (bounded.map fun c =>
      tileRawCellWord k p (q + 1) S g.1.1 g.1.2 (g.2.2.2.getD c.1 0) c.2))

def tileRawTerminalRecipe (q : ℕ) (S : TileRawState) (c : PublicCellDatum) : TileSecondDescription :=
  ([q, 0, c.1.1, c.1.2, c.2.2.1.1], some [tileRawMultiplier S c.1.1 c.1.2 c.2.2.1.1])

def tileRawSecondRound (k : ℕ) (p : TileInput) (q B r : ℕ) (S : TileRawState) :
    List TileSecondDescription :=
  let hist := tileRawHistories p q S
  ([q, 0], none) :: if q + 1 < k then
    let parts := partitionProgram (B, r)
    let grids := rawPublicGrids (rawGroupedHistories p.2.1 B hist)
    (rawDirectData B parts.1 hist).map (tileRawDirectRecipe k p q S) ++
      grids.flatMap (fun g => parts.2.map (tileRawPrivateRecipe k p q B S g))
  else
    (rawRoundCells 1 hist).map (tileRawTerminalRecipe q S)

private abbrev TileRecipeContextEncoding := encProd TileNaturalInputEncoding (encProd encUnary TileRawStateEncoding)
private abbrev TileRecipePositionEncoding := encProd encUnary (encProd encUnary (encProd encUnary encUnary))
private abbrev TileDirectRecipeEncoding := encProd TileRecipeContextEncoding (encList encUnary)
private abbrev TilePrivateContextEncoding := encProd TileRecipeContextEncoding (encProd encUnary PublicGridEncoding)
private abbrev TilePrivateRecipeEncoding := encProd TilePrivateContextEncoding PartitionGridEncoding
private abbrev TileTerminalRecipeEncoding := encProd (encProd encUnary TileRawStateEncoding) PublicCellDatumEncoding

private theorem tileRawCellWord_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : (TileInput × ℕ × TileRawState) × ℕ × ℕ × ℕ × ℕ =>
      tileRawCellWord k p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd TileRecipeContextEncoding TileRecipePositionEncoding) (encList TileRawEntryEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := encProd TileRecipeContextEncoding TileRecipePositionEncoding)
  let hState := h.fst'.snd'.snd'
  let hH := h.snd'.fst'
  let hB := h.snd'.snd'.fst'
  let hRow := h.snd'.snd'.snd'.fst'
  let hCol := h.snd'.snd'.snd'.snd'
  have hMultiplier := tileRawMultiplier_polyTime.comp (hState.prod (hH.prod (hB.prod hRow)))
  have hColumn := tileRawColumn_polyTime.comp (hState.prod (hH.prod (hB.prod hCol)))
  have hRemaining := (tileRawRemainingWord_polyTime k).comp (h.fst'.fst'.prod
    (h.fst'.snd'.fst'.prod (hRow.prod hColumn)))
  exact ComputableInPolyTime.listAppend' hMultiplier hRemaining

private theorem tileRawDirectRecipe_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : (TileInput × ℕ × TileRawState) × List ℕ =>
      tileRawDirectRecipe k p.1.1 p.1.2.1 p.1.2.2 p.2)
      TileDirectRecipeEncoding TileSecondDescriptionEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TileDirectRecipeEncoding)
  have hIndex (n : ℕ) := ComputableInPolyTime.listGetDWithInput h.snd' (ComputableInPolyTime.const n) 0
  have hKey := ComputableInPolyTime.cons' h.fst'.snd'.fst'
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1) h.snd')
  have hWord := (tileRawCellWord_polyTime k).comp
    (h.fst'.prod ((hIndex 0).prod ((hIndex 1).prod ((hIndex 2).prod (hIndex 3)))))
  have hSum := ComputableInPolyTime.cons' hWord (ComputableInPolyTime.const [])
  exact hKey.prod ((ComputableInPolyTime.optionSome _).comp hSum)

private theorem tileRawPrivateRecipe_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : ((TileInput × ℕ × TileRawState) × ℕ × PublicGrid) × List PartitionCell =>
      tileRawPrivateRecipe k p.1.1.1 p.1.1.2.1 p.1.2.1 p.1.1.2.2 p.1.2.2 p.2)
      TilePrivateRecipeEncoding TileSecondDescriptionEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TilePrivateRecipeEncoding)
  let hArg := ComputableInPolyTime.fst TilePrivateRecipeEncoding PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd TilePrivateRecipeEncoding PartitionCellEncoding
  have hBound := boundedGridCell_polyTime.comp (hArg.fst'.snd'.fst'.prod hCell)
  have hBounds := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((TileInput × ℕ × TileRawState) × ℕ × PublicGrid) × List PartitionCell) c =>
      boundedGridCell p.1.2.1 c) h.snd' hBound
  let hLoc := ComputableInPolyTime.id' (encIn := PublicRowEncoding)
  have hFlatten : ComputableInPolyTime (fun p : PartitionCell => [p.1, p.2])
      PublicRowEncoding (encList encUnary) :=
    ComputableInPolyTime.cons' hLoc.fst' (ComputableInPolyTime.cons' hLoc.snd' (ComputableInPolyTime.const []))
  have hTail := ComputableInPolyTime.flatMapWithInput (f := fun _ (c : PartitionCell) => [c.1, c.2]) hBounds
    (hFlatten.comp (ComputableInPolyTime.snd TilePrivateRecipeEncoding PublicRowEncoding))
  have hGrid := rawGridCode_polyTime.comp h.fst'.snd'.snd'
  have hKey := ComputableInPolyTime.cons' h.fst'.fst'.snd'.fst' (ComputableInPolyTime.cons'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.listAppend' hGrid hTail))
  let hW := ComputableInPolyTime.fst TilePrivateRecipeEncoding PublicRowEncoding
  let hC := ComputableInPolyTime.snd TilePrivateRecipeEncoding PublicRowEncoding
  let hG := hW.fst'.snd'.snd'
  have hRow := ComputableInPolyTime.listGetDWithInput hG.snd'.snd'.snd' hC.fst' 0
  have hNext := ComputableInPolyTime.unary_add' hW.fst'.fst'.snd'.fst' (ComputableInPolyTime.const 1)
  have hWord := (tileRawCellWord_polyTime k).comp
    ((hW.fst'.fst'.fst'.prod (hNext.prod hW.fst'.fst'.snd'.snd')).prod
      (hG.fst'.fst'.prod (hG.fst'.snd'.prod (hRow.prod hC.snd'))))
  have hWords := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((TileInput × ℕ × TileRawState) × ℕ × PublicGrid) × List PartitionCell) (c : PartitionCell) =>
      tileRawCellWord k p.1.1.1 (p.1.1.2.1 + 1) p.1.1.2.2
      p.1.2.2.1.1 p.1.2.2.1.2 (p.1.2.2.2.2.2.getD c.1 0) c.2) hBounds hWord
  exact hKey.prod ((ComputableInPolyTime.optionSome _).comp hWords)

private theorem tileRawTerminalRecipe_polyTime :
    ComputableInPolyTime (fun p : (ℕ × TileRawState) × PublicCellDatum => tileRawTerminalRecipe p.1.1 p.1.2 p.2)
      TileTerminalRecipeEncoding TileSecondDescriptionEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TileTerminalRecipeEncoding)
  let hH := h.snd'.fst'.fst'
  let hB := h.snd'.fst'.snd'
  let hRow := h.snd'.snd'.snd'.fst'.fst'
  have hWord := tileRawMultiplier_polyTime.comp (h.fst'.snd'.prod (hH.prod (hB.prod hRow)))
  have hSum := ComputableInPolyTime.cons' hWord (ComputableInPolyTime.const [])
  have hKey := ComputableInPolyTime.cons' h.fst'.fst' (ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.cons' hH (ComputableInPolyTime.cons' hB
      (ComputableInPolyTime.cons' hRow (ComputableInPolyTime.const [])))))
  exact hKey.prod ((ComputableInPolyTime.optionSome _).comp hSum)

abbrev TileSecondRoundEncoding := encProd TileNaturalInputEncoding
  (encProd encUnary (encProd encUnary (encProd encUnary TileRawStateEncoding)))

theorem tileRawSecondRound_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : TileInput × ℕ × ℕ × ℕ × TileRawState =>
      tileRawSecondRound k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      TileSecondRoundEncoding (encList TileSecondDescriptionEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TileSecondRoundEncoding)
  let hQ := h.snd'.fst'
  let hB := h.snd'.snd'.fst'
  let hR := h.snd'.snd'.snd'.fst'
  let hState := h.snd'.snd'.snd'.snd'
  have hMeta := h.fst'.prod (hQ.prod hState)
  have hHist := tileRawHistories_polyTime.comp hMeta
  have hParts := partitionProgram_polyTime.comp (hB.prod hR)
  have hDirect := rawDirectData_polyTime.comp ((hB.prod hParts.fst').prod hHist)
  let hA := ComputableInPolyTime.fst TileSecondRoundEncoding (encList encUnary)
  let hD := ComputableInPolyTime.snd TileSecondRoundEncoding (encList encUnary)
  have hDirectRecipes := ComputableInPolyTime.mapWithInput
    (f := fun (p : TileInput × ℕ × ℕ × ℕ × TileRawState) c => tileRawDirectRecipe k p.1 p.2.1 p.2.2.2.2 c)
    hDirect ((tileRawDirectRecipe_polyTime k).comp ((hMeta.comp hA).prod hD))
  have hGrouped := rawGroupedHistories_polyTime.comp (h.fst'.snd'.fst'.prod (hB.prod hHist))
  have hGrids := rawPublicGrids_polyTime.comp hGrouped
  let hG := ComputableInPolyTime.fst TileSecondRoundEncoding PublicGridEncoding
  let hGrid := ComputableInPolyTime.snd TileSecondRoundEncoding PublicGridEncoding
  let hPC := ComputableInPolyTime.fst (encProd TileSecondRoundEncoding PublicGridEncoding) PartitionGridEncoding
  let hC := ComputableInPolyTime.snd (encProd TileSecondRoundEncoding PublicGridEncoding) PartitionGridEncoding
  have hPrivate := (tileRawPrivateRecipe_polyTime k).comp
    (((hMeta.comp hPC.fst').prod ((hB.comp hPC.fst').prod hPC.snd')).prod hC)
  have hGridRecipes := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TileInput × ℕ × ℕ × ℕ × TileRawState) × PublicGrid) c =>
      tileRawPrivateRecipe k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2 c)
    (hParts.snd'.comp hG) hPrivate
  have hPrivateRecipes := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TileInput × ℕ × ℕ × ℕ × TileRawState) g =>
      (partitionProgram (p.2.2.1, p.2.2.2.1)).2.map
        (tileRawPrivateRecipe k p.1 p.2.1 p.2.2.1 p.2.2.2.2 g)) hGrids hGridRecipes
  let hTC := ComputableInPolyTime.fst TileSecondRoundEncoding PublicCellDatumEncoding
  let hCell := ComputableInPolyTime.snd TileSecondRoundEncoding PublicCellDatumEncoding
  have hTerminalCells := rawRoundCells_polyTime.comp ((ComputableInPolyTime.const 1).prod hHist)
  have hTerminal := ComputableInPolyTime.mapWithInput
    (f := fun (p : TileInput × ℕ × ℕ × ℕ × TileRawState) c => tileRawTerminalRecipe p.2.1 p.2.2.2.2 c) hTerminalCells
    (tileRawTerminalRecipe_polyTime.comp (((hQ.prod hState).comp hTC).prod hCell))
  have hCond := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_add' hQ (ComputableInPolyTime.const 1)) (ComputableInPolyTime.const k)
  have hTail := ComputableInPolyTime.ite_decide hCond
    (ComputableInPolyTime.listAppend' hDirectRecipes hPrivateRecipes) hTerminal
  have hConstant : ComputableInPolyTime (fun p : TileInput × ℕ × ℕ × ℕ × TileRawState =>
      ([p.2.1, 0], none)) TileSecondRoundEncoding TileSecondDescriptionEncoding :=
    (ComputableInPolyTime.cons' hQ (ComputableInPolyTime.const [0])).prod (ComputableInPolyTime.const none)
  exact ComputableInPolyTime.cons' hConstant hTail

private theorem tileRawCellWord_eq {k M m B : ℕ} {q : Fin k} (a : Addresses k M m)
    (T : TileSymbolicState M m q B) (t : Fin k) (b : T.shape.Bucket) (row : T.shape.Row b.1)
    (col : Fin B) :
    tileRawCellWord k (tileInput a) t.val (tileEncodeState T) b.1.val b.2.val row.val.val col.val =
      (T.multiplier b row ++ TileSymbolicState.remainingWord t (fun d => a d row.val) (T.column b col)).map
        TileArrayIndex.code := by
  rw [tileRawCellWord, tileRawMultiplier_eq, tileRawColumn_eq, tileRawRemainingWord_eq, List.map_append]

private theorem tileRawDirectRecipe_eq {k M m B : ℕ} {q : Fin k} (a : Addresses k M m)
    (T : TileSymbolicState M m q B) (c : T.shape.Cell B) :
    tileRawDirectRecipe k (tileInput a) q.val (tileEncodeState T) c.code =
      (q.val :: 1 :: c.code, some [(T.cellWord a c).map TileArrayIndex.code]) := by
  unfold tileRawDirectRecipe Shape.Cell.code
  simpa [List.getD, TileSymbolicState.cellWord] using congrArg (fun w =>
    (q.val :: 1 :: c.code, some [w])) (tileRawCellWord_eq a T q c.bucket c.row c.column)

private theorem tileRawPrivateRecipe_eq {k M m B : ℕ} (ν : Step k) (a : Addresses k M m)
    (T : TileSymbolicState M m ν.round B) (g : Grid T.shape (a ν.round) B) (C : Finset (GridCell B)) :
    tileRawPrivateRecipe k (tileInput a) ν.round.val B (tileEncodeState T) (publicGrid g) (describeGridCells C) =
      (ν.round.val :: 2 :: g.code ++ ((gridCellOrder B).filter fun p => decide (p ∈ C)).flatMap
        (fun c => [c.1.val, c.2.val]), some (TileLayoutLabels.privateWords ν T a g C)) := by
  unfold tileRawPrivateRecipe describeGridCells TileLayoutLabels.privateWords
  dsimp only
  rw [List.map_map, List.flatMap_map, List.map_map, rawGridCode_eq]
  congr 2
  · exact List.flatMap_congr fun c _ => by simp only [Function.comp_apply, boundedGridCell_eq]
  · apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, boundedGridCell_eq]
    have hc : c.1.val < ((publicGrid g).2.2.2).length := by
      simp [publicGrid, publicGroup]
    have hRow : (publicGrid g).2.2.2.getD c.1.val 0 = (g.group.row c.1).val.val := by
      rw [List.getD_eq_getElem _ _ hc]
      simp [publicGrid, publicGroup]
    rw [hRow]
    exact tileRawCellWord_eq a T ν.next g.bucket (g.group.row c.1) c.2

private theorem tileRawTerminalRecipes_eq {k M m B : ℕ} {q : Fin k} (a : Addresses k M m)
    (T : TileSymbolicState M m q B) :
    (rawRoundCells 1 (publicHistories T.shape (a q))).map (tileRawTerminalRecipe q.val (tileEncodeState T)) =
      T.shape.rowBuckets.map fun c =>
        ([q.val, 0, c.1.1.val, c.1.2.val, c.2.val.val], some [(T.multiplier c.1 c.2).map TileArrayIndex.code]) := by
  rw [rawRoundCells_eq, List.map_map, Shape.cells, Shape.rowBuckets, List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro h _
  rw [List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  rw [List.map_flatMap, List.map_map]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, ← List.map_eq_flatMap]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, publicCellDatum, tileRawTerminalRecipe]
  rw [tileRawMultiplier_eq T ⟨h, b⟩ ⟨row.val, (Finset.mem_sort (· ≤ ·)).mp row.property⟩]

private theorem tileRawSecondRound_eq {k M m : ℕ} {L : RealisationLayout k M}
    (T : TileLayoutLabels L m) (s : Schedule k) (a : Fin L.count → Addresses k M m)
    (i : Fin L.count) (hi : (L.round i).val = i.val) (r : ℕ)
    (hr : ∀ (h : (L.round i).val + 1 < k), r = s.r M (RealisationLayout.asStep (L.round i) h)) :
    tileRawSecondRound k (tileInput (a i)) (L.round i).val (L.width i) r (tileEncodeState (T.member i)) =
      (L.constantKey i, none) ::
        if h : (L.round i).val + 1 < k then
          let ν := RealisationLayout.asStep (L.round i) h
          let addr := a i ν.round
          let P := partition (L.width i) (s.r M ν)
          let ds := (directCells (L.shape i) addr P).map fun c =>
            (L.directKey i c, some [((T.member i).cellWord (a i) c).map TileArrayIndex.code])
          let ps := (gridOrder (L.shape i) addr (L.width i)).flatMap fun g =>
            P.matchingOrder.map fun C =>
              (L.sumKey i g C, some (TileLayoutLabels.privateWords ν
                ((T.member i).align (RealisationLayout.asStep_round (L.round i) h).symm) (a i) g C))
          ds ++ ps
        else
          (L.shape i).rowBuckets.map fun c =>
            (L.multiplierKey i c.1 c.2, some [(T.multiplier i c.1 c.2).map TileArrayIndex.code]) := by
  unfold tileRawSecondRound
  rw [tileRawHistories_eq]
  dsimp only
  have hConstant : ([(L.round i).val, 0], none) = ((L.constantKey i, none) : TileSecondDescription) := by
    simp [RealisationLayout.constantKey, hi]
  rw [hConstant]
  congr 1
  by_cases h : (L.round i).val + 1 < k
  · rw [ite_eq_left h, dite_eq_left h, hr h, partitionProgram_eq]
    let ν := RealisationLayout.asStep (L.round i) h
    let addr := a i ν.round
    let P := partition (L.width i) (s.r M ν)
    change (rawDirectData (L.width i) (partitionDescription P).1 (publicHistories (L.shape i) addr)).map _ ++
      (rawPublicGrids (rawGroupedHistories m (L.width i) (publicHistories (L.shape i) addr))).flatMap _ = _
    rw [rawDirectData_eq, rawPublicGrids_eq, List.map_map, List.flatMap_map]
    congr 1
    · apply List.map_congr_left
      intro c _
      refine (tileRawDirectRecipe_eq (a i) (T.member i) c).trans ?_
      simp only [RealisationLayout.directKey, hi, List.cons_append, List.nil_append]
      rfl
    · apply List.flatMap_congr
      intro g _
      change ((P.matchingOrder.map describeGridCells).map _) = _
      rw [List.map_map]
      apply List.map_congr_left
      intro C _
      have hEncode : tileEncodeState ((T.member i).align (RealisationLayout.asStep_round (L.round i) h).symm) =
          tileEncodeState (T.member i) := rfl
      have hRecipe := tileRawPrivateRecipe_eq ν (a i)
        ((T.member i).align (RealisationLayout.asStep_round (L.round i) h).symm) g C
      rw [hEncode] at hRecipe
      refine hRecipe.trans ?_
      simp only [RealisationLayout.sumKey, show ν.round.val = (L.round i).val from rfl, hi,
        List.cons_append, List.nil_append]
      rfl
  · rw [ite_eq_right h, dite_eq_right h, tileRawTerminalRecipes_eq]
    apply List.map_congr_left
    intro c _
    simp only [RealisationLayout.multiplierKey, hi, TileLayoutLabels.member]

theorem tileRawSecondRounds_eq {k M m : ℕ} (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (a : Addresses k M m) (width cap : ℕ → ℕ)
    (hWidth : ∀ i : Fin k, width i.val = s.B M i)
    (hCap : ∀ v : Step k, cap v.round.val = s.r M v) :
    (List.range k).flatMap (fun q =>
      let S := if h : q < k then tileEncodeState (tileRound s hk hM a q h) else []
      tileRawSecondRound k (tileInput a) q (width q) (cap q) S) =
      (tileLabels s hk hM a).secondDescriptions s (fun _ => a) := by
  rw [range_eq_finRange, List.flatMap_map, TileLayoutLabels.secondDescriptions]
  apply List.flatMap_congr
  intro i _
  simp only [dite_eq_left i.isLt, hWidth]
  exact tileRawSecondRound_eq (tileLabels s hk hM a) s (fun _ => a) i rfl _ (fun h =>
    hCap (RealisationLayout.asStep i h))

/-- Compile all rounds in their realization order, including the second-list constant markers. -/
def tileNaturalSecond (k : ℕ) (p : TileInput) : List TileSecondDescription :=
  (List.range k).flatMap fun q => tileRawSecondRound k p q (tileNaturalPower p (tileGridDenominator q))
    (tileNaturalPower p (tileCapDenominator k q)) (tileNaturalRound k q p)

theorem tileNaturalSecond_polyTime (k : ℕ) :
    ComputableInPolyTime (tileNaturalSecond k) TileNaturalInputEncoding (encList TileSecondDescriptionEncoding) := by
  let f (q : ℕ) (p : TileInput) := tileRawSecondRound k p q (tileNaturalPower p (tileGridDenominator q))
    (tileNaturalPower p (tileCapDenominator k q)) (tileNaturalRound k q p)
  have hFixed (q : ℕ) : ComputableInPolyTime (f q) TileNaturalInputEncoding (encList TileSecondDescriptionEncoding) :=
    (tileRawSecondRound_polyTime k).comp
      (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.const q).prod
        ((tileNaturalPower_polyTime (tileGridDenominator q)).prod
          ((tileNaturalPower_polyTime (tileCapDenominator k q)).prod (tileNaturalRound_polyTime k q)))))
  have hList := tileFixedList_polyTime f (List.range k) (fun q _ => hFixed q)
  exact ((ComputableInPolyTime.flatten TileSecondDescriptionEncoding).comp hList).of_enc_eq fun p =>
    by rw [tileNaturalSecond, List.flatMap_def]; rfl

theorem tileNaturalSecond_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (a : Addresses k M m) :
    tileNaturalSecond k (tileInput a) =
      (tileLabels (tileSchedule H.rounds_pos (tileEndpoint_pos H)) H.rounds_pos H.rows_pos a).secondDescriptions
        (tileSchedule H.rounds_pos (tileEndpoint_pos H)) (fun _ => a) := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  let width := fun q => tileNaturalPower (tileInput a) (tileGridDenominator q)
  let cap := fun q => tileNaturalPower (tileInput a) (tileCapDenominator k q)
  refine Eq.trans ?_ (tileRawSecondRounds_eq s H.rounds_pos H.rows_pos a width cap
    (tileNaturalWidth_eq H a) (tileNaturalCap_eq H a))
  unfold tileNaturalSecond
  apply List.flatMap_congr
  intro q hq
  have h := List.mem_range.mp hq
  rw [tileNaturalRound_eq H a q h, dite_eq_left h]

end Obfuscation.Bilinear

end
