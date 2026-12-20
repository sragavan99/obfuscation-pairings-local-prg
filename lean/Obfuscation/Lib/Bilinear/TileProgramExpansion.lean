module

public import Obfuscation.Lib.Bilinear.TileProgramFirst
public import Obfuscation.Lib.Bilinear.RoundPublicTerms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time arithmetic and list composition
(`unary_add'`, `unary_mul'`, `unary_to_binary`, `findWithInput`,
`filterWithInput`, `mapWithInput`, `flatMapWithInput`, `listGetDWithInput`,
`optionElimWithInput`, `ite'`).

Checks the public local expansion program for a recursive tile cell, including
the first and second recipe keys and every subtraction child address.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileCellCode := List ℕ
abbrev TileCellCodeEncoding := encList encUnary
abbrev TileExpansionCode := List ℕ × List ℕ × List TileCellCode
abbrev TileExpansionCodeEncoding := encProd TileCellCodeEncoding
  (encProd TileCellCodeEncoding (encList TileCellCodeEncoding))

def tilePublicCell (p : TileInput) (q : ℕ) (S : TileRawState) (c : TileCellCode) : PublicCellDatum :=
  let h := c.getD 0 0
  let b := c.getD 1 0
  let row := c.getD 2 0
  let y := c.getD 3 0
  ((h, b), ((tileRawHistories p q S).getD h (0, [])).2, (row, tileAddress p q row), y)

abbrev TileCellInputEncoding := encProd TileFirstRoundEncoding TileCellCodeEncoding

theorem tilePublicCell_polyTime :
    ComputableInPolyTime (fun p : (TileInput × ℕ × TileRawState) × TileCellCode =>
      tilePublicCell p.1.1 p.1.2.1 p.1.2.2 p.2)
      TileCellInputEncoding PublicCellDatumEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileCellInputEncoding)
  have hAt (n : ℕ) := ComputableInPolyTime.listGetDWithInput hP.snd' (ComputableInPolyTime.const n) 0
  have hHist := tileRawHistories_polyTime.comp hP.fst'
  have hRows := (ComputableInPolyTime.listGetDWithInput hHist (hAt 0) (0, [])).snd'
  have hA := tileAddress_polyTime.comp (hP.fst'.fst'.prod (hP.fst'.snd'.fst'.prod (hAt 2)))
  exact ((hAt 0).prod (hAt 1)).prod (hRows.prod (((hAt 2).prod hA).prod (hAt 3)))

theorem tilePublicCell_eq {k M m B : ℕ} {q : Fin k} (a : Addresses k M m)
    (T : TileSymbolicState M m q B) (c : T.shape.Cell B) :
    tilePublicCell (tileInput a) q.val (tileEncodeState T) c.code = publicCellDatum T.shape (a q) c := by
  simp only [tilePublicCell, Shape.Cell.code, List.getD_cons_zero, List.getD_cons_succ, tileRawHistories_eq,
    tileAddress_eq, publicHistories, getD_map_finRange, publicCellDatum]

def tilePublicGrid (B : ℕ) (c : PublicCellDatum) : PublicGrid × PartitionCell :=
  let group := (rawRowGroupAt B c.2.1 c.2.2.1).elim (0, 0) id
  let addr := c.2.2.1.2
  let rows := rawRowClass c.2.1 addr
  let members := (List.range B).map fun x => rows.getD (group.1 * B + x) 0
  ((c.1, addr, group.1, members), (group.2, c.2.2.2))

theorem tilePublicGrid_polyTime :
    ComputableInPolyTime (fun p : ℕ × PublicCellDatum => tilePublicGrid p.1 p.2)
      (encProd encUnary PublicCellDatumEncoding) (encProd PublicGridEncoding PartitionCellEncoding) := by
  let e := encProd encUnary PublicCellDatumEncoding
  let hP := ComputableInPolyTime.id' (encIn := e)
  let hB := hP.fst'
  let hCell := hP.snd'
  let hRows := hCell.snd'.fst'
  let hRow := hCell.snd'.snd'.fst'
  let hAddr := hRow.snd'
  have hClass := rawRowClass_polyTime.comp (hRows.prod hAddr)
  have hOption := rawRowGroupAt_polyTime.comp (hB.prod (hRows.prod hRow))
  have hGroup : ComputableInPolyTime
      (fun p : ℕ × PublicCellDatum => (rawRowGroupAt p.1 p.2.2.1 p.2.2.2.1).elim (0, 0) id)
      e PublicRowEncoding := by
    exact ComputableInPolyTime.optionElimWithInput (body := fun _ g => g)
      hOption (ComputableInPolyTime.const (0, 0)) (ComputableInPolyTime.snd e PublicRowEncoding)
  let hWith := ComputableInPolyTime.fst e encUnary
  let hX := ComputableInPolyTime.snd e encUnary
  have hStart := ComputableInPolyTime.unary_mul' hGroup.fst' hB
  have hIndex := ComputableInPolyTime.unary_add' (hStart.comp hWith) hX
  have hOne := ComputableInPolyTime.listGetDWithInput (hClass.comp hWith) hIndex 0
  have hMembers := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × PublicCellDatum) x =>
      (rawRowClass p.2.2.1 p.2.2.2.1.2).getD
        (((rawRowGroupAt p.1 p.2.2.1 p.2.2.2.1).elim (0, 0) id).1 * p.1 + x) 0)
    (ComputableInPolyTime.range.comp hB) hOne
  have hGrid := hCell.fst'.prod (hAddr.prod (hGroup.fst'.prod hMembers))
  have hPlace := (ComputableInPolyTime.unary_to_binary.comp hGroup.snd').prod
    (ComputableInPolyTime.unary_to_binary.comp hCell.snd'.snd'.snd')
  exact hGrid.prod hPlace

theorem tilePublicGrid_eq {M m B : ℕ} {sh : Shape M} {addr : Fin M → Fin m}
    (g : Grid sh addr B) (c : GridCell B) :
    tilePublicGrid B (publicCellDatum sh addr (g.cell c.1 c.2)) =
      (publicGrid g, (c.1.val, c.2.val)) := by
  have hRow := rowGroupAt_groupRow (g := g.group) (x := c.1)
  have hAddress : addr ((g.group.row c.1).val) = g.group.address :=
    g.group.row_address c.1
  dsimp only [tilePublicGrid, publicCellDatum, Grid.cell]
  rw [rawRowGroupAt_eq, hRow, Option.map_some, Option.elim_some, id_eq, hAddress]
  dsimp only [publicGrid, publicGroup]
  congr 3
  congr 1
  rw [rawRowClass_eq, range_eq_finRange B, List.map_map]
  apply List.map_congr_left
  intro x _
  have hx := (g.group.rank x).isLt
  have hl : g.group.2.val * B + x.val < ((rowClass sh addr g.bucket.1 g.group.address).sort.map Fin.val).length := by
    rw [List.length_map, Finset.length_sort]
    exact hx
  rw [Function.comp_apply, List.getD_eq_getElem _ _ hl, List.getElem_map]
  rfl

def tileFindMatching (pieces : List (List PartitionCell)) (c : PartitionCell) : List PartitionCell :=
  (pieces.find? fun C => C.contains c).elim [] id

theorem tileFindMatching_polyTime :
    ComputableInPolyTime (fun p : List (List PartitionCell) × PartitionCell =>
      tileFindMatching p.1 p.2) (encProd (encList PartitionGridEncoding) PartitionCellEncoding)
      PartitionGridEncoding := by
  let e := encProd (encList PartitionGridEncoding) PartitionCellEncoding
  let hP := ComputableInPolyTime.id' (encIn := e)
  let hWith := ComputableInPolyTime.fst e PartitionGridEncoding
  let hC := ComputableInPolyTime.snd e PartitionGridEncoding
  have hTest := ComputableInPolyTime.contains hC hWith.snd'
  have hSome := ComputableInPolyTime.findWithInput
    (test := fun (p : List (List PartitionCell) × PartitionCell) C => C.contains p.2) hP.fst' hTest
  exact ComputableInPolyTime.optionElimWithInput (body := fun _ C => C)
    hSome (ComputableInPolyTime.const []) hC

theorem tileFindMatching_eq {B r : ℕ} (c : GridCell B) (C : ↥(partition B r).matchings)
    (hc : c ∈ C.val) :
    tileFindMatching (partitionDescription (partition B r)).2 (c.1.val, c.2.val) =
      describeGridCells C.val := by
  have hOrd := partition_nonexceptional_of_mem C.property hc
  obtain ⟨D, _, hUnique⟩ := partition_matching_unique hOrd
  unfold tileFindMatching
  have hFind : ((partitionDescription (partition B r)).2.find? fun piece =>
      piece.contains (c.1.val, c.2.val)) = some (describeGridCells C.val) := by
    have hS : ((partitionDescription (partition B r)).2.find? fun piece =>
        piece.contains (c.1.val, c.2.val)).isSome := List.find?_isSome.mpr
      ⟨describeGridCells C.val, List.mem_map.mpr ⟨C.val, List.mem_toFinset.mp C.property, rfl⟩, by
        simpa only [List.contains_eq_mem, decide_eq_true_eq, describeGridCells_mem] using hc⟩
    obtain ⟨piece, hp⟩ := Option.isSome_iff_exists.mp hS
    obtain ⟨E, hE, hDesc⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
    have hContain := List.find?_some hp
    rw [← hDesc, List.contains_eq_mem, decide_eq_true_eq] at hContain
    change (c.1.val, c.2.val) ∈ describeGridCells E at hContain
    rw [describeGridCells_mem E c] at hContain
    let E' : ↥(partition B r).matchings := ⟨E, List.mem_toFinset.mpr hE⟩
    have hEC : E' = C := (hUnique E' hContain).trans (hUnique C hc).symm
    rw [hp, ← hDesc, show E = C.val from congrArg Subtype.val hEC]
    rfl
  rw [hFind]
  rfl

def tileMatchedExpansion (B B' : ℕ) (parts : PartitionDescription) (children : List PublicSplitHistory)
    (q : ℕ) (g : PublicGrid) (c : PartitionCell) : TileExpansionCode :=
  let matching := tileFindMatching parts.2 c
  let cells := matching.map (boundedGridCell B)
  let marked := matching.filter (· != c)
  let bc := boundedGridCell B c
  ([q, 1, g.1.1, g.1.2, bc.2, g.2.1],
    q :: 2 :: rawGridCode g ++ cells.flatMap (fun t => [t.1, t.2]),
    marked.map (fun x => rawCrossTarget B B' parts children g bc (boundedGridCell B x)))

abbrev TileMatchedDataEncoding := encProd (encProd encUnary (encProd encUnary partitionOutputEncoding))
  (encProd (encList PublicSplitHistoryEncoding) (encProd encUnary PublicGridEncoding))
abbrev TileMatchedInputEncoding := encProd TileMatchedDataEncoding PartitionCellEncoding

theorem tileMatchedExpansion_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × PartitionDescription) × List PublicSplitHistory × ℕ × PublicGrid) × PartitionCell =>
        tileMatchedExpansion p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      TileMatchedInputEncoding TileExpansionCodeEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileMatchedInputEncoding)
  let hB := hP.fst'.fst'.fst'
  let hB' := hP.fst'.fst'.snd'.fst'
  let hParts := hP.fst'.fst'.snd'.snd'
  let hChildren := hP.fst'.snd'.fst'
  let hQ := hP.fst'.snd'.snd'.fst'
  let hGrid := hP.fst'.snd'.snd'.snd'
  let hC := hP.snd'
  have hMatch := tileFindMatching_polyTime.comp (hParts.snd'.prod hC)
  let hWith := ComputableInPolyTime.fst TileMatchedInputEncoding PartitionCellEncoding
  let hOther := ComputableInPolyTime.snd TileMatchedInputEncoding PartitionCellEncoding
  have hBound := boundedGridCell_polyTime.comp ((hB.comp hWith).prod hOther)
  have hSelected := boundedGridCell_polyTime.comp (hB.prod hC)
  have hAbs := ComputableInPolyTime.decide_eq' hOther (hC.comp hWith)
  have hDifferent : ComputableInPolyTime (fun p =>
        p.2 != p.1.2) (encProd TileMatchedInputEncoding PartitionCellEncoding) encBool :=
    (ComputableInPolyTime.bool_not.comp hAbs).of_enc_eq fun _ => by
      simp only [Function.comp_apply, bne, Bool.beq_eq_decide_eq]
  have hMarked := ComputableInPolyTime.filterWithInput (test := fun p t => t != p.2) hMatch hDifferent
  have hCells := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((ℕ × ℕ × PartitionDescription) × List PublicSplitHistory × ℕ × PublicGrid) × PartitionCell)
      (t : PartitionCell) => boundedGridCell p.1.1.1 t) hMatch hBound
  let hPair := ComputableInPolyTime.snd TileMatchedInputEncoding PublicRowEncoding
  have hKeyTail := ComputableInPolyTime.flatMapWithInput
    (f := fun _ (t : PartitionCell) => [t.1, t.2]) hCells
    (ComputableInPolyTime.cons' hPair.fst' (ComputableInPolyTime.cons' hPair.snd' (ComputableInPolyTime.const [])))
  have hFirst := ComputableInPolyTime.cons' hQ
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.cons' hGrid.fst'.fst'
        (ComputableInPolyTime.cons' hGrid.fst'.snd'
          (ComputableInPolyTime.cons' hSelected.snd' (ComputableInPolyTime.cons' hGrid.snd'.fst'
            (ComputableInPolyTime.const []))))))
  have hSecond := ComputableInPolyTime.cons' hQ (ComputableInPolyTime.cons' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.listAppend' (rawGridCode_polyTime.comp hGrid) hKeyTail))
  have hTarget := rawCrossTarget_polyTime.comp
    (((hB.comp hWith).prod ((hB'.comp hWith).prod (hParts.comp hWith))).prod
      ((hChildren.comp hWith).prod ((hGrid.comp hWith).prod ((hSelected.comp hWith).prod hBound))))
  have hTerms := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((ℕ × ℕ × PartitionDescription) × List PublicSplitHistory × ℕ × PublicGrid) × PartitionCell)
      (t : PartitionCell) => rawCrossTarget p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.2
        (boundedGridCell p.1.1.1 p.2) (boundedGridCell p.1.1.1 t)) hMarked hTarget
  exact hFirst.prod (hSecond.prod hTerms)

def tileLocalCode (k q B B' r : ℕ) (hist : List PublicHistory) (c : PublicCellDatum) : TileExpansionCode :=
  if q + 1 < k then
    let parts := partitionProgram (B, r)
    if rawIsDirect B parts.1 c then
      ([q, 0], q :: 1 :: rawCellCode c, [])
    else
      let loc := tilePublicGrid B c
      let children := rawReducedHistories B (rawCrossBucketCounts B B' parts) hist
      tileMatchedExpansion B B' parts children q loc.1 loc.2
  else
    ([q, 1, c.1.1, c.1.2, c.2.2.2, c.2.2.1.2], [q, 0, c.1.1, c.1.2, c.2.2.1.1], [])

abbrev TileLocalInputEncoding := encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
  (encProd (encList PublicHistoryEncoding) PublicCellDatumEncoding))))

theorem tileLocalCode_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × List PublicHistory × PublicCellDatum =>
      tileLocalCode k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      TileLocalInputEncoding TileExpansionCodeEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileLocalInputEncoding)
  let hQ := hP.fst'
  let hB := hP.snd'.fst'
  let hB' := hP.snd'.snd'.fst'
  let hR := hP.snd'.snd'.snd'.fst'
  let hHist := hP.snd'.snd'.snd'.snd'.fst'
  let hCell := hP.snd'.snd'.snd'.snd'.snd'
  have hParts := partitionProgram_polyTime.comp (hB.prod hR)
  have hIsDirect := rawIsDirect_polyTime.comp ((hB.prod hParts.fst').prod hCell)
  have hLoc := tilePublicGrid_polyTime.comp (hB.prod hCell)
  have hCounts := rawCrossBucketCounts_polyTime.comp (hB.prod (hB'.prod hParts))
  have hChildren := rawReducedHistories_polyTime.comp (hB.prod (hCounts.prod hHist))
  have hMatched := tileMatchedExpansion_polyTime.comp
    (((hB.prod (hB'.prod hParts)).prod (hChildren.prod (hQ.prod hLoc.fst'))).prod hLoc.snd')
  let hH := hCell.fst'.fst'
  let hBucket := hCell.fst'.snd'
  let hRow := hCell.snd'.snd'.fst'.fst'
  let hAddr := hCell.snd'.snd'.fst'.snd'
  let hY := hCell.snd'.snd'.snd'
  have hCode := ComputableInPolyTime.cons' hH (ComputableInPolyTime.cons' hBucket
    (ComputableInPolyTime.cons' hRow (ComputableInPolyTime.cons' hY (ComputableInPolyTime.const []))))
  have hDirect := (ComputableInPolyTime.cons' hQ (ComputableInPolyTime.const [0])).prod
    ((ComputableInPolyTime.cons' hQ (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1) hCode)).prod
      (ComputableInPolyTime.const (encOut := encList TileCellCodeEncoding) []))
  have hTFirst := ComputableInPolyTime.cons' hQ (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.cons' hH (ComputableInPolyTime.cons' hBucket
      (ComputableInPolyTime.cons' hY (ComputableInPolyTime.cons' hAddr (ComputableInPolyTime.const []))))))
  have hTSecond := ComputableInPolyTime.cons' hQ (ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.cons' hH (ComputableInPolyTime.cons' hBucket
      (ComputableInPolyTime.cons' hRow (ComputableInPolyTime.const [])))))
  have hTerminal := hTFirst.prod
    (hTSecond.prod (ComputableInPolyTime.const (encOut := encList TileCellCodeEncoding) []))
  have hNonterminal := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_add' hQ (ComputableInPolyTime.const 1)) (ComputableInPolyTime.const k)
  exact (hNonterminal.ite' (hIsDirect.ite' hDirect hMatched) hTerminal).of_enc_eq fun p => by
    simp only [tileLocalCode, rawCellCode, Function.comp_apply, decide_eq_true_eq]

def tileNaturalLocal (k q : ℕ) (p : TileInput) (c : TileCellCode) : TileExpansionCode :=
  let B := tileNaturalPower p (tileGridDenominator q)
  let B' := tileNaturalPower p (tileGridDenominator (q + 1))
  let r := tileNaturalPower p (tileCapDenominator k q)
  let S := tileNaturalRound k q p
  tileLocalCode k q B B' r (tileRawHistories p q S) (tilePublicCell p q S c)

theorem tileNaturalLocal_polyTime (k q : ℕ) :
    ComputableInPolyTime (fun p : TileInput × TileCellCode => tileNaturalLocal k q p.1 p.2)
      (encProd TileNaturalInputEncoding TileCellCodeEncoding) TileExpansionCodeEncoding := by
  let hP := ComputableInPolyTime.fst TileNaturalInputEncoding TileCellCodeEncoding
  let hC := ComputableInPolyTime.snd TileNaturalInputEncoding TileCellCodeEncoding
  let hQ := ComputableInPolyTime.const (encIn := encProd TileNaturalInputEncoding TileCellCodeEncoding)
    (encOut := encUnary) q
  have hB := (tileNaturalPower_polyTime (tileGridDenominator q)).comp hP
  have hB' := (tileNaturalPower_polyTime (tileGridDenominator (q + 1))).comp hP
  have hR := (tileNaturalPower_polyTime (tileCapDenominator k q)).comp hP
  have hS := (tileNaturalRound_polyTime k q).comp hP
  let hRound := hP.prod (hQ.prod hS)
  have hHist := tileRawHistories_polyTime.comp hRound
  have hCell := tilePublicCell_polyTime.comp (hRound.prod hC)
  exact (tileLocalCode_polyTime k).comp (hQ.prod (hB.prod (hB'.prod (hR.prod (hHist.prod hCell)))))

end Obfuscation.Bilinear

end
