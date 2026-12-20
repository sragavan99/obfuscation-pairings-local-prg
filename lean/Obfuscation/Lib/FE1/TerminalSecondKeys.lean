module

public import Obfuscation.Lib.FE1.TerminalRawHistories
public import Obfuscation.Defs.FE1.DescentReadout
public import Obfuscation.Lib.Bilinear.RoundPublicTargetPrograms
import Obfuscation.Lib.Bilinear.PartitionProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time `mapWithInput`,
`flatMapWithInput`, `cons'`, `listAppend'`, `ite_decide`, and unary arithmetic,
along with Lean's list congruence rules.
Checks that the second-list keys of a live forest member are computed in
polynomial time and have the frozen direct, omitted and terminal order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalKey := List ℕ
abbrev TerminalKeyEncoding := encList encUnary
abbrev TerminalSecondKeyInput := (ℕ × ℕ × ℕ × ℕ × ℕ) × List PublicHistory
abbrev TerminalSecondKeyInputEncoding := encProd
  (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
  (encList PublicHistoryEncoding)

def rawPrivateKey (member B : ℕ) (g : PublicGrid) (matching : List PartitionCell) : TerminalKey :=
  [member, 2] ++ rawGridCode g ++ matching.flatMap (fun c => let d := boundedGridCell B c; [d.1, d.2])

theorem rawPrivateKey_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × PublicGrid) × List PartitionCell => rawPrivateKey p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd encUnary PublicGridEncoding)) (encList PartitionCellEncoding)) TerminalKeyEncoding := by
  let input := encProd (encProd encUnary (encProd encUnary PublicGridEncoding)) (encList PartitionCellEncoding)
  let hP := ComputableInPolyTime.id' (encIn := input)
  let hOld := ComputableInPolyTime.fst input PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd input PartitionCellEncoding
  have hBound := boundedGridCell_polyTime.comp (hOld.fst'.snd'.fst'.prod hCell)
  have hPair : ComputableInPolyTime (fun p : ((ℕ × ℕ × PublicGrid) × List PartitionCell) × PartitionCell =>
      let d := boundedGridCell p.1.1.2.1 p.2; [d.1, d.2]) (encProd input PartitionCellEncoding) TerminalKeyEncoding :=
    ComputableInPolyTime.cons' hBound.fst'
      (ComputableInPolyTime.cons' hBound.snd' (ComputableInPolyTime.const []))
  have hMatch := ComputableInPolyTime.flatMapWithInput
    (f := fun p (c : PartitionCell) => let d := boundedGridCell p.1.2.1 c; [d.1, d.2]) hP.snd' hPair
  have hGrid := rawGridCode_polyTime.comp hP.fst'.snd'.snd'
  exact ComputableInPolyTime.cons' hP.fst'.fst'
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.listAppend' hGrid hMatch))

def rawTerminalKey (member : ℕ) (c : PublicCellDatum) : TerminalKey :=
  [member, 0, c.1.1, c.1.2, c.2.2.1.1]

def terminalSecondKeys (levels : ℕ) (p : TerminalSecondKeyInput) : List TerminalKey :=
  let (member, round, m, B, r) := p.1
  [member, 0] :: if round + 1 < levels then
    let parts := partitionProgram (B, r)
    let direct := (rawDirectData B parts.1 p.2).map fun cell => [member, 1] ++ cell
    let grids := rawPublicGrids (rawGroupedHistories m B p.2)
    direct ++ grids.flatMap (fun g => parts.2.map (rawPrivateKey member B g))
  else (rawRoundCells 1 p.2).map (rawTerminalKey member)

theorem terminalSecondKeys_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalSecondKeys levels) TerminalSecondKeyInputEncoding (encList TerminalKeyEncoding) := by
  let input := TerminalSecondKeyInputEncoding
  let hP := ComputableInPolyTime.id' (encIn := input)
  let hMember := hP.fst'.fst'
  let hRound := hP.fst'.snd'.fst'
  let hM := hP.fst'.snd'.snd'.fst'
  let hB := hP.fst'.snd'.snd'.snd'.fst'
  let hR := hP.fst'.snd'.snd'.snd'.snd'
  have hParts := partitionProgram_polyTime.comp (hB.prod hR)
  have hDirectCells := rawDirectData_polyTime.comp ((hB.prod hParts.fst').prod hP.snd')
  let hDirEnv := ComputableInPolyTime.fst input TerminalKeyEncoding
  let hCell := ComputableInPolyTime.snd input TerminalKeyEncoding
  have hDirect := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalSecondKeyInput) cell => [p.1.1, 1] ++ cell) hDirectCells
    (ComputableInPolyTime.cons' (hMember.comp hDirEnv)
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1) hCell))
  have hHist := rawGroupedHistories_polyTime.comp (hM.prod (hB.prod hP.snd'))
  have hGrids := rawPublicGrids_polyTime.comp hHist
  let env := encProd input PublicGridEncoding
  let hGridEnv := ComputableInPolyTime.fst env (encList PartitionCellEncoding)
  let hMatch := ComputableInPolyTime.snd env (encList PartitionCellEncoding)
  let hGrid := ComputableInPolyTime.snd input PublicGridEncoding
  let hOld := ComputableInPolyTime.fst input PublicGridEncoding
  have hGridKeys := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalSecondKeyInput × PublicGrid) C => rawPrivateKey p.1.1.1 p.1.1.2.2.2.1 p.2 C)
    (hParts.snd'.comp hOld) (rawPrivateKey_polyTime.comp
      (((hMember.comp hGridEnv.fst').prod ((hB.comp hGridEnv.fst').prod hGridEnv.snd')).prod hMatch))
  have hPrivate := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TerminalSecondKeyInput) g =>
      (partitionProgram (p.1.2.2.2.1, p.1.2.2.2.2)).2.map (rawPrivateKey p.1.1 p.1.2.2.2.1 g))
    hGrids hGridKeys
  have hLastCells := rawRoundCells_polyTime.comp ((ComputableInPolyTime.const 1).prod hP.snd')
  let hLastEnv := ComputableInPolyTime.fst input PublicCellDatumEncoding
  let hLastCell := ComputableInPolyTime.snd input PublicCellDatumEncoding
  have hLastKey := ComputableInPolyTime.cons' (hMember.comp hLastEnv)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.cons' hLastCell.fst'.fst'
        (ComputableInPolyTime.cons' hLastCell.fst'.snd'
          (ComputableInPolyTime.cons' hLastCell.snd'.snd'.fst'.fst' (ComputableInPolyTime.const [])))))
  have hLast := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalSecondKeyInput) c => rawTerminalKey p.1.1 c) hLastCells hLastKey
  have hStep := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_add' hRound (ComputableInPolyTime.const 1)) (ComputableInPolyTime.const levels)
  have hConst := ComputableInPolyTime.cons' hMember (ComputableInPolyTime.const [0])
  exact ComputableInPolyTime.cons' hConst
    (ComputableInPolyTime.ite_decide hStep (ComputableInPolyTime.listAppend' hDirect hPrivate) hLast)

theorem rawPrivateKey_eq {M m k : ℕ} {L : RealisationLayout k M} {i : Fin L.count}
    {addr : Fin M → Fin m} (g : Grid (L.shape i) addr (L.width i))
    (matching : Finset (GridCell (L.width i))) :
    rawPrivateKey i.val (L.width i) (publicGrid g) (describeGridCells matching) = L.sumKey i g matching := by
  simp only [rawPrivateKey, RealisationLayout.sumKey, rawGridCode_eq, describeGridCells,
    List.flatMap_map, List.append_assoc]
  congr 1
  apply congrArg (List.append g.code)
  exact List.flatMap_congr fun c _ => by rw [boundedGridCell_eq c]

def terminalSecondKeyInput {k M m : ℕ} (L : RealisationLayout k M) (s : Schedule k)
    (a : Fin L.count → Addresses k M m) (i : Fin L.count) : TerminalSecondKeyInput :=
  let round := L.round i
  let cap := if h : round.val + 1 < k then s.r M (RealisationLayout.asStep round h) else 0
  ((i.val, round.val, m, L.width i, cap), publicHistories (L.shape i) (a i round))

private theorem rawTerminalKeys_eq {k M m : ℕ} (L : RealisationLayout k M) (i : Fin L.count)
    (addr : Fin M → Fin m) :
    (rawRoundCells 1 (publicHistories (L.shape i) addr)).map (rawTerminalKey i.val) =
      (L.shape i).rowBuckets.map (fun p => L.multiplierKey i p.1 p.2) := by
  rw [rawRoundCells_eq, List.map_map, Shape.cells, Shape.rowBuckets, List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro h _
  rw [List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  rw [List.map_flatMap, List.map_map]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, ← List.map_eq_flatMap]
  rfl

theorem terminalSecondKeys_eq {k M m : ℕ} (L : RealisationLayout k M) (s : Schedule k)
    (a : Fin L.count → Addresses k M m) :
    (List.finRange L.count).flatMap (fun i => terminalSecondKeys k (terminalSecondKeyInput L s a i)) =
      (L.secondRecipes s a).map Prod.fst := by
  rw [RealisationLayout.secondRecipes, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  unfold terminalSecondKeys terminalSecondKeyInput
  dsimp only
  rw [List.map_cons]
  congr 1
  by_cases h : (L.round i).val + 1 < k
  · rw [ite_eq_left h, dite_eq_left h, dite_eq_left h, partitionProgram_eq]
    let ν := RealisationLayout.asStep (L.round i) h
    let addr := a i ν.round
    let P := partition (L.width i) (s.r M ν)
    change (rawDirectData (L.width i) (partitionDescription P).1 (publicHistories (L.shape i) addr)).map _ ++
      (rawPublicGrids (rawGroupedHistories m (L.width i) (publicHistories (L.shape i) addr))).flatMap _ = _
    rw [rawDirectData_eq, rawPublicGrids_eq, List.map_append, List.map_map, List.flatMap_map, List.map_flatMap]
    congr 1
    · rw [List.map_map]; rfl
    · apply List.flatMap_congr
      intro g _
      change ((P.matchingOrder.map describeGridCells).map _) = _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro matching _
      exact rawPrivateKey_eq g matching
  · rw [ite_eq_right h, dite_eq_right h, List.map_map]
    exact rawTerminalKeys_eq L i (a i (L.round i))

end Obfuscation.FE1

end
