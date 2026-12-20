module

public import Obfuscation.Lib.FE1.TerminalMonomialWords
import Obfuscation.Lib.Bilinear.PartitionStructure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time `findWithInput`,
`idxOfWithInput`, `optionMapWithInput`, and `listGetDWithInput`.
Checks raw grid and matching positions for the weighted factors, with an
empty option at an exceptional cell or at a row without a full group.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalGridQuery := (ℕ × ℕ) × List PublicHistory × ℕ × ℕ × PublicRow
abbrev TerminalGridQueryEncoding := encProd (encProd encUnary encUnary)
  (encProd (encList PublicHistoryEncoding) (encProd encUnary (encProd encUnary PublicRowEncoding)))

def terminalGridOrdinal (p : TerminalGridQuery) : Option ℕ :=
  let ((m, B), histories, h, b, row) := p
  let grids := (rawPublicGrids (rawGroupedHistories m B histories)).map rawGridCode
  (rawRowGroupAt B (histories.getD h (0, [])).2 row).map fun g =>
    terminalIndexOf grids [h, b, row.2, g.1]

theorem terminalGridOrdinal_polyTime :
    ComputableInPolyTime terminalGridOrdinal TerminalGridQueryEncoding (encSilentOption encUnary) := by
  let h := ComputableInPolyTime.id' (encIn := TerminalGridQueryEncoding)
  let hH := h.snd'.snd'.fst'
  let hB := h.fst'.snd'
  let hBucket := h.snd'.snd'.snd'.fst'
  let hRow := h.snd'.snd'.snd'.snd'
  let hHistory := h.snd'.fst'
  let hRows := (ComputableInPolyTime.listGetDWithInput hHistory hH (0, [])).snd'
  have hGroup := rawRowGroupAt_polyTime.comp (hB.prod (hRows.prod hRow))
  have hGrids := rawPublicGrids_polyTime.comp (rawGroupedHistories_polyTime.comp
    (h.fst'.fst'.prod (hB.prod hHistory)))
  have hCodes := (ComputableInPolyTime.map rawGridCode_polyTime).comp hGrids
  let hOld := ComputableInPolyTime.fst TerminalGridQueryEncoding PublicRowEncoding
  let hG := ComputableInPolyTime.snd TerminalGridQueryEncoding PublicRowEncoding
  have hKey := ComputableInPolyTime.cons' (hH.comp hOld) (ComputableInPolyTime.cons' (hBucket.comp hOld)
    (ComputableInPolyTime.cons' (hRow.snd'.comp hOld)
      (ComputableInPolyTime.cons' hG.fst' (ComputableInPolyTime.const []))))
  have hIdx : ComputableInPolyTime (fun p : TerminalGridQuery × (ℕ × ℕ) => terminalIndexOf
      ((rawPublicGrids (rawGroupedHistories p.1.1.1 p.1.1.2 p.1.2.1)).map rawGridCode)
      [p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.2, p.2.1])
      (encProd TerminalGridQueryEncoding PublicRowEncoding) encUnary :=
    ComputableInPolyTime.idxOfWithInput (hCodes.comp hOld) hKey
  exact ComputableInPolyTime.optionMapWithInput hGroup hIdx

theorem terminalGridOrdinal_eq {M m B : ℕ} (sh : Shape M) (a : Fin M → Fin m)
    (b : sh.Bucket) (row : sh.Row b.1) :
    terminalGridOrdinal ((m, B), publicHistories sh a, b.1.val, b.2.val, (row.val.val, (a row.val).val)) =
      (rowGroupAt sh a B b.1 row).map fun g => (gridOrder sh a B).findIdx (fun x => x.code ==
        Grid.code (⟨b, g.1⟩ : Grid sh a B)) := by
  unfold terminalGridOrdinal publicHistories
  dsimp only
  rw [getD_map_finRange _ b.1 _, rawRowGroupAt_eq, ← publicHistories, rawPublicGrids_eq, List.map_map,
    Option.map_map]
  cases hGroup : rowGroupAt sh a B b.1 row with
  | none => rfl
  | some g =>
    have hAddr : g.1.1 = a row.val := by
      unfold rowGroupAt at hGroup
      split at hGroup
      · dsimp only at hGroup
        split at hGroup
        · cases hGroup
          rfl
        · cases hGroup
      · cases hGroup
    simp only [Option.map_some, Function.comp_apply, terminalIndexOf_eq]
    congr 1
    unfold List.idxOf
    rw [List.findIdx_map]
    apply congrArg (fun pred => (gridOrder sh a B).findIdx pred)
    funext x
    simp only [Function.comp_apply, rawGridCode_eq]
    change (x.code == [b.1.val, b.2.val, (a row.val).val, g.1.2.val]) =
      (x.code == [b.1.val, b.2.val, g.1.1.val, g.1.2.val])
    rw [congrArg (fun i : Fin m => i.val) hAddr]

abbrev TerminalMatchingQuery := List (List PartitionCell) × PartitionCell
abbrev TerminalMatchingQueryEncoding := encProd (encList PartitionGridEncoding) PartitionCellEncoding

def terminalMatchingOrdinal (p : TerminalMatchingQuery) : Option ℕ :=
  (p.1.zipIdx.find? (fun e => e.1.contains p.2)).map Prod.snd

theorem terminalMatchingOrdinal_polyTime :
    ComputableInPolyTime terminalMatchingOrdinal TerminalMatchingQueryEncoding (encSilentOption encUnary) := by
  let input := TerminalMatchingQueryEncoding
  let entry := encProd PartitionGridEncoding encUnary
  let h := ComputableInPolyTime.id' (encIn := input)
  let hOld := ComputableInPolyTime.fst input entry
  let hE := ComputableInPolyTime.snd input entry
  have hIdx : ComputableInPolyTime (fun p : TerminalMatchingQuery × (List PartitionCell × ℕ) =>
      terminalIndexOf p.2.1 p.1.2) (encProd input entry) encUnary :=
    ComputableInPolyTime.idxOfWithInput hE.fst' hOld.snd'
  have hLen := (ComputableInPolyTime.length_list PartitionCellEncoding).comp hE.fst'
  have hSearch : ComputableInPolyTime (fun p : TerminalMatchingQuery × (List PartitionCell × ℕ) =>
      p.2.1.contains p.1.2) (encProd input entry) encBool := by
    refine (ComputableInPolyTime.unary_lt' hIdx hLen).of_enc_eq fun p => congrArg encBool ?_
    simp only [Function.comp_apply, terminalIndexOf_eq]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, List.contains_iff_mem, List.idxOf_lt_length_iff])
  have hFound := ComputableInPolyTime.findWithInput
    (test := fun (p : TerminalMatchingQuery) (entry : List PartitionCell × ℕ) => entry.1.contains p.2)
    ((ComputableInPolyTime.zipIdx PartitionGridEncoding).comp h.fst') hSearch
  exact ComputableInPolyTime.optionMapWithInput hFound (ComputableInPolyTime.snd input entry).snd'

theorem terminalMatchingOrdinal_eq {B r : ℕ} (cell : GridCell B) :
    terminalMatchingOrdinal ((partitionDescription (partition B r)).2, (cell.1.val, cell.2.val)) =
      ((partition B r).matchingAt cell).map
        (fun C => ((partition B r).matchingOrder.attach).findIdx (fun c => c.val == C.val)) := by
  let P := partition B r
  let pieces := P.matchingOrder
  let inside := fun C : Finset (GridCell B) => decide (cell ∈ C)
  unfold terminalMatchingOrdinal
  change (((pieces.map describeGridCells).zipIdx.find? (fun e => e.1.contains (cell.1.val, cell.2.val))).map Prod.snd) = _
  have hList : (pieces.map describeGridCells) =
      (List.finRange pieces.length).map fun i => describeGridCells (pieces.get i) := by
    rw [← List.ofFn_eq_map]
    change _ = List.ofFn (describeGridCells ∘ pieces.get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hList, zipIdx_map_finRange, List.find?_map, Option.map_map]
  have hTest : (fun e : List PartitionCell × ℕ => e.1.contains (cell.1.val, cell.2.val)) ∘
      (fun i : Fin pieces.length => (describeGridCells (pieces.get i), i.val)) = fun i => inside (pieces.get i) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, List.contains_iff_mem, decide_eq_true_eq, inside]
    exact describeGridCells_mem _ _
  rw [hTest]
  cases hFind : (List.finRange pieces.length).find? (fun i => inside (pieces.get i)) with
  | none =>
    have hP : P.matchingAt cell = none := by
      apply (P.matchingAt_eq_none_iff cell).2
      intro C hC hIn
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hC : C ∈ pieces)
      have hFail := (List.find?_eq_none.mp hFind) i (List.mem_finRange i)
      exact hFail (decide_eq_true (hi.symm ▸ hIn))
    rw [hP]
    rfl
  | some i =>
    have hInside : inside (pieces.get i) = true := List.find?_some (p := fun i : Fin pieces.length => inside (pieces.get i)) hFind
    have hIn : cell ∈ pieces.get i := of_decide_eq_true hInside
    let C : ↥P.matchings := ⟨pieces.get i, List.mem_toFinset.mpr (List.get_mem pieces i)⟩
    have hP : P.matchingAt cell = some C := partition_matchingAt_of_mem hIn
    rw [hP]
    simp only [Option.map_some, Function.comp_apply]
    congr 1
    change i.val = pieces.attach.findIdx (fun c => c.val == C.val)
    have hN := partition_matchingOrder_nodup B r
    have hMap : pieces.attach.findIdx (fun c => c.val == C.val) = pieces.findIdx (fun c => c == C.val) := by
      change pieces.attach.findIdx ((fun c : Finset (GridCell B) => c == C.val) ∘ Subtype.val) = _
      rw [← List.findIdx_map]
      have he : pieces.attach.map Subtype.val = pieces := by simpa only [List.map_id, id_eq] using
        (List.attach_map_val (l := pieces) (f := id))
      rw [he]
    rw [hMap]
    exact ((hN.idxOf_getElem i.val i.isLt) : pieces.idxOf (pieces.get i) = i.val).symm

end Obfuscation.FE1

end
