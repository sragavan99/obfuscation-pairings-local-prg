module

public import Obfuscation.Lib.Bilinear.RoundPublicShapes
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's polynomial-time list composition (`zipIdx`, `range`,
`mapWithInput`, `flatMapWithInput`, `listAppend'`, `cons'`), the Lean list ordering
lemmas (`List.getElem_zipIdx`, `List.flatMap_congr`).

Checks the public group and grid order and their position codes in lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev PublicGroupedHistory := ℕ × ℕ × List PublicGroup
abbrev PublicGroupedHistoryEncoding := encProd encUnary (encProd encUnary (encList PublicGroupEncoding))

theorem zipIdx_map_finRange {A : Type} {n : ℕ} (f : Fin n → A) :
    ((List.finRange n).map f).zipIdx = (List.finRange n).map fun i => (f i, i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Nat.zero_add]
    rfl

def rawGroupedHistories (m B : ℕ) (histories : List PublicHistory) : List PublicGroupedHistory :=
  histories.zipIdx.map fun (hist, i) => (i, hist.1, rawGroupOrder m B hist.2)

theorem rawGroupedHistories_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) :
    rawGroupedHistories m B (publicHistories sh addr) =
      (List.finRange sh.historyCount).map fun h =>
        (h.val, sh.buckets h, (rowGroupOrder sh addr B h).map publicGroup) := by
  rw [rawGroupedHistories, publicHistories, zipIdx_map_finRange, List.map_map]
  apply List.map_congr_left
  intro h _
  change (h.val, sh.buckets h, rawGroupOrder m B (publicHistory sh addr h).2) = _
  rw [rawGroupOrder_eq]

theorem rawGroupedHistories_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List PublicHistory =>
      rawGroupedHistories p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary (encList PublicHistoryEncoding)))
      (encList PublicGroupedHistoryEncoding) := by
  let hRows := (ComputableInPolyTime.snd encUnary
    (encProd encUnary (encList PublicHistoryEncoding))).snd'
  let hInput := ComputableInPolyTime.fst
    (encProd encUnary (encProd encUnary (encList PublicHistoryEncoding)))
      (encProd PublicHistoryEncoding encUnary)
  let hHist := ComputableInPolyTime.snd
    (encProd encUnary (encProd encUnary (encList PublicHistoryEncoding)))
      (encProd PublicHistoryEncoding encUnary)
  have hGroups := rawGroupOrder_polyTime.comp
    (hInput.fst'.prod (hInput.snd'.fst'.prod hHist.fst'.snd'))
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ × List PublicHistory) h => (h.2, h.1.1, rawGroupOrder p.1 p.2.1 h.1.2))
    ((ComputableInPolyTime.zipIdx PublicHistoryEncoding).comp hRows)
    (hHist.snd'.prod (hHist.fst'.fst'.prod hGroups))

def publicGrid {M m B : ℕ} {sh : Shape M} {addr : Fin M → Fin m} (g : Grid sh addr B) : PublicGrid :=
  ((g.bucket.1.val, g.bucket.2.val), publicGroup g.group)

def rawPublicGrids (grouped : List PublicGroupedHistory) : List PublicGrid :=
  grouped.flatMap fun h =>
    (List.range h.2.1).flatMap fun b => h.2.2.map fun g => ((h.1, b), g)

theorem rawPublicGrids_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) :
    rawPublicGrids (rawGroupedHistories m B (publicHistories sh addr)) =
      (gridOrder sh addr B).map publicGrid := by
  rw [rawPublicGrids, rawGroupedHistories_eq, List.flatMap_map, gridOrder, List.map_flatMap]
  apply List.flatMap_congr
  intro h _
  rw [range_eq_finRange (sh.buckets h), List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  simp only [List.map_map, publicGrid, Function.comp_def, Grid.bucket, Grid.group]

theorem rawPublicGrids_polyTime :
    ComputableInPolyTime rawPublicGrids (encList PublicGroupedHistoryEncoding) (encList PublicGridEncoding) := by
  let hHist := ComputableInPolyTime.fst PublicGroupedHistoryEncoding encUnary
  let hBucket := ComputableInPolyTime.snd PublicGroupedHistoryEncoding encUnary
  let hInput := ComputableInPolyTime.fst (encProd PublicGroupedHistoryEncoding encUnary) PublicGroupEncoding
  let hGroup := ComputableInPolyTime.snd (encProd PublicGroupedHistoryEncoding encUnary) PublicGroupEncoding
  have hBucketGrids := ComputableInPolyTime.mapWithInput
    (f := fun (p : PublicGroupedHistory × ℕ) g => ((p.1.1, p.2), g))
    hHist.snd'.snd' ((hInput.fst'.fst'.prod hInput.snd').prod hGroup)
  have hHistoryGrids := ComputableInPolyTime.flatMapWithInput
    (f := fun (h : PublicGroupedHistory) b => h.2.2.map fun g => ((h.1, b), g))
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.id' (encIn := PublicGroupedHistoryEncoding)).snd'.fst'))
    hBucketGrids
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : List PublicGroupedHistory) h =>
      (List.range h.2.1).flatMap fun b => h.2.2.map fun g => ((h.1, b), g))
    ComputableInPolyTime.id' (hHistoryGrids.comp (ComputableInPolyTime.snd _ _))

def rawGroupData (grouped : List PublicGroupedHistory) : List (List ℕ) :=
  grouped.flatMap fun h => h.2.2.map fun g => h.1 :: g.1 :: g.2.1 :: g.2.2

theorem rawGroupData_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m) :
    rawGroupData (rawGroupedHistories m B (publicHistories sh addr)) =
      (List.finRange sh.historyCount).flatMap fun h =>
        (rowGroupOrder sh addr B h).map fun g =>
          [h.val, g.address.val, g.2.val] ++ (List.finRange B).map fun x => (g.row x).val.val := by
  simp only [rawGroupData, rawGroupedHistories_eq, List.flatMap_map, List.map_map]
  rfl

theorem rawGroupData_polyTime :
    ComputableInPolyTime rawGroupData (encList PublicGroupedHistoryEncoding) (encList (encList encUnary)) := by
  let hHist := ComputableInPolyTime.fst PublicGroupedHistoryEncoding PublicGroupEncoding
  let hGroup := ComputableInPolyTime.snd PublicGroupedHistoryEncoding PublicGroupEncoding
  have hCode := ComputableInPolyTime.cons' hHist.fst'
    (ComputableInPolyTime.cons' hGroup.fst' (ComputableInPolyTime.cons' hGroup.snd'.fst' hGroup.snd'.snd'))
  have hHistoryData := ComputableInPolyTime.mapWithInput
    (f := fun (h : PublicGroupedHistory) g => h.1 :: g.1 :: g.2.1 :: g.2.2)
    (ComputableInPolyTime.id' (encIn := PublicGroupedHistoryEncoding)).snd'.snd' hCode
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : List PublicGroupedHistory) h => h.2.2.map fun g => h.1 :: g.1 :: g.2.1 :: g.2.2)
    ComputableInPolyTime.id' (hHistoryData.comp (ComputableInPolyTime.snd _ _))

def rawGridCode (g : PublicGrid) : List ℕ :=
  [g.1.1, g.1.2, g.2.1, g.2.2.1]

theorem rawGridCode_eq {M m B : ℕ} {sh : Shape M} {addr : Fin M → Fin m} (g : Grid sh addr B) :
    rawGridCode (publicGrid g) = g.code := rfl

theorem rawGridCode_polyTime : ComputableInPolyTime rawGridCode PublicGridEncoding (encList encUnary) := by
  let hG := ComputableInPolyTime.id' (encIn := PublicGridEncoding)
  exact ComputableInPolyTime.cons' hG.fst'.fst' (ComputableInPolyTime.cons' hG.fst'.snd'
    (ComputableInPolyTime.cons' hG.snd'.fst'
      (ComputableInPolyTime.cons' hG.snd'.snd'.fst' (ComputableInPolyTime.const []))))

end Obfuscation.Bilinear

end
