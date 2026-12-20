module

public import Obfuscation.Lib.Bilinear.RoundPublicRows
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
Outside Lean: Mathlib.Logic.Equiv.Fin.Basic (`finProdFinEquiv`),
Mathlib.Data.Finset.Sort (`Finset.listMap_orderEmbOfFin_finRange`, `Fin.sort_univ`),
and cslib-frontier polynomial-time composition (`mapWithInput`, `filterWithInput`,
`range`, `listGetDWithInput`, `optionMapWithInput`, `unary_div'`, `unary_mod'`).

Checks the raw split histories, the public order of their retained records and the
child shape encodings in lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev PublicSplitHistory := (ℕ × ℕ) × ℕ × List ℕ
abbrev PublicSplitHistoryEncoding := encProd PublicRowEncoding (encProd encUnary (encList encUnary))

def publicHistories {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m) : List PublicHistory :=
  (List.finRange sh.historyCount).map (publicHistory sh addr)

def rawSplitRows (B : ℕ) (rows : List PublicRow) (x : ℕ) : List ℕ :=
  (rows.filter fun row => ((rawRowGroupAt B rows row).map Prod.snd) == some x).map Prod.fst

theorem rawSplitRows_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (h : sh.History) (x : Fin B) :
    rawSplitRows B (publicHistory sh addr h).2 x.val = (splitRows sh addr B (h, x)).sort.map Fin.val := by
  let p (i : Fin M) : Prop :=
    ∃ hi : i ∈ sh.rows h, (rowGroupAt sh addr B h ⟨i, hi⟩).map Prod.snd = some x
  have (i : Fin M) : Decidable (p i) :=
    if hi : i ∈ sh.rows h then decidable_of_iff
      ((rowGroupAt sh addr B h ⟨i, hi⟩).map Prod.snd = some x)
      ⟨fun hs => ⟨hi, hs⟩, fun ⟨_, hs⟩ => hs⟩
    else isFalse fun hs => hi hs.1
  have hSplit : splitRows sh addr B (h, x) = (sh.rows h).filter p := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun hi => let ⟨hmem, hgroup⟩ := splitRows_mem hi; ⟨hmem, hmem, hgroup⟩,
      fun ⟨_, hi, hgroup⟩ => Finset.mem_image.mpr
        ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hgroup⟩, rfl⟩⟩
  rw [hSplit, sort_filter_eq, rawSplitRows, publicHistory, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro i hi
  have hmem : i ∈ sh.rows h := (Finset.mem_sort _).mp hi
  change ((rawRowGroupAt B (publicHistory sh addr h).2 (i.val, (addr i).val)).map Prod.snd ==
      some x.val) = decide (p i)
  rw [rawRowGroupAt_eq sh addr h ⟨i, hmem⟩]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  unfold p
  cases hGroup : rowGroupAt sh addr B h ⟨i, hmem⟩ with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro hBad
    obtain ⟨_, hBad⟩ := hBad
    rw [hGroup] at hBad
    contradiction
  | some g =>
    simp only [Option.map_some, Option.some.injEq, Fin.val_inj]
    exact ⟨fun hg => ⟨hmem, by rw [hGroup, Option.map_some, hg]⟩, fun ⟨_, hg⟩ => by
      rw [hGroup, Option.map_some, Option.some.injEq] at hg
      exact hg⟩

theorem rawSplitRows_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List PublicRow) × ℕ => rawSplitRows p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList PublicRowEncoding)) encUnary) (encList encUnary) := by
  let input := encProd (encProd encUnary (encList PublicRowEncoding)) encUnary
  let hPar := ComputableInPolyTime.fst input PublicRowEncoding
  let hRow := ComputableInPolyTime.snd input PublicRowEncoding
  have hLookup := rawRowGroupAt_polyTime.comp (hPar.fst'.fst'.prod (hPar.fst'.snd'.prod hRow))
  have hMapped := ComputableInPolyTime.optionMapWithInput
    (f := fun (_ : ((ℕ × List PublicRow) × ℕ) × PublicRow) (p : ℕ × ℕ) => p.2) hLookup
    (ComputableInPolyTime.snd (encProd input PublicRowEncoding) (encProd encUnary encUnary)).snd'
  have hX := (ComputableInPolyTime.optionSome encUnary).comp hPar.snd'
  have hTest : ComputableInPolyTime (fun p : ((ℕ × List PublicRow) × ℕ) × PublicRow =>
      ((rawRowGroupAt p.1.1.1 p.1.1.2 p.2).map Prod.snd) == some p.1.2)
      (encProd input PublicRowEncoding) encBool := by
    have hEq := ComputableInPolyTime.decide_eq' hMapped hX
    exact hEq.of_enc_eq fun p => by simp only [Function.comp_apply, Bool.beq_eq_decide_eq]
  have hSelected := ComputableInPolyTime.filterWithInput (test := fun p row =>
      ((rawRowGroupAt p.1.1 p.1.2 row).map Prod.snd) == some p.2)
    (ComputableInPolyTime.fst (encProd encUnary (encList PublicRowEncoding)) encUnary).snd' hTest
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encUnary encUnary)).comp hSelected

def rawSplitHistories (B : ℕ) (counts : List ℕ) (histories : List PublicHistory) :
    List PublicSplitHistory :=
  (List.range (histories.length * B)).map fun i =>
    let h := i / B
    let x := i % B
    let history := histories.getD h (0, [])
    ((h, x), history.1 * counts.getD x 0, rawSplitRows B history.2 x)

def rawReducedHistories (B : ℕ) (counts : List ℕ) (histories : List PublicHistory) :
    List PublicSplitHistory :=
  (rawSplitHistories B counts histories).filter fun h => h.2.1 != 0 && !h.2.2.isEmpty

def rawShapeCode (histories : List PublicSplitHistory) : List (List ℕ) :=
  histories.map fun h => h.2.1 :: h.2.2

private abbrev SplitInputEncoding :=
  encProd encUnary (encProd (encList encUnary) (encList PublicHistoryEncoding))

private theorem rawSplitHistories_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List PublicHistory =>
      rawSplitHistories p.1 p.2.1 p.2.2) SplitInputEncoding (encList PublicSplitHistoryEncoding) := by
  let hB := ComputableInPolyTime.fst encUnary (encProd (encList encUnary) (encList PublicHistoryEncoding))
  let hHistories := (ComputableInPolyTime.snd encUnary
    (encProd (encList encUnary) (encList PublicHistoryEncoding))).snd'
  have hTotal := ComputableInPolyTime.unary_mul'
    ((ComputableInPolyTime.length_list PublicHistoryEncoding).comp hHistories) hB
  let hInput := ComputableInPolyTime.fst SplitInputEncoding encUnary
  let hIndex := ComputableInPolyTime.snd SplitInputEncoding encUnary
  have hParent := ComputableInPolyTime.unary_div' hIndex hInput.fst'
  have hPlace := ComputableInPolyTime.unary_mod' hIndex hInput.fst'
  have hRecord := ComputableInPolyTime.listGetDWithInput hInput.snd'.snd' hParent (0, [])
  have hSegments := ComputableInPolyTime.listGetDWithInput hInput.snd'.fst' hPlace 0
  have hBuckets := ComputableInPolyTime.unary_mul' hRecord.fst' hSegments
  have hRows := rawSplitRows_polyTime.comp ((hInput.fst'.prod hRecord.snd').prod hPlace)
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × List ℕ × List PublicHistory) i =>
      let h := i / p.1
      let x := i % p.1
      let r := p.2.2.getD h (0, [])
      ((h, x), r.1 * p.2.1.getD x 0, rawSplitRows p.1 r.2 x))
    (ComputableInPolyTime.range.comp hTotal) ((hParent.prod hPlace).prod (hBuckets.prod hRows))

theorem rawReducedHistories_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List PublicHistory =>
      rawReducedHistories p.1 p.2.1 p.2.2) (encProd encUnary
        (encProd (encList encUnary) (encList PublicHistoryEncoding))) (encList PublicSplitHistoryEncoding) := by
  let hR := ComputableInPolyTime.snd PublicRowEncoding (encProd encUnary (encList encUnary))
  have hBuckets := (ComputableInPolyTime.decide_eq' hR.fst' (ComputableInPolyTime.const 0))
  have hEmpty := (ComputableInPolyTime.listIsEmpty' encUnary).comp hR.snd'
  have hBoth := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_not.comp hBuckets).prod (ComputableInPolyTime.bool_not.comp hEmpty))
  exact (ComputableInPolyTime.filter (encA := PublicSplitHistoryEncoding) hBoth).comp rawSplitHistories_polyTime

theorem rawShapeCode_polyTime :
    ComputableInPolyTime rawShapeCode (encList PublicSplitHistoryEncoding) (encList (encList encUnary)) := by
  let hR := ComputableInPolyTime.snd PublicRowEncoding (encProd encUnary (encList encUnary))
  exact ComputableInPolyTime.map (ComputableInPolyTime.cons' hR.fst' hR.snd')

def publicSplitHistory {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (buckets : sh.History × Fin B → ℕ)
    (h : (splitShape sh addr B buckets).reduce.History) : PublicSplitHistory :=
  let raw := splitShape sh addr B buckets
  let t : sh.History × Fin B := finProdFinEquiv.symm (raw.liveHistory h)
  ((t.1.val, t.2.val), raw.reduce.buckets h, (raw.reduce.rows h).sort.map Fin.val)

theorem rawReducedHistories_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (counts : List ℕ) (bucketCount : Fin B → ℕ) (hCount : ∀ x : Fin B, counts.getD x.val 0 = bucketCount x) :
    rawReducedHistories B counts (publicHistories sh addr) =
      let buckets := fun (p : sh.History × Fin B) => sh.buckets p.1 * bucketCount p.2
      ((List.finRange (splitShape sh addr B buckets).reduce.historyCount).map
        (publicSplitHistory sh addr buckets)) := by
  let raw := splitShape sh addr B fun p => sh.buckets p.1 * bucketCount p.2
  let describe (h : raw.History) : PublicSplitHistory :=
    let t : sh.History × Fin B := finProdFinEquiv.symm h
    ((t.1.val, t.2.val), raw.buckets h, (raw.rows h).sort.map Fin.val)
  have hRaw : rawSplitHistories B counts (publicHistories sh addr) =
      (List.finRange raw.historyCount).map describe := by
    unfold rawSplitHistories
    have hLen : (publicHistories sh addr).length = sh.historyCount := by simp [publicHistories]
    rw [hLen, range_eq_finRange (sh.historyCount * B), List.map_map]
    apply List.map_congr_left
    intro i _
    let q : sh.History × Fin B := finProdFinEquiv.symm i
    have hParent : i.val / B = q.1.val := rfl
    have hPlace : i.val % B = q.2.val := rfl
    have hGet : (publicHistories sh addr).getD q.1.val (0, []) = publicHistory sh addr q.1 := by
      unfold publicHistories
      have hi : q.1.val < ((List.finRange sh.historyCount).map (publicHistory sh addr)).length := by
        simpa only [List.length_map, List.length_finRange] using q.1.isLt
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_finRange]
      congr 1
    change ((i.val / B, i.val % B),
      ((publicHistories sh addr).getD (i.val / B) (0, [])).1 * counts.getD (i.val % B) 0,
      rawSplitRows B ((publicHistories sh addr).getD (i.val / B) (0, [])).2 (i.val % B)) =
        describe (show raw.History from i)
    rw [hParent, hPlace, hGet, hCount, rawSplitRows_eq]
    rfl
  unfold rawReducedHistories
  rw [hRaw, List.filter_map]
  change ((List.finRange raw.historyCount).filter _).map describe = _
  have hPredicate : (fun h : PublicSplitHistory => h.2.1 != 0 && !h.2.2.isEmpty) ∘ describe =
      (fun h : raw.History => decide (0 < (raw.rows h).card ∧ 0 < raw.buckets h)) := by
    funext h
    apply Bool.eq_iff_iff.mpr
    have hRows : (raw.rows h).sort ≠ [] ↔ (raw.rows h).Nonempty := by
      rw [← List.length_pos_iff, Finset.length_sort, Finset.card_pos]
    simp [Function.comp_apply, describe, Nat.pos_iff_ne_zero, and_comm, hRows]
  rw [hPredicate]
  have hOrder : (List.finRange raw.reduce.historyCount).map raw.liveHistory =
      (List.finRange raw.historyCount).filter
        (fun h => decide (0 < (raw.rows h).card ∧ 0 < raw.buckets h)) := by
    change (List.finRange raw.liveHistories.card).map (raw.liveHistories.orderEmbOfFin rfl) = _
    rw [Finset.listMap_orderEmbOfFin_finRange, Shape.liveHistories, sort_filter_eq, Fin.sort_univ]
  rw [← hOrder]
  exact List.map_map.trans rfl

theorem rawShapeCode_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (counts : List ℕ) (bucketCount : Fin B → ℕ) (hCount : ∀ x : Fin B, counts.getD x.val 0 = bucketCount x) :
    rawShapeCode (rawReducedHistories B counts (publicHistories sh addr)) =
      (splitShape sh addr B (fun p => sh.buckets p.1 * bucketCount p.2)).reduce.code := by
  rw [rawReducedHistories_eq sh addr counts bucketCount hCount]
  simp only [rawShapeCode, Shape.code, List.map_map]
  rfl

end Obfuscation.Bilinear

end
