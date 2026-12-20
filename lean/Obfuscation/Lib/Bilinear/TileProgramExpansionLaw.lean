module

public import Obfuscation.Lib.Bilinear.TileProgramExpansion
import Obfuscation.Lib.Bilinear.CrossListFacts
import Obfuscation.Lib.Bilinear.LayerPositions
import Obfuscation.Lib.Bilinear.RecipeKeys
import Obfuscation.Lib.FE1.DescentCoefficientLaw
import Mathlib.Data.List.GetD

/-!
Outside Lean: Lean's option and list monad equations (`List.mapM_cons`,
`List.map_map`, `List.flatMap_map`, `List.mem_erase`), and Mathlib's
`Finset.mem_filter`, `Finset.mem_erase` and finite ordinal equalities.

Checks exact agreement of the recursive tile local program with
`RealisationLayout.localExpansion` and locates every emitted child in the
next state's layout.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private theorem tileBoundedDescribe {B : ℕ} (C : Finset (GridCell B)) :
    (describeGridCells C).map (boundedGridCell B) = describeGridCells C := by
  unfold describeGridCells
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  exact boundedGridCell_eq t

theorem tileMatchedExpansion_eq {M m B B' r : ℕ} (sh : Shape M) (a : Fin M → Fin m)
    (q : ℕ) (g : Grid sh a B) (c : GridCell B) (C : ↥(partition B r).matchings) (hc : c ∈ C.val) :
    let P := partition B r
    let parts := partitionDescription P
    let children := rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh a)
    let terms := (gridCellOrder B).filter fun t => decide (t ∈ C.val.erase c)
    tileMatchedExpansion B B' parts children q (publicGrid g) (c.1.val, c.2.val) =
      ([q, 1, g.bucket.1.val, g.bucket.2.val, c.2.val, g.group.address.val],
        [q, 2] ++ g.code ++ ((gridCellOrder B).filter fun t => decide (t ∈ C.val)).flatMap
          (fun t => [t.1.val, t.2.val]),
        terms.map (fun t =>
          rawCrossTarget B B' parts children (publicGrid g) (c.1.val, c.2.val) (t.1.val, t.2.val))) := by
  dsimp only [tileMatchedExpansion]
  rw [tileFindMatching_eq c C hc, tileBoundedDescribe, boundedGridCell_eq c, describeGridCells_erase,
    rawGridCode_eq]
  congr 2
  · rw [describeGridCells, List.flatMap_map]
    rfl
  · unfold describeGridCells
    rw [List.map_map]
    apply List.map_congr_left
    intro t _
    rw [Function.comp_apply, boundedGridCell_eq]

private theorem tileMapM_code {A B C : Type} (sources : List A) (f : A → Option B)
    (d : A → C) (code : B → C) (p : B → Prop)
    (hf : ∀ t ∈ sources, ∃ b, f t = some b ∧ d t = code b ∧ p b) :
    ∃ bs, sources.mapM f = some bs ∧ sources.map d = bs.map code ∧ ∀ b ∈ bs, p b := by
  induction sources with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨b, hb, hCode, hP⟩ := hf t List.mem_cons_self
    obtain ⟨bs, hbs, hCodes, hPs⟩ := ih (fun a ha => hf a (List.mem_cons_of_mem t ha))
    refine ⟨b :: bs, ?_, ?_, ?_⟩
    · simp only [List.mapM_cons, hb, hbs, Option.pure_def]
      rfl
    · rw [List.map_cons, List.map_cons, hCode, hCodes]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hP
      · exact hPs z hz

theorem tileLocalCode_step_eq {k M m : ℕ} (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (a : Addresses k M m) (v : Step k) :
    let L := tileLayout s hk hM a
    let i : Fin L.count := v.round
    let sh := L.shape i
    let B := L.width i
    let B' := s.B M v.next
    ∀ c : sh.Cell B,
      ∃ e : L.Expansion, L.localExpansion s a i c = some e ∧
        tileLocalCode k i.val B B' (s.r M v) (publicHistories sh (a v.round))
          (publicCellDatum sh (a v.round) c) =
            (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
        ∀ w ∈ e.subtractions, w.1.val = i.val + 1 := by
  let L := tileLayout s hk hM a
  let i : Fin L.count := v.round
  let sh := L.shape i
  let B := L.width i
  let B' := s.B M v.next
  let r := s.r M v
  let P := partition B r
  let parts := partitionDescription P
  let j : Fin L.count := v.next
  have hv : i.val + 1 < k := v.next.isLt
  have hStep : RealisationLayout.asStep (L.round i) hv = v := by cases v; rfl
  have hSub : L.subtraction i = some j := by
    change (if h : i.val + 1 < k then some (⟨i.val + 1, h⟩ : Fin L.count) else none) = _
    rw [dite_eq_left hv]
    rfl
  dsimp only
  intro c
  change ∃ e : L.Expansion, L.localExpansion s a i c = some e ∧
    tileLocalCode k i.val B B' r (publicHistories sh (a v.round)) (publicCellDatum sh (a v.round) c) =
      (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
    ∀ w ∈ e.subtractions, w.1.val = i.val + 1
  have hAdvance : (L.round i).val + 1 < k := hv
  unfold RealisationLayout.localExpansion tileLocalCode
  rw [dite_eq_left hAdvance, ite_eq_left hv]
  dsimp only
  rw [hStep, partitionProgram_eq, rawIsDirect_eq]
  change ∃ e : L.Expansion,
    (if isDirectCell sh (a v.round) P c then some ⟨L.constantKey i, L.directKey i c, [], r⟩
      else do
        let (g, p, C) ← matchingAtCell sh (a v.round) P c
        let crossTerms := (gridCellOrder B).filter fun q => decide (q ∈ C.val.erase p)
        let children ← crossTerms.mapM fun q => do
          let target ← crossCellUsing sh (a v.round) P B' g p q
          let j ← L.subtraction i
          let z ← ((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code)
          return (⟨j, z⟩ : L.Cell)
        return ⟨L.tableKey i g.bucket p.2 g.group.address, L.sumKey i g C.val, children, r⟩) = some e ∧
    (if isDirectCell sh (a v.round) P c then ([i.val, 0], i.val :: 1 :: rawCellCode (publicCellDatum sh (a v.round) c), [])
      else tileMatchedExpansion B B' parts
        (rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh (a v.round)))
        i.val (tilePublicGrid B (publicCellDatum sh (a v.round) c)).1
          (tilePublicGrid B (publicCellDatum sh (a v.round) c)).2) =
      (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
    ∀ w ∈ e.subtractions, w.1.val = i.val + 1
  cases hDirect : isDirectCell sh (a v.round) P c with
  | true =>
    simp only [ite_true]
    exact ⟨⟨L.constantKey i, L.directKey i c, [], r⟩, rfl, rfl, by simp⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have cover (x : GridCell B) (hx : x ∉ P.exceptional) : ∃ C ∈ P.matchings, x ∈ C := by
      obtain ⟨C, hC, _⟩ := partition_matching_unique hx
      exact ⟨C.val, C.property, hC⟩
    obtain ⟨g, t, C, ht, hc, hMatch⟩ := matchingAtCell_of_not_direct P cover c hDirect
    rw [hMatch, hc, tilePublicGrid_eq]
    dsimp only
    rw [tileMatchedExpansion_eq sh (a v.round) i.val g t C ht]
    let childHist := rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh (a v.round))
    let terms := (gridCellOrder B).filter fun q => decide (q ∈ C.val.erase t)
    let f (q : GridCell B) : Option L.Cell := do
      let target ← crossCellUsing sh (a v.round) P B' g t q
      let l ← L.subtraction i
      let z ← ((L.shape l).cells (L.width l)).find? (fun z => z.code == target.code)
      return ⟨l, z⟩
    let d (q : GridCell B) := rawCrossTarget B B' parts childHist (publicGrid g)
      (t.1.val, t.2.val) (q.1.val, q.2.val)
    have step (q : GridCell B) (hq : q ∈ terms) :
        ∃ w, f q = some w ∧ d q = w.2.code ∧ w.1.val = i.val + 1 := by
      have hErase : q ∈ C.val.erase t := of_decide_eq_true (List.mem_filter.mp hq).2
      obtain ⟨hDiff, hC⟩ := Finset.mem_erase.mp hErase
      have hTerm : (t, q) ∈ P.crossTerms := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => hDiff h.symm, C.val, C.property, ht, hC⟩
      have hPow : B = 2 ^ ⌊s.beta v.round * Real.logb 2 M⌋₊ := rfl
      have hList := column_mem_crossList_of_crossTerm hPow hTerm
      obtain ⟨target, hTgt⟩ := crossCellUsing_total (s.B_pos M v.next) g t q hList
      let z : (L.shape j).Cell (L.width j) := target
      let w : L.Cell := ⟨j, z⟩
      have hz : ((L.shape j).cells (L.width j)).find? (fun z' => z'.code == target.code) = some z := by
        apply Obfuscation.FE1.list_find_unique _ _ z ((L.shape j).mem_cells z)
        intro u
        rw [beq_iff_eq]
        exact ⟨fun h => shapeCell_code_injective _ h, fun h => congrArg Shape.Cell.code h⟩
      refine ⟨w, ?_, ?_, rfl⟩
      · unfold f
        rw [hTgt]
        change (L.subtraction i).bind (fun l =>
          (((L.shape l).cells (L.width l)).find? (fun z => z.code == target.code)).bind
            (fun z => some (⟨l, z⟩ : L.Cell))) = some w
        rw [hSub, Option.bind_some, hz]
        rfl
      · have hData := rawCrossTarget_eq sh (a v.round) (r := r) (s.B_pos M v.next) g t q hList
        dsimp only at hData
        rw [hTgt] at hData
        exact hData
    obtain ⟨children, hChildren, hCodes, hSucc⟩ :=
      tileMapM_code terms f d (fun w : L.Cell => w.2.code) (fun w => w.1.val = i.val + 1) step
    refine ⟨⟨L.tableKey i g.bucket t.2 g.group.address, L.sumKey i g C.val, children, r⟩, ?_, ?_, hSucc⟩
    · change (terms.mapM f >>= fun bs => some (⟨L.tableKey i g.bucket t.2 g.group.address,
        L.sumKey i g C.val, bs, r⟩ : L.Expansion)) = some (⟨L.tableKey i g.bucket t.2 g.group.address,
        L.sumKey i g C.val, children, r⟩ : L.Expansion)
      rw [hChildren]
      rfl
    · change _ = (_, _, children.map (fun w : L.Cell => w.2.code))
      rw [← hCodes]
      rfl

theorem tileNaturalLocal_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (a : Addresses k M m) :
    let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
    let L := tileLayout s H.rounds_pos H.rows_pos a
    ∀ i : Fin L.count, ∀ c : (L.shape i).Cell (L.width i),
      ∃ e : L.Expansion,
        L.localExpansion s a i c = some e ∧
        tileNaturalLocal k i.val (tileInput a) c.code =
          (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
        ∀ w ∈ e.subtractions, w.1.val = i.val + 1 := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  let L := tileLayout s H.rounds_pos H.rows_pos a
  dsimp only
  intro i c
  have hI : i.val < k := i.isLt
  let q : Fin k := ⟨i.val, hI⟩
  let T := tileRound s H.rounds_pos H.rows_pos a i.val hI
  change ∃ e : L.Expansion, L.localExpansion s a i c = some e ∧
    tileNaturalLocal k i.val (tileInput a) c.code =
      (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
    ∀ w ∈ e.subtractions, w.1.val = i.val + 1
  have hPublic : tilePublicCell (tileInput a) i.val (tileEncodeState T) c.code =
      publicCellDatum (L.shape i) (a q) c := tilePublicCell_eq a T c
  have hHist : tileRawHistories (tileInput a) i.val (tileEncodeState T) =
      publicHistories (L.shape i) (a q) := tileRawHistories_eq a q T
  unfold tileNaturalLocal
  dsimp only
  rw [tileNaturalRound_eq H a i.val hI, hPublic, hHist]
  by_cases hv : i.val + 1 < k
  · let v : Step k := ⟨i.val, by omega⟩
    have hB := tileNaturalWidth_eq H a q
    have hB' := tileNaturalWidth_eq H a v.next
    have hR := tileNaturalCap_eq H a v
    rw [show q.val = i.val from rfl, ← show v.next.val = i.val + 1 from rfl,
      ← show v.round.val = i.val from rfl]
    rw [hB', hR]
    rw [show tileNaturalPower (tileInput a) (tileGridDenominator v.round.val) =
      s.B M v.round from hB]
    exact tileLocalCode_step_eq s H.rounds_pos H.rows_pos a v c
  · have hV : ¬(L.round i).val + 1 < k := hv
    rw [RealisationLayout.localExpansion, dite_eq_right hV, tileLocalCode, ite_eq_right hv]
    refine ⟨⟨L.tableKey i c.bucket c.column (a (L.round i) c.row.val), L.multiplierKey i c.bucket c.row,
      [], 1⟩, rfl, rfl, ?_⟩
    simp

end Obfuscation.Bilinear

end
