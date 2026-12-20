module

public import Obfuscation.Lib.Bilinear.TileProgramExpansionLaw
public import Obfuscation.Lib.FE1.TerminalLevelKeys
import Obfuscation.Lib.Bilinear.CrossCellFacts
import Obfuscation.Lib.Bilinear.CrossListFacts

/-!
Outside Lean: cslib-frontier's polynomial-time `ite'`, composition, list
tail and cons; Mathlib's finite set membership and list map laws.
Checks the local expansion of an arbitrary live descent member, keeping the
list-member index distinct from the descent round.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalLocalInput :=
  (Bool × ℕ) × ℕ × ℕ × ℕ × List PublicHistory × PublicCellDatum

abbrev TerminalLocalInputEncoding := encProd (encProd encBool encUnary)
  (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd (encList PublicHistoryEncoding) PublicCellDatumEncoding))))

/-- Reuse the one-cell tile program and attach the index in the current level. -/
def terminalLocalCode (p : TerminalLocalInput) : TileExpansionCode :=
  let result := if p.1.1 then tileLocalCode 2 0 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
    else tileLocalCode 0 0 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  (p.1.2 :: result.1.tail, p.1.2 :: result.2.1.tail, result.2.2)

theorem terminalLocalCode_polyTime :
    ComputableInPolyTime terminalLocalCode TerminalLocalInputEncoding TileExpansionCodeEncoding := by
  let hIn := ComputableInPolyTime.id' (encIn := TerminalLocalInputEncoding)
  let hArgs := (ComputableInPolyTime.const (encOut := encUnary) 0).prod hIn.snd'
  have hRun := hIn.fst'.fst'.ite'
    ((tileLocalCode_polyTime 2).comp hArgs) ((tileLocalCode_polyTime 0).comp hArgs)
  let tail := ComputableInPolyTime.listTail encUnary
  exact (ComputableInPolyTime.cons' hIn.fst'.snd' (tail.comp hRun.fst')).prod
    ((ComputableInPolyTime.cons' hIn.fst'.snd' (tail.comp hRun.snd'.fst')).prod hRun.snd'.snd')

/-- Direct and crossed nonterminal cells use the frozen partition and child positions. -/
theorem terminalLocalCode_step (i B B' r : ℕ) (hist : List PublicHistory) (cell : PublicCellDatum) :
    terminalLocalCode ((true, i), B, B', r, hist, cell) =
      let parts := partitionProgram (B, r)
      if rawIsDirect B parts.1 cell then ([i, 0], i :: 1 :: rawCellCode cell, [])
      else
        let loc := tilePublicGrid B cell
        let children := rawReducedHistories B (rawCrossBucketCounts B B' parts) hist
        tileMatchedExpansion B B' parts children i loc.1 loc.2 := by
  simp only [terminalLocalCode, ite_true, tileLocalCode, show 0 + 1 < 2 by decide]
  by_cases h : rawIsDirect B (partitionProgram (B, r)).1 cell = true
  · simp only [h, ite_true, List.tail_cons]
  · simp only [h]
    rfl

/-- A terminal member reads its table entry and row multiplier directly. -/
theorem terminalLocalCode_last (i B B' r : ℕ) (hist : List PublicHistory) (cell : PublicCellDatum) :
    terminalLocalCode ((false, i), B, B', r, hist, cell) =
      ([i, 1, cell.1.1, cell.1.2, cell.2.2.2, cell.2.2.1.2],
        [i, 0, cell.1.1, cell.1.2, cell.2.2.1.1], []) := by
  rfl

private theorem shapeCellCount_pos {M B : ℕ} {sh : Shape M} (c : sh.Cell B) :
    0 < sh.cellCount B := by
  have hB := c.column.isLt
  have hBuckets := c.bucket.2.isLt
  have hRows : 0 < (sh.rows c.bucket.1).card :=
    Finset.card_pos.mpr ⟨c.row.val, c.row.property⟩
  have hOne : 0 < (sh.rows c.bucket.1).card * sh.buckets c.bucket.1 :=
    Nat.mul_pos hRows (Nat.zero_lt_of_lt hBuckets)
  exact Nat.mul_pos (Nat.zero_lt_of_lt hB) (hOne.trans_le (Finset.single_le_sum
    (f := fun h => (sh.rows h).card * sh.buckets h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)))

private theorem terminalMapChildren {A B C : Type} (sources : List A) (find : A → Option B)
    (raw : A → C) (encode : B → C) (hold : B → Prop)
    (finds : ∀ i ∈ sources, ∃ b, find i = some b ∧ raw i = encode b ∧ hold b) :
    ∃ children, sources.mapM find = some children ∧ sources.map raw = children.map encode ∧
      ∀ child ∈ children, hold child := by
  induction sources with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a rest ih =>
    obtain ⟨b, hb, hRaw, hHold⟩ := finds a List.mem_cons_self
    obtain ⟨children, hChildren, hEnc, hAll⟩ := ih (fun c hc => finds c (List.mem_cons_of_mem a hc))
    exact ⟨b :: children, by simp [List.mapM_cons, hb, hChildren],
      by simp [hRaw, hEnc], by simpa using ⟨hHold, hAll⟩⟩

private theorem encodeChildCell {k M B : ℕ} (L : RealisationLayout k M) (j : Fin L.count)
    {sh : Shape M} (hw : L.width j = B) (hsh : L.shape j = sh) (target : sh.Cell B) :
    ∃ z : (L.shape j).Cell (L.width j), z.code = target.code := by
  subst B
  subst sh
  exact ⟨target, rfl⟩

set_option maxHeartbeats 1200000 in
/-- The raw local program returns the same keys and ordered cross children as the layout. -/
theorem terminalLocalCode_eq {k M m : ℕ} {L : RealisationLayout k M} (s : Schedule k)
    (maps : Fin L.count → Addresses k M m) (well : L.WellShaped s) (closed : L.PublicClosed s maps)
    (i : Fin L.count) (cell : (L.shape i).Cell (L.width i)) :
    let live := (L.round i).val + 1 < k
    let next := if h : live then s.B M (RealisationLayout.asStep (L.round i) h).next else 0
    let cap := if h : live then s.r M (RealisationLayout.asStep (L.round i) h) else 0
    ∃ e : L.Expansion, L.localExpansion s (maps i) i cell = some e ∧
      terminalLocalCode ((decide live, i.val), L.width i, next, cap,
        publicHistories (L.shape i) (maps i (L.round i)),
        publicCellDatum (L.shape i) (maps i (L.round i)) cell) =
          (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
      ∀ w ∈ e.subtractions, L.subtraction i = some w.1 := by
  dsimp only
  by_cases active : (L.round i).val + 1 < k
  · let ν := RealisationLayout.asStep (L.round i) active
    let sh := L.shape i
    let B := L.width i
    let r := s.r M ν
    let B' := s.B M ν.next
    let P := partition B r
    let parts := partitionDescription P
    let addr := maps i (L.round i)
    have hRound : ν.round = L.round i := RealisationLayout.asStep_round _ _
    have hWidth : B = s.B M ν.round := (well i).2.2 ν hRound.symm
    have hPow : B = 2 ^ ⌊s.beta ν.round * Real.logb 2 M⌋₊ := hWidth
    have hActive : decide ((L.round i).val + 1 < k) = true := by simp [active]
    simp only [dite_eq_left active, hActive]
    rw [terminalLocalCode_step, partitionProgram_eq]
    dsimp only
    rw [rawIsDirect_eq]
    unfold RealisationLayout.localExpansion
    rw [dite_eq_left active]
    dsimp only
    rw [hRound]
    change ∃ e : L.Expansion,
      (if isDirectCell sh addr P cell then some ⟨L.constantKey i, L.directKey i cell, [], r⟩
        else do
          let (g, p, C) ← matchingAtCell sh addr P cell
          let crossTerms := (gridCellOrder B).filter fun q => decide (q ∈ C.val.erase p)
          let children ← crossTerms.mapM fun q => do
            let target ← crossCellUsing sh addr P B' g p q
            let j ← L.subtraction i
            let found ← ((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code)
            return (⟨j, found⟩ : L.Cell)
          return ⟨L.tableKey i g.bucket p.2 g.group.address, L.sumKey i g C.val, children, r⟩) = some e ∧
      (if isDirectCell sh addr P cell then
        ([i.val, 0], i.val :: 1 :: rawCellCode (publicCellDatum sh addr cell), [])
      else tileMatchedExpansion B B' parts
        (rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh addr))
        i.val (tilePublicGrid B (publicCellDatum sh addr cell)).1
          (tilePublicGrid B (publicCellDatum sh addr cell)).2) =
      (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
      ∀ w ∈ e.subtractions, L.subtraction i = some w.1
    cases hDirect : isDirectCell sh addr P cell with
    | true =>
      simp only [ite_true]
      exact ⟨⟨L.constantKey i, L.directKey i cell, [], r⟩, rfl, rfl, by simp⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have cover (x : GridCell B) (hx : x ∉ P.exceptional) : ∃ C ∈ P.matchings, x ∈ C := by
        obtain ⟨C, hC, _⟩ := partition_matching_unique hx
        exact ⟨C.val, C.property, hC⟩
      obtain ⟨g, p, C, hp, hCell, hMatch⟩ := matchingAtCell_of_not_direct P cover cell hDirect
      rw [hMatch, hCell, tilePublicGrid_eq]
      dsimp only
      rw [tileMatchedExpansion_eq sh addr i.val g p C hp]
      let childHist := rawReducedHistories B (rawCrossBucketCounts B B' parts) (publicHistories sh addr)
      let terms := (gridCellOrder B).filter fun q => decide (q ∈ C.val.erase p)
      let lookup (q : GridCell B) : Option L.Cell := do
        let target ← crossCellUsing sh addr P B' g p q
        let j ← L.subtraction i
        let z ← ((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code)
        return ⟨j, z⟩
      let raw (q : GridCell B) := rawCrossTarget B B' parts childHist (publicGrid g)
        (p.1.val, p.2.val) (q.1.val, q.2.val)
      have step (q : GridCell B) (hq : q ∈ terms) :
          ∃ w, lookup q = some w ∧ raw q = w.2.code ∧ L.subtraction i = some w.1 := by
        have hErase : q ∈ C.val.erase p := of_decide_eq_true (List.mem_filter.mp hq).2
        obtain ⟨hDiff, hC⟩ := Finset.mem_erase.mp hErase
        have hTerm : (p, q) ∈ P.crossTerms := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => hDiff h.symm, C.val, C.property, hp, hC⟩
        have hList := column_mem_crossList_of_crossTerm hPow hTerm
        obtain ⟨target, hTarget⟩ := crossCellUsing_total (s.B_pos M ν.next) g p q hList
        have hPositive : 0 < ((crossRawShape sh (maps i ν.round) P B').reduce).cellCount B' := by
          rw [hRound]
          exact shapeCellCount_pos target
        obtain ⟨j, hSub, _, _, hW, hShape⟩ := closed i ν hRound.symm hPositive
        have hShape' : L.shape j = (crossRawShape sh addr P B').reduce := by
          rw [hRound] at hShape
          exact hShape
        obtain ⟨z, hCode⟩ := encodeChildCell L j hW hShape' target
        have hz : ((L.shape j).cells (L.width j)).find? (fun z' => z'.code == target.code) = some z := by
          apply list_find_unique _ _ z ((L.shape j).mem_cells z)
          intro u
          rw [beq_iff_eq, ← hCode]
          exact ⟨fun h => shapeCell_code_injective _ h, fun h => congrArg Shape.Cell.code h⟩
        refine ⟨⟨j, z⟩, ?_, ?_, hSub⟩
        · unfold lookup
          rw [hTarget]
          change (L.subtraction i).bind (fun l =>
            (((L.shape l).cells (L.width l)).find? (fun z => z.code == target.code)).bind
              (fun found => some (⟨l, found⟩ : L.Cell))) = some ⟨j, z⟩
          rw [hSub, Option.bind_some, hz]
          rfl
        · have hRaw := rawCrossTarget_eq sh addr (r := r) (s.B_pos M ν.next) g p q hList
          dsimp only at hRaw
          rw [hTarget] at hRaw
          exact hRaw.trans hCode.symm
      obtain ⟨children, hChildren, hCodes, hNamed⟩ :=
        terminalMapChildren terms lookup raw (fun w : L.Cell => w.2.code) (fun w => L.subtraction i = some w.1) step
      refine ⟨⟨L.tableKey i g.bucket p.2 g.group.address, L.sumKey i g C.val, children, r⟩, ?_, ?_, hNamed⟩
      · change (terms.mapM lookup >>= fun bs => some (⟨L.tableKey i g.bucket p.2 g.group.address,
          L.sumKey i g C.val, bs, r⟩ : L.Expansion)) = some _
        rw [hChildren]
        rfl
      · change _ = (_, _, children.map (fun w : L.Cell => w.2.code))
        rw [← hCodes]
        rfl
  · have hInactive : decide ((L.round i).val + 1 < k) = false := by simp [active]
    simp only [dite_eq_right active, hInactive]
    rw [terminalLocalCode_last, RealisationLayout.localExpansion, dite_eq_right active]
    refine ⟨⟨L.tableKey i cell.bucket cell.column (maps i (L.round i) cell.row.val),
      L.multiplierKey i cell.bucket cell.row, [], 1⟩, rfl, rfl, ?_⟩
    simp

end Obfuscation.FE1

end
