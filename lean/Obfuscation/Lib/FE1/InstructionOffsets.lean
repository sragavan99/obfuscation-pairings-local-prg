module

public import Obfuscation.Statements.def_instruction_list
import Mathlib.Algebra.BigOperators.Intervals

/-!
Checks the selector, row, and root-block offsets in def:instruction-list.
Outside Lean: Lean's List.foldl, List.scanl, List.take, and List.get equations,
Mathlib’s Finset.sum_range_succ and Fin.sum_univ_eq_sum_range.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

abbrev Offsets := ℕ × ℕ × ℕ × ℕ

def nextOffsets (F : def_pairing) (κ ellP : ℕ) (S : SelectionInstructions) : Offsets :=
  (S.tapeStart + S.drawWidth F κ ellP, S.firstStart + S.leftCount F κ,
    S.secondStart + S.rightCount F κ, S.columnStart + S.outputCount F κ)

def emitSelectors (F : def_pairing) (κ ellP t : ℕ) :
    List D.SelectionNode → Offsets → List SelectionInstructions
  | [], _ => []
  | node :: nodes, offsets =>
    let S := D.nodeInstructions t node offsets
    S :: emitSelectors F κ ellP t nodes (nextOffsets F κ ellP S)

private theorem emitSelectors_foldl (F : def_pairing) (κ ellP t : ℕ)
    (nodes : List D.SelectionNode) (found : List SelectionInstructions) (offsets : Offsets) :
    let state := nodes.foldl (fun (seen, base) node =>
      let S := D.nodeInstructions t node base
      (S :: seen, nextOffsets F κ ellP S)) (found, offsets)
    let emitted := D.emitSelectors F κ ellP t nodes offsets
    state.1.reverse = found.reverse ++ emitted ∧
      state.2.1 = offsets.1 + (emitted.map fun S => S.drawWidth F κ ellP).sum := by
  induction nodes generalizing found offsets with
  | nil => simp [emitSelectors]
  | cons node nodes ih =>
    let S := D.nodeInstructions t node offsets
    have h := ih (S :: found) (nextOffsets F κ ellP S)
    simp only [List.foldl_cons, emitSelectors, List.map_cons, List.sum_cons]
    constructor
    · simpa only [S, List.reverse_cons, List.append_assoc, List.singleton_append] using h.1
    · simpa only [S, nextOffsets, nodeInstructions, Nat.add_assoc] using h.2

private theorem emitSelectors_mem (F : def_pairing) (κ ellP t : ℕ)
    (nodes : List D.SelectionNode) (offsets : Offsets) (S : SelectionInstructions)
    (hS : S ∈ D.emitSelectors F κ ellP t nodes offsets) :
    ∃ node ∈ nodes, ∃ base, S = D.nodeInstructions t node base := by
  induction nodes generalizing offsets with
  | nil => simp [emitSelectors] at hS
  | cons node nodes ih =>
    rw [emitSelectors, List.mem_cons] at hS
    rcases hS with hS | hS
    · exact ⟨node, List.mem_cons_self, offsets, hS⟩
    · obtain ⟨n, hn, base, hAt⟩ := ih _ hS
      exact ⟨n, List.mem_cons_of_mem _ hn, base, hAt⟩

private theorem emitSelectors_offset (F : def_pairing) (κ ellP t : ℕ)
    (coord : Offsets → ℕ) (start width : SelectionInstructions → ℕ)
    (hStart : ∀ node offsets, start (D.nodeInstructions t node offsets) = coord offsets)
    (hNext : ∀ S, coord (nextOffsets F κ ellP S) = start S + width S)
    (nodes : List D.SelectionNode) (offsets : Offsets) (i : ℕ)
    (hi : i < (D.emitSelectors F κ ellP t nodes offsets).length) :
    start (D.emitSelectors F κ ellP t nodes offsets)[i] =
      coord offsets + (((D.emitSelectors F κ ellP t nodes offsets).take i).map width).sum := by
  induction nodes generalizing offsets i with
  | nil => simp [emitSelectors] at hi
  | cons node nodes ih =>
    cases i with
    | zero =>
      simp only [emitSelectors, List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil,
        Nat.add_zero, hStart]
    | succ i =>
      have hLt : i < (D.emitSelectors F κ ellP t nodes
          (nextOffsets F κ ellP (D.nodeInstructions t node offsets))).length := by
        simpa only [emitSelectors, List.length_cons, Nat.add_lt_add_iff_right] using hi
      have h := ih (nextOffsets F κ ellP (D.nodeInstructions t node offsets)) i hLt
      simpa only [emitSelectors, List.getElem_cons_succ, List.take_succ_cons,
        List.map_cons, List.sum_cons, hNext, hStart, Nat.add_assoc] using h

theorem selectorInstructions_emit (F : def_pairing) (κ ellP t start : ℕ) :
    (D.selectorInstructions F κ ellP t start).1 = D.emitSelectors F κ ellP t (D.selectionNodes t)
      (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0) ∧
    (D.selectorInstructions F κ ellP t start).2 = start +
      ((D.selectorInstructions F κ ellP t start).1.map fun S => S.drawWidth F κ ellP).sum := by
  have h := D.emitSelectors_foldl F κ ellP t (D.selectionNodes t) []
    (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0)
  have hFirst : (D.selectorInstructions F κ ellP t start).1 = D.emitSelectors F κ ellP t
      (D.selectionNodes t) (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0) := by
    exact h.1.trans (List.nil_append _)
  exact ⟨hFirst, h.2.trans (congrArg (fun ss => start + (ss.map fun S => S.drawWidth F κ ellP).sum)
    hFirst.symm)⟩

theorem selectorInstructions_get (F : def_pairing) (κ ellP t start : ℕ)
    (i : Fin (D.selectorInstructions F κ ellP t start).1.length) :
    let selectors := (D.selectorInstructions F κ ellP t start).1
    let S := selectors.get i
    let before := selectors.take i.val
    S.tapeStart = start + (before.map fun p => p.drawWidth F κ ellP).sum ∧
    S.firstStart = D.rawFirstCount (t + 1) + (before.map fun p => p.leftCount F κ).sum ∧
    S.secondStart = D.rawSecondCount (t + 1) + (before.map fun p => p.rightCount F κ).sum ∧
    S.columnStart = (before.map fun p => p.outputCount F κ).sum := by
  revert i
  rw [(D.selectorInstructions_emit F κ ellP t start).1]
  intro i
  let nodes := D.selectionNodes t
  let offsets : Offsets := (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact D.emitSelectors_offset F κ ellP t Prod.fst SelectionInstructions.tapeStart
      (fun S => S.drawWidth F κ ellP) (fun _ _ => rfl) (fun _ => rfl) nodes offsets i i.isLt
  · exact D.emitSelectors_offset F κ ellP t (fun o => o.2.1) SelectionInstructions.firstStart
      (fun S => S.leftCount F κ) (fun _ _ => rfl) (fun _ => rfl) nodes offsets i i.isLt
  · exact D.emitSelectors_offset F κ ellP t (fun o => o.2.2.1) SelectionInstructions.secondStart
      (fun S => S.rightCount F κ) (fun _ _ => rfl) (fun _ => rfl) nodes offsets i i.isLt
  · simpa only [offsets, Nat.zero_add, List.get_eq_getElem] using
      D.emitSelectors_offset F κ ellP t (fun o => o.2.2.2) SelectionInstructions.columnStart
        (fun S => S.outputCount F κ) (fun _ _ => rfl) (fun _ => rfl) nodes offsets i i.isLt

theorem selectorInstructions_mem (F : def_pairing) (κ ellP t start : ℕ)
    (S : SelectionInstructions) (hS : S ∈ (D.selectorInstructions F κ ellP t start).1) :
    ∃ node ∈ D.selectionNodes t, ∃ offsets : ℕ × ℕ × ℕ × ℕ,
      S = D.nodeInstructions t node offsets := by
  rw [(D.selectorInstructions_emit F κ ellP t start).1] at hS
  exact D.emitSelectors_mem F κ ellP t _ _ S hS

theorem selectorInstructions_end (F : def_pairing) (κ ellP t start : ℕ) :
    (D.selectorInstructions F κ ellP t start).2 = start +
      ((D.selectorInstructions F κ ellP t start).1.map fun S => S.drawWidth F κ ellP).sum :=
  (D.selectorInstructions_emit F κ ellP t start).2

private def rowOffset (F : def_pairing) (κ ellP prefixWidth t : ℕ) : ℕ :=
  (List.range t).foldl (fun start s => (D.selectorInstructions F κ ellP s (start + 6 * ellP)).2)
    prefixWidth

private theorem level_rowStart (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) :
    ((D.instructionList F κ ellP prefixWidth literals candidates).levels t).rowStart =
      D.rowOffset F κ ellP prefixWidth t := by
  simp only [instructionList, List.getElem?_toArray, List.getElem?_scanl, List.length_range,
    ite_eq_left t.isLt.le, List.take_range, Nat.min_eq_left t.isLt.le, Option.getD_some, rowOffset]

theorem level_selectors (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) :
    let level := (D.instructionList F κ ellP prefixWidth literals candidates).levels t
    level.selectors = (D.selectorInstructions F κ ellP t (level.rowStart + 6 * ellP)).1 := rfl

theorem instructionList_selector_get (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k)
    (i : Fin ((D.instructionList F κ ellP prefixWidth literals candidates).levels t).selectors.length) :
    let level := (D.instructionList F κ ellP prefixWidth literals candidates).levels t
    let S := level.selectors.get i
    let before := level.selectors.take i.val
    S.tapeStart = level.rowStart + 6 * ellP + (before.map fun p => p.drawWidth F κ ellP).sum ∧
    S.firstStart = D.rawFirstCount (t.val + 1) + (before.map fun p => p.leftCount F κ).sum ∧
    S.secondStart = D.rawSecondCount (t.val + 1) + (before.map fun p => p.rightCount F κ).sum ∧
    S.columnStart = (before.map fun p => p.outputCount F κ).sum := by
  let level := (D.instructionList F κ ellP prefixWidth literals candidates).levels t
  have h : level.selectors = _ := D.level_selectors F κ ellP prefixWidth literals candidates t
  change let S := level.selectors.get i
    let before := level.selectors.take i.val
    S.tapeStart = level.rowStart + 6 * ellP + (before.map fun p => p.drawWidth F κ ellP).sum ∧
    S.firstStart = D.rawFirstCount (t.val + 1) + (before.map fun p => p.leftCount F κ).sum ∧
    S.secondStart = D.rawSecondCount (t.val + 1) + (before.map fun p => p.rightCount F κ).sum ∧
    S.columnStart = (before.map fun p => p.outputCount F κ).sum
  revert i
  rw [h]
  exact D.selectorInstructions_get F κ ellP t (level.rowStart + 6 * ellP)


private theorem rowOffset_succ (F : def_pairing) (κ ellP prefixWidth t : ℕ) :
    D.rowOffset F κ ellP prefixWidth (t + 1) =
      (D.selectorInstructions F κ ellP t (D.rowOffset F κ ellP prefixWidth t + 6 * ellP)).2 := by
  simp only [rowOffset, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rowOffset_sum_range (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer)
    (t : ℕ) (ht : t ≤ k) :
    let ins := D.instructionList F κ ellP prefixWidth literals candidates
    D.rowOffset F κ ellP prefixWidth t = prefixWidth + ∑ s ∈ Finset.range t,
      if hs : s < k then 6 * ellP + ((ins.levels ⟨s, hs⟩).selectors.map fun S =>
        S.drawWidth F κ ellP).sum else 0 := by
  induction t with
  | zero => simp [rowOffset]
  | succ t ih =>
    let ins := D.instructionList F κ ellP prefixWidth literals candidates
    have ht' : t < k := ht
    rw [rowOffset_succ, selectorInstructions_end]
    have hLevel := D.level_rowStart F κ ellP prefixWidth literals candidates ⟨t, ht'⟩
    have hSelectors := D.level_selectors F κ ellP prefixWidth literals candidates ⟨t, ht'⟩
    change (ins.levels ⟨t, ht'⟩).selectors =
      (D.selectorInstructions F κ ellP t ((ins.levels ⟨t, ht'⟩).rowStart + 6 * ellP)).1 at hSelectors
    rw [← hLevel, ← hSelectors, hLevel, ih ht'.le]
    dsimp only
    rw [Finset.sum_range_succ, dite_eq_left ht']
    simp only [ins, Nat.add_assoc]

private theorem rowOffset_sum (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer)
    (t : ℕ) (ht : t ≤ k) :
    let ins := D.instructionList F κ ellP prefixWidth literals candidates
    D.rowOffset F κ ellP prefixWidth t = prefixWidth + ∑ s : Fin k,
      if s.val < t then 6 * ellP + ((ins.levels s).selectors.map fun S =>
        S.drawWidth F κ ellP).sum else 0 := by
  let ins := D.instructionList F κ ellP prefixWidth literals candidates
  let f := fun s => if hs : s < k then 6 * ellP + ((ins.levels ⟨s, hs⟩).selectors.map fun S =>
    S.drawWidth F κ ellP).sum else 0
  have hFin : (∑ s : Fin k, if s.val < t then 6 * ellP +
      ((ins.levels s).selectors.map fun S => S.drawWidth F κ ellP).sum else 0) =
      ∑ s ∈ Finset.range k, if s < t then f s else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro s _
    simp only [f, dite_eq_left s.isLt]
  have hRange : (∑ s ∈ Finset.range k, if s < t then f s else 0) = ∑ s ∈ Finset.range t, f s := by
    rw [← Finset.sum_subset (Finset.range_mono ht) (fun s _ hs => ite_eq_right
      (fun h => hs (Finset.mem_range.mpr h)))]
    apply Finset.sum_congr rfl
    intro s hs
    exact ite_eq_left (Finset.mem_range.mp hs)
  exact (D.rowOffset_sum_range F κ ellP prefixWidth literals candidates t ht).trans
    (congrArg (prefixWidth + ·) (hFin.trans hRange).symm)

theorem instructionList_rowStart (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) :
    let ins := D.instructionList F κ ellP prefixWidth literals candidates
    (ins.levels t).rowStart = ins.prefixWidth + ∑ s : Fin k,
      if s < t then 6 * ellP + ((ins.levels s).selectors.map fun S =>
        S.drawWidth F κ ellP).sum else 0 :=
  (D.level_rowStart F κ ellP prefixWidth literals candidates t).trans
    (D.rowOffset_sum F κ ellP prefixWidth literals candidates t t.isLt.le)

theorem instructionList_draw_end (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) :
    let ins := D.instructionList F κ ellP prefixWidth literals candidates
    let level := ins.levels t
    level.rowStart + 6 * ellP + (level.selectors.map fun S => S.drawWidth F κ ellP).sum =
      if ht : t.val + 1 < k then (ins.levels ⟨t.val + 1, ht⟩).rowStart
      else ins.tapeWidth F κ ellP := by
  let ins := D.instructionList F κ ellP prefixWidth literals candidates
  have hLevel := D.level_rowStart F κ ellP prefixWidth literals candidates t
  have hSelectors := D.level_selectors F κ ellP prefixWidth literals candidates t
  have hEnd : (ins.levels t).rowStart + 6 * ellP + ((ins.levels t).selectors.map
      fun S => S.drawWidth F κ ellP).sum = D.rowOffset F κ ellP prefixWidth (t.val + 1) := by
    rw [hSelectors, hLevel, rowOffset_succ, selectorInstructions_end]
  refine hEnd.trans ?_
  by_cases h : t.val + 1 < k
  · rw [dite_eq_left h]
    exact (D.level_rowStart F κ ellP prefixWidth literals candidates ⟨t.val + 1, h⟩).symm
  · rw [dite_eq_right h, show t.val + 1 = k by have := t.isLt; omega]
    change D.rowOffset F κ ellP prefixWidth k = prefixWidth + (∑ s : Fin k,
      (6 * ellP + (List.map (fun S => S.drawWidth F κ ellP) (ins.levels s).selectors).sum))
    simpa only [Fin.isLt, ite_true] using
      D.rowOffset_sum F κ ellP prefixWidth literals candidates k le_rfl

private theorem rowOffset_monotone (F : def_pairing) (κ ellP prefixWidth : ℕ) :
    Monotone (D.rowOffset F κ ellP prefixWidth) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [rowOffset_succ, selectorInstructions_end]
  omega

theorem instructionList_draw_le (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k)
    (S : SelectionInstructions)
    (hS : S ∈ ((D.instructionList F κ ellP prefixWidth literals candidates).levels t).selectors) :
    let ins := D.instructionList F κ ellP prefixWidth literals candidates
    (ins.levels t).rowStart + 6 * ellP ≤ S.tapeStart ∧
      S.tapeStart + S.drawWidth F κ ellP ≤ ins.tapeWidth F κ ellP := by
  let ins := D.instructionList F κ ellP prefixWidth literals candidates
  let level := ins.levels t
  change S ∈ level.selectors at hS
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hS
  have hSelectors := D.level_selectors F κ ellP prefixWidth literals candidates t
  have hOffset : (level.selectors.get i).tapeStart = level.rowStart + 6 * ellP +
      (((level.selectors.take i.val).map fun S => S.drawWidth F κ ellP).sum) := by
    change level.selectors = _ at hSelectors
    clear hS
    revert i
    rw [hSelectors]
    exact fun i => (D.selectorInstructions_get F κ ellP t (level.rowStart + 6 * ellP) i).1
  refine ⟨hOffset ▸ Nat.le_add_right _ _, ?_⟩
  have hNext : (((level.selectors.take i.val).map fun S => S.drawWidth F κ ellP).sum) +
      (level.selectors.get i).drawWidth F κ ellP ≤
      ((level.selectors.map fun S => S.drawWidth F κ ellP).sum) := by
    have hSplit := List.take_append_drop (i.val + 1) level.selectors
    rw [List.take_succ_eq_append_getElem i.isLt] at hSplit
    refine (Nat.le_add_right _ (((level.selectors.drop (i.val + 1)).map fun S =>
      S.drawWidth F κ ellP).sum)).trans_eq ?_
    have hs := congrArg (fun ss => (List.map (fun S => S.drawWidth F κ ellP) ss).sum) hSplit
    simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.get_eq_getElem] using hs
  have hEnd := D.instructionList_draw_end F κ ellP prefixWidth literals candidates t
  change _ ≤ ins.tapeWidth F κ ellP
  rw [hOffset, Nat.add_assoc]
  refine (Nat.add_le_add_left hNext _).trans ?_
  rw [hEnd]
  split
  · rename_i h
    have hK : D.rowOffset F κ ellP prefixWidth k = ins.tapeWidth F κ ellP := by
      change D.rowOffset F κ ellP prefixWidth k = prefixWidth + (∑ s : Fin k,
        (6 * ellP + (List.map (fun S => S.drawWidth F κ ellP) (ins.levels s).selectors).sum))
      simpa only [Fin.isLt, ite_true] using
        D.rowOffset_sum F κ ellP prefixWidth literals candidates k le_rfl
    exact (D.level_rowStart F κ ellP prefixWidth literals candidates ⟨t.val + 1, h⟩).trans_le
      (((D.rowOffset_monotone F κ ellP prefixWidth) h.le).trans_eq hK)
  · exact le_rfl

end DescentPlan

theorem rootInputPointer_spec {shares width : ℕ} (block : Fin (shares * width + 1)) :
    if block.val = 0 then rootInputPointer shares width block.val = none
    else ∃ p : Fin shares × Fin width, rootInputPointer shares width block.val = some p ∧
      block.val = 1 + p.1.val * width + p.2.val := by
  by_cases hz : block.val = 0
  · simp [rootInputPointer, hz]
  · have hlt : block.val - 1 < shares * width := by have := block.isLt; omega
    have hw : 0 < width := Nat.pos_of_ne_zero (fun h => by simp [h] at hlt)
    have hq := (Nat.div_lt_iff_lt_mul hw).2 hlt
    have hr := Nat.mod_lt (block.val - 1) hw
    refine ite_eq_right hz ▸ ?_
    let ptr : Fin shares × Fin width := (⟨_, hq⟩, ⟨_, hr⟩)
    refine ⟨ptr, by simp only [rootInputPointer, hz, ite_false, hq, hr, and_self, dite_true, ptr], ?_⟩
    have h := Nat.mod_add_div (block.val - 1) width
    rw [Nat.mul_comm width] at h
    change block.val = 1 + ((block.val - 1) / width) * width + (block.val - 1) % width
    omega

end Obfuscation.FE1

end
