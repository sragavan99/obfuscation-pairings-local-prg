module

public import Obfuscation.Lib.Routing.LayoutTables

/-!
Outside Lean: Lean's `List.find?_isSome`, `List.find?_some`, `List.get_mem`,
`Array.getElem?_setIfInBounds`, `Array.getElem?_setIfInBounds_self_of_lt`
and `List.foldlM_cons`.

The materialization pass writes the selected cell and its complete table at
each public position. One successful predecessor lookup creates a unary copy
of precisely that predecessor.
-/

@[expose] public section

namespace Obfuscation.Routing

theorem storeCell_size {q n : ℕ} (cells : CellArray q n) (v : Position q) (cell : Cell n v) :
    (storeCell cells v cell).size = cells.size := by simp [storeCell]

theorem read_storeCell {q n : ℕ} {cells : CellArray q n} (size : cells.size = D q * siteCount q)
    (v : Position q) (cell : Cell n v) : readCell (storeCell cells v cell) v = cell := by
  have fits : v.number.val < cells.size := by rw [size]; exact v.number.isLt
  simp [readCell, storeCell, Array.getD_eq_getD_getElem?, fits]

theorem read_storeCell_other {q n : ℕ} (cells : CellArray q n) {v u : Position q} (cell : Cell n v)
    (different : v ≠ u) : readCell (storeCell cells v cell) u = readCell cells u := by
  have distinct : v.number.val ≠ u.number.val := fun h => different (Position.number_injective (Fin.ext h))
  simp [readCell, storeCell, Array.getD_eq_getD_getElem?, distinct]

theorem readCell_empty {q n : ℕ} (v : Position q) :
    readCell (N := n) (Array.replicate (D q * siteCount q) none) v = .zero := by
  simp [readCell, Array.getD_eq_getD_getElem?, v.number.isLt]

theorem computePosition_at {q i : ℕ} (fit : i < siteCount q) :
    computePosition q i = some ⟨.computation, ⟨i, fit⟩⟩ := by simp [computePosition, fit]

/-- The selected copy reads one specific candidate predecessor. -/
structure CopyGate {q : ℕ} {v : Position q} (u : Position q) (g : Gate v) : Prop where
  one : g.arity = 1
  reads : ∀ i : Fin g.arity, (g.input i).position = u
  table : ∀ input, g.table input = input ⟨0, by rw [one]; decide⟩

theorem copyCell_spec {q n : ℕ} {u v : Position q} (edge : Candidate u v) :
    ∃ g : Gate v, copyCell (N := n) u v = some (.gate g) ∧ CopyGate u g := by
  obtain ⟨i, rule⟩ := (candidate_iff_edge ..).1 edge
  have mem : (⟨u, i⟩ : Incident q) ∈ predecessors v := (predecessors_iff_edge ..).2 rule
  obtain ⟨j, eq⟩ := List.get_of_mem mem
  have found : ((List.finRange (predecessors v).length).find? fun k =>
      decide (((predecessors v).get k).position = u)).isSome := List.find?_isSome.2
    ⟨j, List.mem_finRange j, decide_eq_true (congrArg Incident.position eq)⟩
  let pred := fun k : Fin (predecessors v).length => decide (((predecessors v).get k).position = u)
  have : ∃ index, (List.finRange (predecessors v).length).find? pred = some index := by
    cases h : (List.finRange (predecessors v).length).find? pred with
    | none => exact False.elim (by change ((List.finRange _).find? pred).isSome at found; simp [h] at found)
    | some j => exact ⟨j, rfl⟩
  obtain ⟨k, pick⟩ := this
  let g : Gate v := ⟨1, by decide, fun _ => k, fun i j h => by omega, fun args => args 0⟩
  refine ⟨g, ?_, ⟨rfl, ?_, fun _ => rfl⟩⟩
  · unfold copyCell
    change (do let i ← (List.finRange (predecessors v).length).find? pred
               pure (Cell.gate (N := n) ⟨1, by decide, fun _ => i, fun a b h => by omega, fun args => args 0⟩)) = _
    rw [pick]
    rfl
  · intro i
    have selected : pred k := List.find?_some pick
    exact of_decide_eq_true selected

theorem CopyGate.value {q n : ℕ} {u v : Position q} {g : Gate v} (copy : CopyGate u g)
    (x : def_bits n) (values : Position q → Bool) : (Cell.gate g).value x values = values u := by
  change g.table (fun i => values (g.input i).position) = _
  rw [copy.table, copy.reads]

/-- Exact selected-cell rule for one materialized position. -/
def CellMaterialized {q n : ℕ} (cells : CellArray q n) (routing : PortRouting q)
    (v : Position q) (cell : Cell n v) : Prop :=
  match routing.previous.getD v.number.val none with
  | none => cell = readCell cells v
  | some u => ∃ g, cell = .gate g ∧ CopyGate u g

private theorem writeLayoutCell_spec {q n : ℕ} {cells : CellArray q n} {routing : PortRouting q}
    {a b : CellArray q n} (v : Position q)
    (legal : ∀ u, routing.previous.getD v.number.val none = some u → Candidate u v) :
    ∃ cell, writeLayoutCell cells routing (a, b) v = some (storeCell a v cell, storeCell b v (completeCell cell)) ∧
      CellMaterialized cells routing v cell := by
  unfold writeLayoutCell
  cases prev : routing.previous.getD v.number.val none with
  | none => exact ⟨readCell cells v, rfl, by simp [CellMaterialized, prev]⟩
  | some u =>
    obtain ⟨g, read, copy⟩ := copyCell_spec (n := n) (legal u prev)
    refine ⟨.gate g, ?_, by simp only [CellMaterialized, prev]; exact ⟨g, rfl, copy⟩⟩
    change (do let cell ← copyCell (N := n) u v
               pure (storeCell a v cell, storeCell b v (completeCell cell))) = _
    rw [read]
    rfl

private theorem writeLayout_fold {q n : ℕ} (cells : CellArray q n) (routing : PortRouting q)
    (legal : ∀ u v, routing.previous.getD v.number.val none = some u → Candidate u v)
    (positions : List (Position q)) (distinct : positions.Nodup) (a b : CellArray q n)
    (sizeA : a.size = D q * siteCount q) (sizeB : b.size = D q * siteCount q) :
    ∃ selected complete,
      positions.foldlM (writeLayoutCell cells routing) (a, b) = some (selected, complete) ∧
      (∀ v ∈ positions, CellMaterialized cells routing v (readCell selected v) ∧
        readCell complete v = completeCell (readCell selected v)) ∧
      (∀ v ∉ positions, readCell selected v = readCell a v ∧ readCell complete v = readCell b v) := by
  induction positions generalizing a b with
  | nil => exact ⟨a, b, rfl, by simp, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons v rest ih =>
    obtain ⟨cell, run, selectedCell⟩ := writeLayoutCell_spec v (fun u => legal u v)
    obtain ⟨notVisited, restDistinct⟩ := List.nodup_cons.1 distinct
    obtain ⟨selected, complete, writes, visited, preserved⟩ := ih restDistinct (storeCell a v cell)
      (storeCell b v (completeCell cell)) ((storeCell_size ..).trans sizeA) ((storeCell_size ..).trans sizeB)
    refine ⟨selected, complete, ?_, ?_, ?_⟩
    · rw [List.foldlM_cons, run]
      exact writes
    · intro u member
      rcases List.mem_cons.1 member with rfl | hr
      · have saved := preserved u notVisited
        rw [saved.1, saved.2, read_storeCell sizeA, read_storeCell sizeB]
        exact ⟨selectedCell, rfl⟩
      · exact visited u hr
    · intro u unused
      have old := preserved u (fun hm => unused (List.mem_cons_of_mem _ hm))
      have different : v ≠ u := fun eq => unused (eq ▸ List.mem_cons_self)
      exact ⟨old.1.trans (read_storeCell_other a cell different),
        old.2.trans (read_storeCell_other b (completeCell cell) different)⟩

theorem writeLayout_spec {q n : ℕ} (cells : CellArray q n) (routing : PortRouting q)
    (size : cells.size = D q * siteCount q)
    (legal : ∀ u v, routing.previous.getD v.number.val none = some u → Candidate u v) :
    ∃ selected complete, (positions q).foldlM (writeLayoutCell cells routing)
        (cells, Array.replicate (D q * siteCount q) none) = some (selected, complete) ∧
      ∀ v, CellMaterialized cells routing v (readCell selected v) ∧
        readCell complete v = completeCell (readCell selected v) := by
  obtain ⟨selected, complete, run, result, _⟩ := writeLayout_fold cells routing legal (positions q) (positions_nodup q)
    cells (Array.replicate (D q * siteCount q) none) size (by simp)
  exact ⟨selected, complete, run, fun v => result v (mem_positions v)⟩

end Obfuscation.Routing

end
