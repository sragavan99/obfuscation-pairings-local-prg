module

public import Obfuscation.Lib.Routing.Evaluation
public import Obfuscation.Lib.Routing.Shape
public import Mathlib.Data.List.Perm.Subperm

/-!
Outside Lean: `Mathlib.Data.List.Nodup` (`List.Nodup.filterMap`,
`List.Nodup.injective_get`), `Mathlib.Data.List.Perm.Subperm`
(`List.Nodup.subperm`, `List.subperm_iff`) and
`CslibFrontier.Computability.Circuit.Local` (`IsLocal.eq_of_isFixed` through the
ordered evaluation lemmas).

A layout's active uses inherit the bounds and occurrence indices of the
candidate graph. Completing a selected table on the full predecessor list
preserves its local equation and hence all values.
-/

@[expose] public section

namespace Obfuscation.Routing

private def gateUses {q : ℕ} (u v : Position q) (g : Gate v) : List (Incident q) :=
  (List.finRange g.arity).filterMap fun i =>
    let source := g.input i
    if source.position = u then some ⟨v, source.useIndex⟩ else none

private def usesAt {q n o : ℕ} (layout : Layout q n o) (u v : Position q) :
    List (Incident q) :=
  match layout.cell v with
  | .gate g => gateUses u v g
  | _ => []

private theorem mem_gateUses {q : ℕ} {u v : Position q} {g : Gate v} {edge : Incident q} :
    edge ∈ gateUses u v g ↔ ∃ i, (g.input i).position = u ∧ edge = ⟨v, (g.input i).useIndex⟩ := by
  simp only [gateUses, List.mem_filterMap, List.mem_finRange, true_and]
  refine exists_congr fun i => ?_
  by_cases hit : (g.input i).position = u <;> simp [hit, eq_comm]

private theorem mem_usesAt {q n o : ℕ} {layout : Layout q n o} {u v : Position q} {edge : Incident q}
    (mem : edge ∈ usesAt layout u v) :
    ∃ g : Gate v, layout.cell v = .gate g ∧ ∃ i, (g.input i).position = u ∧ edge = ⟨v, (g.input i).useIndex⟩ := by
  unfold usesAt at mem
  split at mem
  · rename_i g cell
    exact ⟨g, cell, mem_gateUses.1 mem⟩
  · simp at mem

theorem gate_input_position_injective {q : ℕ} {v : Position q} (g : Gate v) :
    Function.Injective fun i => (g.input i).position := by
  intro i j eq
  have pre := predecessors_ports v
  have e : g.input i = g.input j :=
    List.inj_on_of_nodup_map pre (List.get_mem _ _) (List.get_mem _ _) eq
  have unique := List.Nodup.of_map Incident.position pre
  exact (show StrictMono g.inputs from g.inOrder).injective (unique.injective_get e)

private theorem usesAt_nodup {q n o : ℕ} (layout : Layout q n o) (u v : Position q) :
    (usesAt layout u v).Nodup := by
  unfold usesAt
  split
  · rename_i g cell
    unfold gateUses
    apply (List.nodup_finRange _).filterMap
    intro i j e hi hj
    have hit (k) (h : e ∈ (if (g.input k).position = u then some ⟨v, (g.input k).useIndex⟩ else none)) :
        (g.input k).position = u := by
      split at h
      · assumption
      · simp at h
    exact gate_input_position_injective g ((hit i hi).trans (hit j hj).symm)
  · simp

theorem uses_nodup {q n o : ℕ} (layout : Layout q n o) (u : Position q) :
    (layout.uses u).Nodup := by
  change ((positions q).flatMap (usesAt layout u)).Nodup
  refine List.nodup_flatMap.2 ⟨fun v _ => usesAt_nodup layout u v, ?_⟩
  refine (positions_nodup q).imp ?_
  intro v w different
  apply List.disjoint_left.2
  intro edge hv hw
  obtain ⟨g, _, i, _, eqV⟩ := mem_usesAt hv
  obtain ⟨g', _, j, _, eqW⟩ := mem_usesAt hw
  exact different (congrArg Incident.position (eqV.symm.trans eqW))

theorem uses_subset_successors {q n o : ℕ} (layout : Layout q n o) (u : Position q) :
    layout.uses u ⊆ successors u := by
  intro edge h
  obtain ⟨v, _, mem⟩ := List.mem_flatMap.1 (show edge ∈ (positions q).flatMap (usesAt layout u) from h)
  obtain ⟨g, _, i, source, rfl⟩ := mem_usesAt mem
  have pred : g.input i ∈ predecessors v := List.get_mem _ _
  have rule := (predecessors_iff_edge (g.input i).position v (g.input i).useIndex).1
    (by simpa only using pred)
  exact (successors_iff_edge ..).2 (source ▸ rule)

/-- Every listed use comes from a specific gate argument slot. -/
theorem layout_use_input {q n o : ℕ} {layout : Layout q n o} {u : Position q} {edge : Incident q}
    (member : edge ∈ layout.uses u) : ∃ (g : Gate edge.position) (i : Fin g.arity),
    layout.cell edge.position = .gate g ∧ (g.input i).position = u := by
  obtain ⟨v, _, mem⟩ := List.mem_flatMap.1 (show edge ∈ (positions q).flatMap (usesAt layout u) from member)
  obtain ⟨g, hg, i, slot, eq⟩ := mem_usesAt mem
  cases eq
  exact ⟨g, i, hg, slot⟩

theorem layout_candidateUses {q n o : ℕ} (positive : 0 < q) (layout : Layout q n o) :
    layout.CandidateUses := by
  intro v
  have arity : (layout.cell v).arity ≤ 6 := by
    cases layout.cell v with
    | gate g => exact g.arity_le
    | _ => simp [Cell.arity]
  have subset := uses_subset_successors layout v
  obtain ⟨edges, perm, sublist⟩ := List.subperm_iff.1 ((uses_nodup layout v).subperm subset)
  have length : (layout.uses v).length ≤ (successors v).length :=
    sublist.length_le.trans_eq perm.length_eq
  have occurrence : ((layout.uses v).map Incident.useIndex).Nodup :=
    (sublist.map Incident.useIndex).nodup (((perm.map Incident.useIndex).nodup_iff).2 (successors_ports v).2)
  refine ⟨arity, length.trans (degree_table positive v).2.2.2, occurrence, ?_⟩
  intro edge mem
  have inSuccessors := subset mem
  have c : Candidate v edge.position := ⟨edge, inSuccessors, rfl⟩
  have rule := (successors_iff_edge v edge.position edge.useIndex).1 inSuccessors
  obtain ⟨offset, _, hit⟩ := (candidate_locality v edge.position c).2
  exact ⟨c, (useIndex_iff_edge ..).2 rule, offset, hit⟩

theorem completeCell_full {q n : ℕ} {v : Position q} (bound : (predecessors v).length ≤ 6)
    (cell : Cell n v) :
    match cell with
    | .input i => completeCell cell = .input i
    | other => ∃ g : Gate v, completeCell cell = .gate g ∧
        g.arity = (predecessors v).length ∧ (∀ i : Fin g.arity, (g.inputs i).val = i.val) ∧
        ∀ x args, g.table (args ∘ g.inputs) = other.tableOnCandidates x args := by
  cases cell
  · simp only [completeCell, dite_eq_left bound, Cell.tableOnCandidates]
    exact ⟨_, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  · simp only [completeCell, dite_eq_left bound, Cell.tableOnCandidates]
    exact ⟨_, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  · simp [completeCell, bound]
  · simp only [completeCell, dite_eq_left bound, Cell.tableOnCandidates]
    exact ⟨_, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem completeCell_value {q n : ℕ} {v : Position q} (cell : Cell n v)
    (x : def_bits n) (known : Position q → Bool) : (completeCell cell).value x known = cell.value x known := by
  unfold completeCell
  split
  · cases cell <;> rfl
  · rfl

theorem completedLayout_values {q n o : ℕ} (selected complete : Layout q n o)
    (completed : ∀ v, complete.cell v = completeCell (selected.cell v)) (x : def_bits n) :
    complete.values x = selected.values x := by
  let order := orderedCandidateGraph q
  let round := fun known v => (selected.cell v).value x known
  apply orderedRound_fixed_unique order round (cellValue_dependsOnEarlier order selected x)
  · funext v
    change (selected.cell v).value x (complete.values x) = complete.values x v
    rw [layoutValues_fixed order complete x v, completed, completeCell_value]
  · exact funext fun v => (layoutValues_fixed order selected x v).symm

end Obfuscation.Routing

end
