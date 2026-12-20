module

public import Obfuscation.Defs.Routing.Coloring
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Outside Lean: Lean's `Array.toList_modify`, `Array.toList_setIfInBounds`,
`List.length_flatMap` and the list and array fold equations.

Every adjacency inspection removes an entry from its list, except for the
check that closes a trail. The total inspected counters therefore grow only
with the number of stored occurrences and vertices.
-/

@[expose] public section

namespace Obfuscation.Routing

private def incidentMass (a : Array (List ℕ)) : ℕ :=
    (a.toList.map List.length).sum

private theorem mass_modify_le (a : Array (List ℕ)) (i edge : ℕ) :
    incidentMass (a.modify i (edge :: ·)) ≤ incidentMass a + 1 := by
  unfold incidentMass
  rw [Array.toList_modify]
  generalize xs : a.toList = as
  clear xs a
  induction as generalizing i with
  | nil => cases i <;> simp [List.modify]
  | cons l ls ih =>
    cases i
    · simp [List.modify]
      omega
    · rename_i i
      simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
      have := ih i
      omega

private theorem mass_set_le (a : Array (List ℕ)) (i : ℕ) (rest : List ℕ) :
    incidentMass (a.setIfInBounds i rest) + (a.getD i []).length ≤ incidentMass a + rest.length := by
  unfold incidentMass
  rw [Array.toList_setIfInBounds, Array.getD_eq_getD_getElem?]
  have gen (as : List (List ℕ)) (i : ℕ) :
      ((as.set i rest).map List.length).sum + (as[i]?.getD []).length ≤
        (as.map List.length).sum + rest.length := by
    induction as generalizing i with
    | nil => cases i <;> simp
    | cons l ls ih =>
      cases i
      · simp
        omega
      · rename_i i
        simp only [List.set_cons_succ, List.getElem?_cons_succ, List.map_cons, List.sum_cons]
        have := ih i
        omega
  simpa using gen a.toList i

private theorem takeUnused_account (colors : Array (Option Bool)) (entries : List ℕ) :
    let (rest, picked, visits) := takeUnused colors entries
    visits + rest.length = entries.length + if picked.isNone then 1 else 0 := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
    by_cases unused : (colors.getD entry none).isNone = true
    · simp only [takeUnused, unused, ite_true, Option.isNone_some, Bool.false_eq_true, ite_false, Nat.add_zero, List.length_cons]; omega
    · simp only [takeUnused, ite_eq_right unused]
      rcases next : takeUnused colors tail with ⟨rest, picked, visits⟩
      rw [next] at ih
      dsimp only at ih ⊢
      simp only [List.length_cons]
      omega

private theorem colorTrail_work (m : ℕ) (edges : PairEdges) (fuel cursor : ℕ) (nextColor : Bool)
    (state : EulerState) :
    let after := colorTrail m edges fuel cursor nextColor state
    after.inspected + incidentMass after.incident ≤ state.inspected + incidentMass state.incident + 1 := by
  induction fuel generalizing cursor nextColor state with
  | zero => simp [colorTrail]
  | succ fuel ih =>
    have accounting := takeUnused_account state.color (state.incident.getD cursor [])
    simp only [colorTrail]
    rcases step : takeUnused state.color (state.incident.getD cursor []) with ⟨rest, picked, visits⟩
    rw [step] at accounting
    have mass := mass_set_le state.incident cursor rest
    cases picked with
    | none =>
      simp only [Option.isNone_none, ite_true] at accounting
      change state.inspected + visits + incidentMass (state.incident.setIfInBounds cursor rest) ≤ _
      omega
    | some k =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Nat.add_zero] at accounting
      have work := ih (if cursor < m then m + (edges.getD k (0, 0)).2 else (edges.getD k (0, 0)).1)
        (!nextColor) ⟨state.incident.setIfInBounds cursor rest,
          state.color.setIfInBounds k (some nextColor), state.inspected + visits⟩
      exact work.trans (by
        change state.inspected + visits + incidentMass (state.incident.setIfInBounds cursor rest) + 1 ≤ _
        omega)

private theorem pairIncidence_mass (m : ℕ) (edges : PairEdges) :
    incidentMass (pairIncidence m edges) ≤ 2 * edges.size := by
  have fold (xs : List ((ℕ × ℕ) × ℕ)) (init : Array (List ℕ)) :
      incidentMass (xs.foldl (fun arr ((i, j), k) => (arr.modify i (k :: ·)).modify
        (m + j) (k :: ·)) init) ≤ incidentMass init + 2 * xs.length := by
    induction xs generalizing init with
    | nil => simp
    | cons edge rest ih =>
      obtain ⟨⟨i, j⟩, k⟩ := edge
      have left := mass_modify_le init i k
      have right := mass_modify_le (init.modify i (k :: ·)) (m + j) k
      have tail := ih ((init.modify i (k :: ·)).modify (m + j) (k :: ·))
      simp only [List.foldl_cons, List.length_cons]
      exact tail.trans (by omega)
  have mass : incidentMass (Array.replicate (2 * m) []) = 0 := by
    simp [incidentMass]
  unfold pairIncidence
  rw [← Array.foldl_toList]
  simpa [mass] using fold edges.zipIdx.toList (Array.replicate (2 * m) [])

theorem splitEven_work (m : ℕ) (edges : PairEdges) : (splitEven m edges).2 ≤ 2 * edges.size + 2 * m := by
  have visit (xs : List ℕ) (init : EulerState) :
      let after := xs.foldl (fun state cursor => colorTrail m edges (edges.size + 1) cursor false state) init
      after.inspected + incidentMass after.incident ≤ init.inspected + incidentMass init.incident + xs.length := by
    induction xs generalizing init with
    | nil => simp
    | cons cursor rest ih =>
      have one := colorTrail_work m edges (edges.size + 1) cursor false init
      have tail := ih (colorTrail m edges (edges.size + 1) cursor false init)
      simp only [List.foldl_cons, List.length_cons]
      omega
  have all := visit (List.range (2 * m)) ⟨pairIncidence m edges, Array.replicate edges.size none, 0⟩
  simp only [List.length_range, Nat.zero_add] at all
  have mass := pairIncidence_mass m edges
  dsimp only [splitEven, Prod.snd]
  omega

theorem padPairEdges_size_le (m : ℕ) (edges : PairEdges) :
    (padPairEdges m edges).size ≤ edges.size + 4 * m := by
  have deficit (counts : Array ℕ) : (pairDeficits m counts).length ≤ 4 * m := by
    unfold pairDeficits
    generalize sites : List.range m = xs
    rw [← List.length_range (n := m), sites]
    clear sites
    induction xs with
    | nil => simp
    | cons a tail ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons]
      omega
  simp only [padPairEdges, Array.size_append, List.size_toArray, List.length_zip]
  exact Nat.add_le_add_left ((Nat.min_le_left _ _).trans (deficit _)) _

private theorem colorChild_work (m : ℕ) (padded : PairEdges) (firstColor : Array (Option Bool))
    (child : Bool) (colors : Array ℕ) :
    (colorChild m padded firstColor child colors).2 ≤ 2 * padded.size + 2 * m := by
  have part : (colorPart padded firstColor child).size ≤ padded.size := by
    simpa [colorPart] using Array.size_filter_le (xs := padded.zipIdx)
      (p := fun (_, i) => firstColor.getD i none == some child)
  have work := splitEven_work m ((colorPart padded firstColor child).map Prod.fst)
  simp only [Array.size_map] at work
  rcases result : splitEven m ((colorPart padded firstColor child).map Prod.fst) with ⟨port, visits⟩
  rw [result] at work
  simp only [colorChild, result]
  omega

theorem colorPairs_work (m : ℕ) (edges : PairEdges) :
    (colorPairs m edges).2 ≤ 2240 * (edges.size + m + 1) := by
  let padded := padPairEdges m edges
  let first := splitEven m padded
  let low := colorChild m padded first.1 false (Array.replicate edges.size 0)
  let high := colorChild m padded first.1 true low.1
  have paddedSize := padPairEdges_size_le m edges
  have firstWork := splitEven_work m padded
  have lowWork := colorChild_work m padded first.1 false (Array.replicate edges.size 0)
  have highWork := colorChild_work m padded first.1 true low.1
  change 64 * (m + padded.size + first.2 + low.2 + high.2 + 1) ≤ _
  change padded.size ≤ _ at paddedSize
  change first.2 ≤ _ at firstWork
  change low.2 ≤ _ at lowWork
  change high.2 ≤ _ at highWork
  omega

end Obfuscation.Routing

end
