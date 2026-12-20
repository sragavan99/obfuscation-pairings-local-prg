module

public import Obfuscation.Lib.Routing.SourceRouting
public import Obfuscation.Lib.Routing.FrameWork

/-!
Outside Lean: `Mathlib.Logic.Relation` (`Relation.TransGen.trans_induction_on`),
`Mathlib.Data.List.Perm.Subperm` (`List.Nodup.subperm`), and Lean's
`List.mem_singleton`, `List.length_singleton` and `Option.bind_eq_some_iff`.

Once placement satisfies its node equations on the requested wires, the
routing port paths and constructed copy cells give those equations in the routing
layout. Full tables preserve each position's value.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)
open Relation (TransGen)

/-- The placed circuit, before its requests are routed through the public tracks. -/
structure PlacementMatches {q n o : ℕ} (C : NormalCircuit n o) (fits : o ≤ siteCount q)
    (cells : CellArray q n) (requests : Array WireDemand) : Prop where
  size : cells.size = D q * siteCount q
  forward : ForwardDemands (siteCount q) requests.toList
  inputAt : ∀ v : Position q,
    (readCell cells v).inputAt = if v.track = .computation then C.inputs[v.site.val]? else none
  gatePrefix : ∀ (v : Position q) (g : Gate v), v.track = .computation → readCell cells v = .gate g →
    g.arity ≤ 2 ∧ (∀ i : Fin g.arity, (g.inputs i).val = i.val)
  unusedPorts : ∀ v : Position q, v.track ≠ .computation → readCell cells v = .zero
  evaluates : ∀ (hq : 0 < bM q) (x : def_bits n) (values : Position q → Bool),
    (∀ v : Position q, v.track = .computation → values v = (readCell cells v).value x values) →
    (∀ w ∈ requests.toList, ∀ u v : Position q, computePosition q (w.source / 2) = some u →
      framePort ⟨0, hq⟩ 0 w.target false = some v → values v = values u) →
    ∀ j, values (outputPosition fits j) = C.eval x j

private theorem materialized_compute {q n : ℕ} {cells : CellArray q n} {routing : PortRouting q}
    {hq : 0 < bM q} {requests : Array WireDemand} {v : Position q} {cell : Cell n v}
    (routed : DemandRoutes hq requests routing) (materialized : CellMaterialized cells routing v cell)
    (computation : v.track = .computation) : cell = readCell cells v := by
  unfold CellMaterialized at materialized
  split at materialized
  · exact materialized
  · rename_i u somePred
    exact (routed.noComputationHead u v somePred computation).elim

private theorem materialized_edge {q n : ℕ} {cells : CellArray q n} {routing : PortRouting q}
    {u v : Position q} {cell : Cell n v} (materialized : CellMaterialized cells routing v cell)
    (edge : routing.Edge u v) : ∃ g, cell = .gate g ∧ CopyGate u g := by
  unfold CellMaterialized at materialized
  rw [show routing.previous.getD v.number.val none = some u from edge] at materialized
  exact materialized

private theorem materialized_value {q n o : ℕ} {layout : Layout q n o} {cells : CellArray q n} {routing : PortRouting q}
    (built : ∀ v, CellMaterialized cells routing v (layout.cell v)) (x : def_bits n)
    {u v : Position q} (path : TransGen routing.Edge u v) : layout.values x v = layout.values x u := by
  induction path using TransGen.trans_induction_on with
  | single edge =>
    obtain ⟨g, gate, copy⟩ := materialized_edge (built _) edge
    rw [layoutValues_fixed (orderedCandidateGraph q) layout x, gate]
    exact copy.value x (layout.values x)
  | trans p q ihP ihQ => exact ihQ.trans ihP

private theorem candidate_into_compute {q : ℕ} (hq : 0 < bM q) {u v : Position q}
    (edge : Candidate u v) (compute : v.track = .computation) : ∃ p : Port, u.track = .incoming ⟨0, hq⟩ p := by
  obtain ⟨i, rule⟩ := (candidate_iff_edge ..).1 edge
  cases v with
  | mk kind y =>
    dsimp at compute
    subst kind
    cases rule
    exact ⟨_, rfl⟩

private theorem materialized_use_stored {q n o : ℕ} {C : NormalCircuit n o} {fits : o ≤ siteCount q}
    {cells : CellArray q n} {requests : Array WireDemand} {routing : PortRouting q} {layout : Layout q n o}
    (placed : PlacementMatches C fits cells requests) (built : ∀ v, CellMaterialized cells routing v (layout.cell v))
    {u : Position q} {edge : Incident q} (mem : edge ∈ layout.uses u) (port : edge.position.track ≠ .computation) :
    routing.Edge u edge.position := by
  obtain ⟨g, i, isGate, atSlot⟩ := layout_use_input mem
  have stored := built edge.position
  unfold CellMaterialized at stored
  cases prev : routing.previous.getD edge.position.number.val none with
  | none =>
    rw [prev, placed.unusedPorts _ port] at stored
    rw [isGate] at stored
    cases stored
  | some source =>
    rw [prev] at stored
    obtain ⟨copy, eq, copied⟩ := stored
    rw [isGate] at eq
    have same := Cell.gate.inj eq
    subst g
    have h : source = u := (copied.reads i).symm.trans atSlot
    exact h ▸ prev

private theorem materialized_fanout {q n o : ℕ} {C : NormalCircuit n o} {fits : o ≤ siteCount q}
    {cells : CellArray q n} {requests : Array WireDemand} {routing : PortRouting q} {layout : Layout q n o}
    (positive : 0 < q) (hq : 0 < bM q) (placed : PlacementMatches C fits cells requests)
    (routed : DemandRoutes hq requests routing) (built : ∀ v, CellMaterialized cells routing v (layout.cell v)) :
    ∀ u, (layout.uses u).length ≤ 2 := by
  intro u
  have len : (layout.uses u).length ≤ (successors u).length :=
    ((uses_nodup layout u).subperm (uses_subset_successors layout u)).length_le
  have out := (degree_table positive u).2.1
  by_cases computation : u.track = .computation
  · rw [out, expectedOutDegree, computation] at len
    exact len
  by_cases zero : ∃ p : Port, u.track = .incoming ⟨0, hq⟩ p
  · obtain ⟨p, track⟩ := zero
    rw [out, expectedOutDegree, track] at len
    change (layout.uses u).length ≤ 1 at len
    exact len.trans (by decide)
  have view := (layout_candidateUses positive layout u).2.2.2
  have unique (e e' : Incident q) (mem : e ∈ layout.uses u) (mem' : e' ∈ layout.uses u) : e = e' := by
    have first := view e mem
    have second := view e' mem'
    have routes (a : Incident q) (ma : a ∈ layout.uses u) : routing.Edge u a.position :=
      materialized_use_stored placed built ma (fun comp => zero (candidate_into_compute hq (view a ma).1 comp))
    have head := routed.onePortContinuation u e.position e'.position computation (routes e mem) (routes e' mem')
    have index := Option.some.inj (first.2.1.symm.trans (head ▸ second.2.1))
    cases e
    cases e'
    cases head
    cases index
    rfl
  cases h : layout.uses u with
  | nil => simp
  | cons e rest =>
    have sub : layout.uses u ⊆ [e] := by
      intro edge mem
      exact List.mem_singleton.2 (unique edge e mem (by rw [h]; exact List.mem_cons_self))
    have le := ((uses_nodup layout u).subperm sub).length_le
    rw [h] at le
    simp only [List.length_singleton] at le
    exact le.trans (by decide)

private theorem compilationMatches {q n o : ℕ} {C : NormalCircuit n o} {fits : o ≤ siteCount q}
    {cells selected complete : CellArray q n} {requests : Array WireDemand} {routing : PortRouting q}
    (positive : 0 < q) (hq : 0 < bM q) (placed : PlacementMatches C fits cells requests)
    (placedRun : placeCircuit C fits = some (cells, requests)) (routed : DemandRoutes hq requests routing)
    (render : ∀ v, CellMaterialized cells routing v (readCell selected v) ∧
      readCell complete v = completeCell (readCell selected v)) (work : ℕ) :
    CompilationMatches C fits (Compilation.mk ⟨readCell selected, outputPosition fits⟩
      ⟨readCell complete, outputPosition fits⟩ work) := by
  let layout : Layout q n o := ⟨readCell selected, outputPosition fits⟩
  let full : Layout q n o := ⟨readCell complete, outputPosition fits⟩
  have built (v : Position q) : CellMaterialized cells routing v (layout.cell v) := (render v).1
  have joined (v : Position q) (h : v.track = .computation) : layout.cell v = readCell cells v :=
    materialized_compute routed (built v) h
  have fixed (x : def_bits n) : full.values x = layout.values x :=
    completedLayout_values layout full (fun v => (render v).2) x
  refine ⟨layout_candidateUses positive layout, layout_candidateUses positive full, ⟨rfl, rfl⟩, ?_,
    ⟨cells, requests, placedRun, joined⟩, ?_, ?_, ?_, ?_, fixed⟩
  · intro x
    have sel : layout.eval x = C.eval x := by
      funext j
      change layout.values x (outputPosition fits j) = _
      apply placed.evaluates hq x (layout.values x) _ _ j
      · intro v track
        rw [layoutValues_fixed (orderedCandidateGraph q) layout x, joined v track]
      · intro w mem u v atSource atTarget
        obtain ⟨a, b, source, target, path⟩ := routed.request w mem
        have eqA := Option.some.inj (source.symm.trans atSource)
        have eqB := Option.some.inj (target.symm.trans atTarget)
        subst a b
        exact materialized_value built x path
    refine ⟨sel, ?_⟩
    funext j
    exact (congrFun (fixed x) (outputPosition fits j)).trans (congrFun sel j)
  · intro v
    change (layout.cell v).inputAt = _
    by_cases computation : v.track = .computation
    · rw [joined v computation]
      exact placed.inputAt v
    unfold CellMaterialized at built
    have info := built v
    split at info
    · rw [info]
      exact placed.inputAt v
    · obtain ⟨g, hg, _⟩ := info
      simp [hg, Cell.inputAt, computation]
  · intro v
    change (layout.cell v).arity ≤ 2 ∧ (layout.uses v).length ≤ 2
    refine ⟨?_, materialized_fanout positive hq placed routed built v⟩
    by_cases compute : v.track = .computation
    · rw [joined v compute]
      cases h : readCell cells v with
      | zero | const | input => simp [Cell.arity]
      | gate g => exact (placed.gatePrefix v g compute h).1
    have info := built v
    unfold CellMaterialized at info
    split at info
    · simp [info, placed.unusedPorts v compute, Cell.arity]
    · obtain ⟨g, eq, copy⟩ := info
      simp [eq, Cell.arity, copy.one]
  · intro v
    change (match v.track, layout.cell v with
      | .computation, .gate g => ∀ i : Fin g.arity, (g.inputs i).val = i.val
      | .computation, _ => True
      | _, .zero => True
      | _, .gate g => ∃ h : g.arity = 1, ∀ args, g.table args = args ⟨0, by omega⟩
      | _, _ => False)
    by_cases compute : v.track = .computation
    · rw [compute, joined v compute]
      cases h : readCell cells v with
      | zero | const | input => trivial
      | gate g => exact (placed.gatePrefix v g compute h).2
    · have info := built v
      unfold CellMaterialized at info
      split at info
      · rw [info, placed.unusedPorts v compute]
        cases v.track <;> trivial
      · obtain ⟨g, eq, copy⟩ := info
        rw [eq]
        cases track : v.track
        · exact (compute track).elim
        all_goals exact ⟨copy.one, copy.table⟩
  · intro v
    have result := completeCell_full ((degree_table positive v).2.2.1) (layout.cell v)
    change (match layout.cell v with
      | .input i => full.cell v = .input i
      | cell => ∃ g : Gate v, full.cell v = .gate g ∧ g.arity = (predecessors v).length ∧
          (∀ i : Fin g.arity, (g.inputs i).val = i.val) ∧
          ∀ x args, g.table (args ∘ g.inputs) = cell.tableOnCandidates x args)
    have completeEq : full.cell v = completeCell (layout.cell v) := (render v).2
    rw [completeEq]
    exact result

/-- The full compiler is correct given the placement pass's exact layout and wire equations. -/
theorem compile_of_placement {q n o : ℕ} (positive : 0 < q) (C : NormalCircuit n o)
    (fits : o ≤ siteCount q) {cells : CellArray q n} {requests : Array WireDemand}
    (placedRun : placeCircuit C fits = some (cells, requests)) (placement : PlacementMatches C fits cells requests) :
    ∃ compiled : Compilation q n o, compile q C = some compiled ∧ CompilationMatches C fits compiled ∧
      compiled.wordWork ≤ 15360 * (siteCount q * bM q + C.size) := by
  have hq : 0 < bM q := by change 0 < 2 * q; omega
  have check := (forwardMatching_iff requests).2 placement.forward
  obtain ⟨routed, routing, runFrame, runSource, routes⟩ := routeDemands_spec hq requests placement.forward
  obtain ⟨selected, complete, runWrite, built⟩ := writeLayout_spec cells routing placement.size routes.candidate
  let work := routing.wordWork + 512 * ((positions q).length + requests.size + C.size + siteCount q)
  let compiled : Compilation q n o := ⟨⟨readCell selected, outputPosition fits⟩,
    ⟨readCell complete, outputPosition fits⟩, work⟩
  have run : compile q C = some compiled := by
    rw [compile, dite_eq_left hq, dite_eq_left fits]
    refine Option.bind_eq_some_iff.2 ⟨(cells, requests), placedRun, ?_⟩
    change (if forwardMatching (siteCount q) requests then _ else none) = _
    rw [ite_eq_left check]
    exact Option.bind_eq_some_iff.2 ⟨routed, runFrame, Option.bind_eq_some_iff.2
      ⟨routing, runSource, Option.bind_eq_some_iff.2 ⟨(selected, complete), runWrite, rfl⟩⟩⟩
  exact ⟨compiled, run, compilationMatches positive hq placement placedRun routes built work, compile_work C run⟩

end Obfuscation.Routing

end
