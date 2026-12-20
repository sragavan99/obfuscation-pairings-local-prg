module

public import Obfuscation.Lib.Routing.PlacementEvaluation

/-!
Outside Lean: Lean's `Array.getElem?_eq_getElem`, `Array.getElem?_eq_none`
and `Option.bind_eq_some_iff`.

The concrete placement pass yields exactly the computation roots, copy
sites and output sites. Only the referenced input roots read public
inputs, and the wire list is a forward matching satisfying the placed
computation's output equations.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

private theorem PlacementCells.input_at_computation {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {cells : CellArray q n} (placed : PlacementCells plan cells) (hq : 0 < bM q) (site : Site q) :
    (readCell cells (computationAt site)).inputAt = C.inputs[site.val]? := by
  by_cases input : site.val < C.inputs.size
  · have source : site.val < C.sourceCount := input.trans_le (Nat.le_add_right _ _)
    let i : Fin C.wireCount := ⟨site.val, source.trans_le (Nat.le_add_right _ _)⟩
    have root : plan.rootSite i = site := Fin.ext (plan.input_root_site source)
    have publicInput := (placed.law_at hq (plan.root_mem i)).inputs
    change (readCell cells (computationAt (plan.rootSite i))).inputAt =
      (placementRoot C plan.location i).op.inputIndex at publicInput
    rw [root, placementRoot_input C plan.location i input] at publicInput
    rw [Array.getElem?_eq_getElem input]
    exact publicInput
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt input)]
  by_cases written : ∃ node ∈ plan.nodes, computePosition q node.site = some (computationAt site)
  · obtain ⟨node, mem, whereAt⟩ := written
    have atSite : plan.nodeSite mem = site := Fin.ext (computePosition_info whereAt).2.symm
    have cell := (placed.law_at hq mem).inputs
    rw [atSite] at cell
    refine cell.trans ?_
    rcases plan.node_cases mem with ⟨i, rfl⟩ | ⟨i, j, hj, rfl⟩ | ⟨j, rfl⟩
    · have outside : ¬i.val < C.inputs.size := by
        intro small
        have source : i.val < C.sourceCount := small.trans_le (Nat.le_add_right _ _)
        have atInput : (plan.location i).root = site.val := congrArg Fin.val atSite
        rw [plan.input_root_site source] at atInput
        exact input (atInput ▸ small)
      simp only [placementRoot, dite_eq_right outside]
      split <;> rfl
    · rfl
    · rfl
  · rw [placed.remaining _ (fun node mem h => written ⟨node, mem, h⟩)]
    rfl

private theorem PlacementCells.inputs {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {cells : CellArray q n} (placed : PlacementCells plan cells) (hq : 0 < bM q)
    (v : Position q) :
    (readCell cells v).inputAt = if v.track = .computation then C.inputs[v.site.val]? else none := by
  by_cases computation : v.track = .computation
  · rw [ite_eq_left computation]
    cases v with
    | mk track site =>
      change track = .computation at computation
      subst track
      exact placed.input_at_computation hq site
  · rw [ite_eq_right computation, placed.unused_ports v computation]
    rfl

theorem placeCircuit_spec {q n o : ℕ} (hq : 0 < bM q) (C : NormalCircuit n o)
    (formed : C.WellFormed) (enough : C.siteDemand ≤ siteCount q) :
    ∃ (fits : o ≤ siteCount q) (cells : CellArray q n) (requests : Array WireDemand),
      placeCircuit C fits = some (cells, requests) ∧ PlacementMatches C fits cells requests := by
  obtain ⟨plan, allocated⟩ := PlacementPlan.forCircuit C enough
  obtain ⟨cells, writeCells, stored⟩ := placementCells plan hq
  obtain ⟨assigned, assignReads, wires⟩ := plan.assign formed
  have placedRun : placeCircuit C plan.fits = some (cells, assigned.wires) := by
    rw [placeCircuit, allocated]
    simp only [ite_eq_right (Nat.not_lt.2 plan.enough), dite_eq_left plan.length]
    refine Option.bind_eq_some_iff.2 ⟨cells, writeCells, ?_⟩
    exact Option.bind_eq_some_iff.2 ⟨assigned, assignReads, rfl⟩
  refine ⟨plan.fits, cells, assigned.wires, placedRun, ⟨stored.size, wires.symm ▸ plan.forward formed,
    stored.inputs hq, fun v g _ => stored.gate_prefix hq v g, stored.unused_ports, ?_⟩⟩
  intro hq' x known evaluates follows j
  have eval : PlacedEvaluation plan hq' cells x known :=
    ⟨evaluates, by simpa only [wires] using follows⟩
  exact eval.outputs stored formed j

end Obfuscation.Routing

end
