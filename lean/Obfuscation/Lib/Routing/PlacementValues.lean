module

public import Obfuscation.Lib.Routing.PlacementCells
public import Obfuscation.Lib.Routing.PlacementWires

/-!
Outside Lean: Lean's `Fin.ext`, `Nat.div_add_mod` and natural-number induction.

The placed-cell equations and the incoming wire equations propagate each
source's value along its copies. Each routed computation read therefore
receives the value of the root of the original wire.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

abbrev PlacementPlan.nodeSite {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {node : PlacementNode n} (mem : node ∈ plan.nodes) : Site q :=
  ⟨node.site, plan.site_bound mem⟩

abbrev PlacementPlan.rootSite {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) : Site q :=
  plan.nodeSite (plan.root_mem i)

abbrev PlacementPlan.copySite {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) {j : ℕ} (bound : j < (plan.location i).copyCount) : Site q :=
  plan.nodeSite (plan.copy_mem i j bound)

theorem PlacementCells.law_at {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {cells : CellArray q n} (placed : PlacementCells plan cells) (hq : 0 < bM q)
    {node : PlacementNode n} (mem : node ∈ plan.nodes) :
    PlacementCellLaw hq (plan.nodeSite mem) node.op (readCell cells (computationAt (plan.nodeSite mem))) := by
  obtain ⟨cell, built, law⟩ := placementCellLaw hq (plan.nodeSite mem) node.op
  have stored := placed.contains node mem _ (computePosition_at (plan.site_bound mem))
  rw [built] at stored
  exact Option.some.inj stored ▸ law

theorem PlacementCells.unused_ports {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {cells : CellArray q n} (placed : PlacementCells plan cells) (v : Position q)
    (notCompute : v.track ≠ .computation) : readCell cells v = .zero :=
  placed.remaining v (fun _ _ h => notCompute (computePosition_info h).1)

theorem PlacementCells.gate_prefix {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {cells : CellArray q n} (placed : PlacementCells plan cells) (hq : 0 < bM q)
    (v : Position q) (g : Gate v) (isGate : readCell cells v = .gate g) :
    g.arity ≤ 2 ∧ ∀ i : Fin g.arity, (g.inputs i).val = i.val := by
  by_cases written : ∃ node ∈ plan.nodes, computePosition q node.site = some v
  · obtain ⟨node, mem, atV⟩ := written
    have same := Option.some.inj (atV.symm.trans (computePosition_at (plan.site_bound mem)))
    subst v
    exact (placed.law_at hq mem).gates g isGate
  · rw [placed.remaining v (fun node mem atV => written ⟨node, mem, atV⟩)] at isGate
    cases isGate

private theorem framePort_incoming_at {q : ℕ} (hq : 0 < bM q) (y : Site q) (a : Port) :
    framePort ⟨0, hq⟩ 0 (2 * y.val + a.val) false = some (incomingAt hq y a) := by
  have port : (2 * y.val + a.val) % 2 = a.val := by have := a.isLt; omega
  have address : frameAddress 0 0 (2 * y.val + a.val) = y.val := by
    simp [frameAddress]
    have := a.isLt
    omega
  have fit : frameAddress 0 0 (2 * y.val + a.val) < siteCount q := address.symm ▸ y.isLt
  rw [framePort_at _ _ _ false fit, Option.some.injEq]
  exact congrArg₂ (fun (p : Port) (z : Site q) => incomingAt hq z p) (Fin.ext port) (Fin.ext address)

structure PlacedEvaluation {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (hq : 0 < bM q)
    (cells : CellArray q n) (x : def_bits n) (values : Position q → Bool) : Prop where
  computes : ∀ v : Position q, v.track = .computation → values v = (readCell cells v).value x values
  follows : ∀ w ∈ plan.wires, ∀ u v : Position q, computePosition q (w.source / 2) = some u →
    framePort ⟨0, hq⟩ 0 w.target false = some v → values v = values u

theorem PlacedEvaluation.node_value {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) (placed : PlacementCells plan cells)
    {node : PlacementNode n} (mem : node ∈ plan.nodes) :
    values (computationAt (plan.nodeSite mem)) =
      node.op.interpret x (fun a => values (incomingAt hq (plan.nodeSite mem) a)) :=
  (eval.computes _ rfl).trans ((placed.law_at hq mem).evaluates x values)

private theorem PlacedEvaluation.follows_slots {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) {wire : WireDemand} (mem : wire ∈ plan.wires)
    (source target : Site q) (port : Port) (atSource : wire.source / 2 = source.val)
    (atTarget : wire.target = 2 * target.val + port.val) :
    values (incomingAt hq target port) = values (computationAt source) := by
  exact eval.follows wire mem _ _ (by rw [atSource]; exact computePosition_at source.isLt)
    (by rw [atTarget]; exact framePort_incoming_at hq target port)

private theorem PlacedEvaluation.copy_value {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) (placed : PlacementCells plan cells)
    (i : Fin C.wireCount) (j : ℕ) (bound : j < (plan.location i).copyCount) :
    values (computationAt (plan.copySite i bound)) = values (computationAt (plan.rootSite i)) := by
  have copied : values (computationAt (plan.copySite i bound)) = values (incomingAt hq (plan.copySite i bound) 0) :=
    eval.node_value placed (plan.copy_mem i j bound)
  have chain : chainDemand (plan.location i) j ∈ plan.wires := List.mem_append.2 (Or.inl (plan.chain_mem i bound))
  refine copied.trans ?_
  cases j with
  | zero =>
    apply eval.follows_slots chain (plan.rootSite i) (plan.copySite i bound) 0
    · change (2 * (plan.location i).root + 1) / 2 = (plan.location i).root
      omega
    · rfl
  | succ j =>
    have earlier : j < (plan.location i).copyCount := by omega
    refine (eval.follows_slots chain (plan.copySite i earlier) (plan.copySite i bound) 0 ?_ ?_).trans ?_
    · change (2 * ((plan.location i).firstCopy + j) + 1) / 2 = (plan.location i).firstCopy + j
      omega
    · rfl
    · exact copy_value eval placed i j earlier

theorem PlacedEvaluation.read_value {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) (placed : PlacementCells plan cells)
    (i : Fin C.wireCount) (site : Site q) (port : Port)
    (mem : (i.val, 2 * site.val + port.val) ∈ plan.reads) :
    values (incomingAt hq site port) = values (computationAt (plan.rootSite i)) := by
  obtain ⟨ordinal, wire⟩ := plan.wire_for_read i mem
  have allocated := dataSlot_allocated (plan.location i) ordinal
  rcases allocated with root | ⟨lo, hi⟩
  · exact eval.follows_slots wire (plan.rootSite i) site port root rfl
  · let j := (plan.location i).slotForDemand ordinal / 2 - (plan.location i).firstCopy
    have bound : j < (plan.location i).copyCount := by
      unfold j allocationEnd at *
      omega
    have atCopy : (plan.location i).slotForDemand ordinal / 2 = (plan.copySite i bound).val := by
      change (plan.location i).slotForDemand ordinal / 2 = (plan.location i).firstCopy + j
      unfold j
      omega
    exact (eval.follows_slots wire (plan.copySite i bound) site port atCopy rfl).trans
      (eval.copy_value placed i j bound)

end Obfuscation.Routing

end
