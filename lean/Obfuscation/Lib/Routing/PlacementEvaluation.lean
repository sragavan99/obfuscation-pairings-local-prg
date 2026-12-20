module

public import Obfuscation.Lib.Routing.PlacementValues
public import Obfuscation.Lib.Routing.NormalEvaluation

/-!
Outside Lean: Lean's `Array.getElem_append_left`, `Array.getElem_append_right`
and `List.mem_of_getElem?`.

The computation roots satisfy the equations of the normalized circuit.
The output copies read their designated roots, so the placed values compute
the original ordered outputs.
-/

@[expose] public section

namespace Obfuscation.Routing

private def rootValue {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (values : Position q → Bool) (w : ℕ) : Bool :=
  if h : w < C.wireCount then values (computationAt (plan.rootSite ⟨w, h⟩)) else false

private theorem rootValue_at {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (values : Position q → Bool) (i : Fin C.wireCount) :
    rootValue plan values i.val = values (computationAt (plan.rootSite i)) := by
  rw [rootValue, dite_eq_left i.isLt]

private theorem placedSources {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) (placed : PlacementCells plan cells) :
    ∀ w < C.sourceCount, ((C.inputs.map x) ++ #[false, true]).getD w false = rootValue plan values w := by
  intro w bound
  let i : Fin C.wireCount := ⟨w, bound.trans_le (Nat.le_add_right _ _)⟩
  let starting := (C.inputs.map x) ++ #[false, true]
  have starts : starting.size = C.sourceCount := by simp [starting, NormalCircuit.sourceCount]
  have present : w < starting.size := starts.symm ▸ bound
  change starting.getD w false = rootValue plan values i.val
  rw [rootValue_at, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem present, Option.getD_some]
  have node := eval.node_value placed (plan.root_mem i)
  change values (computationAt (plan.rootSite i)) =
    (placementRoot C plan.location i).op.interpret x (fun a => values (incomingAt hq (plan.rootSite i) a)) at node
  by_cases input : w < C.inputs.size
  · have op := congrArg PlacementNode.op (placementRoot_input C plan.location i input)
    rw [op] at node
    exact ((Array.getElem_append_left (by simpa using input)).trans (Array.getElem_map ..)).trans node.symm
  · have op := congrArg PlacementNode.op (placementRoot_const C plan.location i (Nat.le_of_not_lt input) bound)
    rw [op] at node
    have entry : starting[w] = (w == C.inputs.size + 1) := by
      have ge : (C.inputs.map x).size ≤ w := by simpa using Nat.le_of_not_lt input
      refine (Array.getElem_append_right (xs := C.inputs.map x) (ys := #[false, true]) (h := present) ge).trans ?_
      have near : w = C.inputs.size ∨ w = C.inputs.size + 1 := by
        unfold NormalCircuit.sourceCount at bound
        omega
      rcases near with zero | one
      · subst w
        simp
      · subst w
        simp
    exact entry.trans node.symm

private theorem placedGates {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) (placed : PlacementCells plan cells) (formed : C.WellFormed)
    (j : Fin C.gates.size) :
    rootValue plan values (C.sourceCount + j.val) = C.gates[j].eval (rootValue plan values) := by
  let i := j.natAdd C.sourceCount
  have own : rootValue plan values (C.sourceCount + j.val) = values (computationAt (plan.rootSite i)) :=
    rootValue_at plan values i
  have readAt (port : Port) (w : ℕ) (arg : C.gates[j].arguments[port.val]? = some w) :
      values (incomingAt hq (plan.rootSite i) port) = rootValue plan values w := by
    have before := formed.2.2.1 j w (List.mem_of_getElem? arg)
    let source : Fin C.wireCount := ⟨w, before.trans (Nat.add_lt_add_left j.isLt _)⟩
    exact (eval.read_value placed source (plan.rootSite i) port (plan.gate_read j port arg)).trans
      (rootValue_at plan values source).symm
  have gate := eval.node_value placed (plan.gate_mem j)
  change values (computationAt (plan.rootSite i)) =
    (PlacementOp.compute (N := n) C.gates[j]).interpret x (fun a => values (incomingAt hq (plan.rootSite i) a)) at gate
  rw [own, gate]
  cases h : C.gates[j] with
  | unary arg table =>
    simp only [PlacementOp.interpret, NormalGate.eval]
    exact congrArg table (readAt 0 arg (by rw [h]; rfl))
  | binary left right table =>
    simp only [PlacementOp.interpret, NormalGate.eval]
    exact congrArg₂ table (readAt 0 left (by rw [h]; rfl)) (readAt 1 right (by rw [h]; rfl))

theorem PlacedEvaluation.outputs {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {hq : 0 < bM q} {cells : CellArray q n} {x : def_bits n} {values : Position q → Bool}
    (eval : PlacedEvaluation plan hq cells x values) (placed : PlacementCells plan cells) (formed : C.WellFormed)
    (j : Fin o) : values (outputPosition plan.fits j) = C.eval x j := by
  let source : Fin C.wireCount := ⟨C.output j, formed.2.2.2 j⟩
  have normalized := C.values_matches formed x (rootValue plan values)
    (placedSources eval placed) (placedGates eval placed formed) source.val source.isLt
  have copied : values (outputPosition plan.fits j) = values (incomingAt hq (outputPosition plan.fits j).site 0) :=
    eval.node_value placed (plan.output_mem j)
  exact copied.trans ((eval.read_value placed source (outputPosition plan.fits j).site 0 (plan.output_read j)).trans
    ((rootValue_at plan values source).symm.trans normalized.symm))

end Obfuscation.Routing

end
