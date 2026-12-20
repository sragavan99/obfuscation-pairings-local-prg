module

public import Obfuscation.Lib.Routing.PlacementNodes

/-!
Outside Lean: `Mathlib.Data.List.Sort` (`List.insertionSort_cons`, `List.orderedInsert_cons`)
and Lean's `List.getElem?_eq_getElem`, `Array.size_replicate` and `List.foldlM_cons`.

The materialized computation cells read the two incoming ports in the prescribed
order. Empty sites keep the initial zero cell. The stored record of a node
provides both its selected prefix of ports and its Boolean semantics.
-/

@[expose] public section

namespace Obfuscation.Routing

abbrev computationAt {q : ℕ} (site : Site q) : Position q := ⟨.computation, site⟩
abbrev incomingAt {q : ℕ} (hq : 0 < bM q) (site : Site q) (a : Port) : Position q := ⟨.incoming ⟨0, hq⟩ a, site⟩

theorem compute_predecessors {q : ℕ} (hq : 0 < bM q) (site : Site q) :
    predecessors (computationAt site) = [⟨incomingAt hq site 0, 0⟩, ⟨incomingAt hq site 1, 0⟩] := by
  have order : (incomingAt hq site 0).number.val ≤ (incomingAt hq site 1).number.val := by
    change 3 * siteCount q + site.val ≤ 4 * siteCount q + site.val
    omega
  simp [predecessors, predecessorTable, hq, twoPorts, incidentOrder]
  exact order

theorem computePosition_info {q i : ℕ} {v : Position q} (run : computePosition q i = some v) :
    v.track = .computation ∧ v.site.val = i := by
  unfold computePosition at run
  split at run
  · obtain rfl := Option.some.inj run
    exact ⟨rfl, rfl⟩
  · contradiction

def PlacementOp.inputIndex {n : ℕ} : PlacementOp n → Option (Fin n)
  | .input i => some i
  | _ => none

def PlacementOp.interpret {n : ℕ} (x : def_bits n) (read : Port → Bool) : PlacementOp n → Bool
  | .input i => x i
  | .const bit => bit
  | .compute (.unary _ table) => table (read 0)
  | .compute (.binary _ _ table) => table (read 0) (read 1)
  | .copy | .output _ => read 0

structure PlacementCellLaw {q n : ℕ} (hq : 0 < bM q) (site : Site q) (op : PlacementOp n)
    (cell : Cell n (computationAt site)) : Prop where
  inputs : cell.inputAt = op.inputIndex
  gates : ∀ g, cell = .gate g → g.arity ≤ 2 ∧ ∀ i : Fin g.arity, (g.inputs i).val = i.val
  evaluates : ∀ x values, cell.value x values = op.interpret x (fun a => values (incomingAt hq site a))

private theorem prefix_at {q : ℕ} (hq : 0 < bM q) (site : Site q) (k : ℕ) (bound : k ≤ 2)
    (table : (Fin k → Bool) → Bool) :
    ∃ g : Gate (computationAt site), Gate.fromPrefix (computationAt site) k (by omega) table = some g ∧
      ∃ _eq : g.arity = k,
        (∀ i : Fin g.arity, (g.inputs i).val = i.val) ∧
        ∀ (n : ℕ) (x : def_bits n) (values : Position q → Bool),
          (Cell.gate g).value x values = table (fun i => values (incomingAt hq site (i.castLE bound))) := by
  let v := computationAt site
  have count : (predecessors v).length = 2 := by simp [v, compute_predecessors hq]
  have fits : k ≤ (predecessors v).length := by omega
  let g : Gate v := ⟨k, by omega, Fin.castLE fits, fun _ _ h => h, table⟩
  have run : Gate.fromPrefix v k (by omega) table = some g := by simp [Gate.fromPrefix, fits, g]
  have spot (i : Fin k) : (g.input i).position = incomingAt hq site (i.castLE bound) := by
    have listed := congrArg (fun xs : List (Incident q) => xs[i.val]?) (compute_predecessors hq site)
    have hi : i.val < (predecessors v).length := by omega
    have below : i.val < 2 := Nat.lt_of_lt_of_le i.isLt bound
    have cases : i.val = 0 ∨ i.val = 1 := by omega
    rcases cases with a | a
    · have entry : ([⟨incomingAt hq site 0, 0⟩, ⟨incomingAt hq site 1, 0⟩] : List (Incident q))[i.val]? =
          some ⟨incomingAt hq site 0, 0⟩ := by rw [a]; rfl
      rw [List.getElem?_eq_getElem hi, entry] at listed
      have eq : g.input i = ⟨incomingAt hq site 0, 0⟩ := Option.some.inj listed
      have port : i.castLE bound = (0 : Port) := Fin.ext a
      exact (congrArg Incident.position eq).trans (by rw [port])
    · have entry : ([⟨incomingAt hq site 0, 0⟩, ⟨incomingAt hq site 1, 0⟩] : List (Incident q))[i.val]? =
          some ⟨incomingAt hq site 1, 0⟩ := by rw [a]; rfl
      rw [List.getElem?_eq_getElem hi, entry] at listed
      have eq : g.input i = ⟨incomingAt hq site 1, 0⟩ := Option.some.inj listed
      have port : i.castLE bound = (1 : Port) := Fin.ext a
      exact (congrArg Incident.position eq).trans (by rw [port])
  refine ⟨g, run, rfl, fun _ => rfl, ?_⟩
  intro n x values
  change table (fun i => values ((g.input i).position)) = _
  exact congrArg table (funext fun i => congrArg values (spot i))

private theorem placementCellLaw_gate {q n k : ℕ} (hq : 0 < bM q) (site : Site q) (bound : k ≤ 2)
    (op : PlacementOp n) (table : (Fin k → Bool) → Bool)
    (build : op.cell (computationAt site) = ((Gate.fromPrefix (computationAt site) k (by omega) table).map Cell.gate))
    (noPublicInput : op.inputIndex = none)
    (interprets : ∀ x p, op.interpret x p = table (fun i => p (i.castLE bound))) :
    ∃ cell, op.cell (computationAt site) = some cell ∧ PlacementCellLaw hq site op cell := by
  obtain ⟨g, built, arity, pref, value⟩ := prefix_at hq site k bound table
  refine ⟨.gate g, by rw [build, built]; rfl, ⟨noPublicInput.symm, ?_, ?_⟩⟩
  · intro g' eq
    obtain rfl := Cell.gate.inj eq
    exact ⟨arity.trans_le bound, pref⟩
  · intro x values
    rw [value, interprets]

theorem placementCellLaw {q n : ℕ} (hq : 0 < bM q) (site : Site q) (op : PlacementOp n) :
    ∃ cell, op.cell (computationAt site) = some cell ∧ PlacementCellLaw hq site op cell := by
  cases op with
  | input i => exact ⟨.input i, rfl, ⟨rfl, (fun _ h => by cases h), fun _ _ => rfl⟩⟩
  | const b => exact ⟨.const b, rfl, ⟨rfl, (fun _ h => by cases h), fun _ _ => rfl⟩⟩
  | copy => exact placementCellLaw_gate hq site (k := 1) (by decide) .copy (fun bits => bits 0) rfl rfl (fun _ _ => rfl)
  | output u => exact placementCellLaw_gate hq site (k := 1) (by decide) (.output u) (fun bits => bits 0) rfl rfl (fun _ _ => rfl)
  | compute gate =>
    cases gate with
    | unary u table =>
      exact placementCellLaw_gate hq site (k := 1) (by decide) (.compute (.unary u table))
        (fun bits => table (bits 0)) rfl rfl (fun _ _ => rfl)
    | binary u v table =>
      exact placementCellLaw_gate hq site (k := 2) (by decide) (.compute (.binary u v table))
        (fun bits => table (bits 0) (bits 1)) rfl rfl (fun _ _ => rfl)

private theorem placementFold {q n : ℕ} (hq : 0 < bM q) (nodes : List (PlacementNode n)) (cells : CellArray q n)
    (size : cells.size = D q * siteCount q) (fits : ∀ a ∈ nodes, a.site < siteCount q)
    (consistent : ∀ a ∈ nodes, ∀ b ∈ nodes, a.site = b.site → a = b) :
    ∃ after, nodes.foldlM writePlacementNode cells = some after ∧ after.size = cells.size ∧
      (∀ a ∈ nodes, ∀ v : Position q, computePosition q a.site = some v →
        a.op.cell v = some (readCell after v)) ∧
      (∀ v : Position q, (∀ a ∈ nodes, computePosition q a.site ≠ some v) → readCell after v = readCell cells v) := by
  induction nodes generalizing cells with
  | nil => exact ⟨cells, rfl, rfl, by simp, by simp⟩
  | cons a rest ih =>
    let v : Position q := computationAt ⟨a.site, fits a List.mem_cons_self⟩
    have nodeAt : computePosition q a.site = some v := computePosition_at _
    obtain ⟨cell, ready, _⟩ := placementCellLaw hq v.site a.op
    have step : writePlacementNode cells a = some (storeCell cells v cell) := by
      rw [writePlacementNode, nodeAt]
      change (do let c ← a.op.cell v; pure (storeCell cells v c)) = _
      rw [ready]
      rfl
    obtain ⟨after, run, newSize, reads, preserves⟩ := ih (storeCell cells v cell) ((storeCell_size ..).trans size)
      (fun x mem => fits x (List.mem_cons_of_mem _ mem))
      (fun x hx y hy eq => consistent x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) eq)
    refine ⟨after, ?_, newSize.trans (storeCell_size ..), ?_, ?_⟩
    · rw [List.foldlM_cons, step]
      exact run
    · intro b mem w whereAt
      rcases List.mem_cons.1 mem with atHead | belongs
      · subst b
        have eq : w = v := Option.some.inj (whereAt.symm.trans nodeAt)
        subst w
        by_cases later : ∃ b ∈ rest, computePosition q b.site = some v
        · obtain ⟨b, hb, bAt⟩ := later
          have same := (computePosition_info nodeAt).2.symm.trans (computePosition_info bAt).2
          have eq := consistent a List.mem_cons_self b (List.mem_cons_of_mem _ hb) same
          exact eq ▸ reads b hb v bAt
        · rw [preserves v (fun b hb h => later ⟨b, hb, h⟩), read_storeCell size]
          exact ready
      · exact reads b belongs w whereAt
    · intro w noWrites
      have diff : v ≠ w := fun eq => noWrites a List.mem_cons_self (eq ▸ nodeAt)
      exact (preserves w (fun b hb => noWrites b (List.mem_cons_of_mem _ hb))).trans (read_storeCell_other cells cell diff)

structure PlacementCells {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (cells : CellArray q n) : Prop where
  size : cells.size = D q * siteCount q
  contains : ∀ a ∈ plan.nodes, ∀ v : Position q, computePosition q a.site = some v →
    a.op.cell v = some (readCell cells v)
  remaining : ∀ v : Position q, (∀ a ∈ plan.nodes, computePosition q a.site ≠ some v) → readCell cells v = .zero

theorem placementCells {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (hq : 0 < bM q) :
    ∃ cells, plan.nodes.foldlM writePlacementNode (Array.replicate (D q * siteCount q) none) = some cells ∧
      PlacementCells plan cells := by
  obtain ⟨cells, run, size, reads, remaining⟩ := placementFold hq plan.nodes (Array.replicate (D q * siteCount q) none)
    (by simp) (fun _ => plan.site_bound) (fun _ ha _ hb => plan.nodes_consistent ha hb)
  exact ⟨cells, run, ⟨size.trans (by simp), reads, fun v unused => (remaining v unused).trans (readCell_empty v)⟩⟩

end Obfuscation.Routing

end
