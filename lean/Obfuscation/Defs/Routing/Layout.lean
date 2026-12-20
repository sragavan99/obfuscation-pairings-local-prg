module

public import Obfuscation.Defs.Routing.Network
public import Obfuscation.Defs.Circuits

/-!
Provenance: new-here — `def:routing-network` and `lem:routing`.

Each position is unused, a constant, an input at an original index, or a gate
with at most six inputs. The gate selects an increasing list of entries in
its public candidate predecessor list and specifies a Boolean truth table.
The selected arguments carry the fixed use indices of those entries. Outputs
are separate reads, indexed in output order. Evaluation visits the entire
network in the public order. The Lean gate indexes its inputs by increasing
ordinals of the eligible list. The type expresses distinctness and port
order. The structural and correctness assertions about compiled layouts
are in `lem:routing`.
-/

@[expose] public section

namespace Obfuscation.Routing

structure Gate {q : ℕ} (v : Position q) where
  arity : ℕ
  arity_le : arity ≤ 6
  inputs : Fin arity → Fin (predecessors v).length
  inOrder : ∀ i j, i < j → inputs i < inputs j
  table : (Fin arity → Bool) → Bool

/-- The chosen predecessor together with its public occurrence index. -/
def Gate.input {q : ℕ} {v : Position q} (g : Gate v) (i : Fin g.arity) : Incident q :=
  (predecessors v).get (g.inputs i)

inductive Cell {q : ℕ} (N : ℕ) (v : Position q) where
  | zero
  | const (bit : Bool)
  | input (index : Fin N)
  | gate (gate : Gate v)

structure Layout (q N o : ℕ) where
  cell : (v : Position q) → Cell N v
  output : Fin o → Position q

/-- Evaluate a local update at every position in the public order. -/
def evaluatePositions {q : ℕ} {α : Type} (initial : α)
    (update : (Position q → α) → Position q → α) : Position q → α :=
  let values := (orderedPositions q).foldl (fun (values : Array α) v =>
    values.setIfInBounds v.number.val (update (fun u => values.getD u.number.val initial) v))
    (Array.replicate (D q * siteCount q) initial)
  fun v => values.getD v.number.val initial

/-- Read one cell from the inputs and the values already computed. -/
def Cell.value {q N : ℕ} {v : Position q} (cell : Cell N v)
    (x : def_bits N) (known : Position q → Bool) : Bool :=
  match cell with
  | .zero => false
  | .const b => b
  | .input i => x i
  | .gate g => g.table fun i => known (g.input i).position

/-- The values of all positions after deterministic evaluation in the public order. -/
def Layout.values {q N o : ℕ} (layout : Layout q N o) (x : def_bits N) :
    Position q → Bool :=
  evaluatePositions false fun known v => (layout.cell v).value x known

def Layout.eval {q N o : ℕ} (layout : Layout q N o) (x : def_bits N) : def_bits o :=
  fun i => layout.values x (layout.output i)

end Obfuscation.Routing

end
