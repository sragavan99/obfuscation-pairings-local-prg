module

public import Obfuscation.Defs.Routing.Compiler

/-!
Provenance: new-here — `lem:routing`.

(A) The network and order are public functions of the side length M = 2^q,
q > 0. The exact degree table, fixed use indices, edge-locality refinements,
strict block-key increases and both cardinalities hold on the whole candidate
network. There are (1+4bM)M² positions and (18bM−12)M² edges, bM = 2q.
(B) A well-formed normal form with o > 0 and demand s(C) ≤ M² is compiled
by the named algorithm. Its selected form has at most two inputs and uses
per position. Its full form preserves all intermediate values and lists
all candidate predecessors except at the N̄ input sources. In both forms
outputs are separate, at H on the final o sites and in original order.
(C) At positive cap τ, s(C) ≤ 9τ + 2 ≤ 11τ; the condition 16τ ≤ M²
(the natural-number form of M ≥ 4√τ) implies fit. Caps count gates, ports and
wire incidences. (D) Code zero is the identity, the next q codes flip a column
bit, and the last q flip a row bit. This clause also counts the
8bM−3 actually occurring (predecessor track, offset) pairs and the 8bM−1
pairs when the cell's own tracks are included.

Machine-level polynomial-time generation of the network and printing of the
layouts are not part of this statement. Lean states the operation counts
O(M²bM) for shape and O(M²bM + |C|) for compilation as bounds on the declared
RAM charges. The shape
charge is a closed formula in the site, level and position counts. The
compiler combines counts from its routing passes with flat charges for
scans, array operations and bounded gate records. Signed block keys and
public indices use O(bM) bits. The fit clause takes the lower bound of
`lem:dims` explicitly.

Both forms use the fixed list order. The routing credits include König,
Gabow, Valiant, Leighton and the Beneš sources. The comparison of Valiant's
gadget with the turn rule (R1) of `def:routing-network` has not been checked.
The Lean compiler splits the
degree-four graph with a linear Euler traversal. Copy allocation comes from
the universal compiler.
-/

@[expose] public section

namespace Obfuscation.Routing

/-- The exact in-degree table. It refines the bound of at most six candidate predecessors
in `lem:routing` (A2). -/
def expectedInDegree {q : ℕ} (v : Position q) : ℕ :=
  match v.track with
  | .computation => 2
  | .outgoing r _ => if r.val = 0 then 1 else 4
  | .incoming r _ => (if r.val + 1 < bM q then 4 else 0) +
      (if v.site.val.testBit r.val then 2 else 0)

/-- The exact out-degree table. It refines the bound of at most six candidate successors
in `lem:routing` (A2). -/
def expectedOutDegree {q : ℕ} (v : Position q) : ℕ :=
  match v.track with
  | .computation => 2
  | .outgoing r _ => (if r.val + 1 < bM q then 4 else 0) +
      (if v.site.val.testBit r.val then 0 else 2)
  | .incoming r _ => if r.val = 0 then 1 else 4

/-- Possible movements from the head of a candidate edge to its predecessor. -/
def headOffsets {q : ℕ} (track : Track q) : List (Offset q) :=
  match track with
  | .computation => [none]
  | .outgoing r _ =>
    if h : 0 < r.val then [none, some ⟨r.val - 1, by have := r.isLt; omega⟩] else [none]
  | .incoming r _ => [none, some r]

structure NetworkShape (q : ℕ) : Prop where
  listsAgree : ∀ (u v : Position q) (i : Fin 6),
    ⟨v, i⟩ ∈ successors u ↔ ⟨u, i⟩ ∈ predecessors v
  locality : ∀ (u v : Position q), Candidate u v →
    (∃! offset : Offset q, applyOffset offset v.site = u.site) ∧
      ∃ offset ∈ headOffsets v.track, applyOffset offset v.site = u.site
  turnsFlip : ∀ (r : Fin (bM q)) (a p : Port) (x y : Site q),
    Candidate ⟨.outgoing r a, x⟩ ⟨.incoming r p, y⟩ → x = flipSite r y
  degrees : ∀ v : Position q,
    (predecessors v).length = expectedInDegree v ∧ (successors v).length = expectedOutDegree v ∧
      (predecessors v).length ≤ 6 ∧ (successors v).length ≤ 6
  listedPorts : ∀ v : Position q,
    ((predecessors v).map Incident.position).Nodup ∧
      ((successors v).map Incident.position).Nodup ∧
      ((successors v).map Incident.useIndex).Nodup
  listedInOrder : ∀ v : Position q,
    (predecessors v).Pairwise (fun a b => a.position.number < b.position.number) ∧
      (successors v).Pairwise (fun a b => a.position.number < b.position.number)
  ordered : OrderedCandidateGraph q
  keyIncrease : ∀ (u v : Position q), Candidate u v →
    compareBlockKeys u.blockKey v.blockKey = .lt
  orderStrict : (∀ u : Position q, ¬ precedes u u) ∧
    (∀ u v w : Position q, precedes u v → precedes v w → precedes u w) ∧
    (∀ u v : Position q, u ≠ v → precedes u v ∨ precedes v u) ∧
    (orderedPositions q).Pairwise precedes
  counts : (∀ v : Position q, v ∈ positions q) ∧ (positions q).Nodup ∧
    (positions q).length = (1 + 4 * bM q) * M q ^ 2 ∧
    ((positions q).map fun v => (successors v).length).sum = (18 * bM q - 12) * M q ^ 2

/-- Count actual gate-slot occurrences of a wire and retain their occurrence numbers. -/
def Layout.uses {q N o : ℕ} (layout : Layout q N o) (u : Position q) : List (Incident q) :=
  (positions q).flatMap fun v => match layout.cell v with
  | .gate g => (List.finRange g.arity).filterMap fun i =>
    let source := g.input i
    if source.position = u then some ⟨v, source.useIndex⟩ else none
  | _ => []

def Cell.arity {q N : ℕ} {v : Position q} : Cell N v → ℕ
  | .gate g => g.arity
  | _ => 0

def Cell.inputAt {q N : ℕ} {v : Position q} : Cell N v → Option (Fin N)
  | .input k => some k
  | _ => none

def Layout.CandidateUses {q N o : ℕ} (layout : Layout q N o) : Prop :=
  ∀ v : Position q, (layout.cell v).arity ≤ 6 ∧ (layout.uses v).length ≤ 6 ∧
    ((layout.uses v).map Incident.useIndex).Nodup ∧
    ∀ edge ∈ layout.uses v,
      Candidate v edge.position ∧ useIndex v edge.position = some edge.useIndex ∧
        ∃ offset : Offset q, applyOffset offset edge.position.site = v.site

/-- Table semantics for completing a selected cell on a public predecessor list. -/
def Cell.tableOnCandidates {q N : ℕ} {v : Position q} (cell : Cell N v) (x : def_bits N)
    (args : Fin (predecessors v).length → Bool) : Bool :=
  match cell with
  | .zero => false
  | .const bit => bit
  | .input j => x j
  | .gate g => g.table (args ∘ g.inputs)

structure CompilationMatches {q N o : ℕ} (C : NormalCircuit N o) (fits : o ≤ siteCount q)
    (compiled : Compilation q N o) : Prop where
  selectedUses : compiled.selected.CandidateUses
  completeUses : compiled.complete.CandidateUses
  outputs : compiled.selected.output = outputPosition fits ∧
    compiled.complete.output = outputPosition fits
  equivalents : ∀ x, compiled.selected.eval x = C.eval x ∧ compiled.complete.eval x = C.eval x
  placedNodes : ∃ cells requests, placeCircuit C fits = some (cells, requests) ∧
    ∀ v : Position q, v.track = .computation → compiled.selected.cell v = readCell cells v
  inputSources : ∀ v : Position q,
    (compiled.selected.cell v).inputAt = if v.track = .computation then C.inputs[v.site.val]? else none
  selectedLimits : ∀ v : Position q, (compiled.selected.cell v).arity ≤ 2 ∧
    (compiled.selected.uses v).length ≤ 2
  selectedTables : ∀ v : Position q, match v.track, compiled.selected.cell v with
    | .computation, .gate g => ∀ i : Fin g.arity, (g.inputs i).val = i.val
    | .computation, _ => True
    | _, .zero => True
    | _, .gate g => ∃ h : g.arity = 1, ∀ args, g.table args = args ⟨0, by omega⟩
    | _, _ => False
  fullTables : ∀ v : Position q, match compiled.selected.cell v with
    | .input i => compiled.complete.cell v = .input i
    | cell => ∃ g : Gate v, compiled.complete.cell v = .gate g ∧
        g.arity = (predecessors v).length ∧
        (∀ i : Fin g.arity, (g.inputs i).val = i.val) ∧
        ∀ x args, g.table (args ∘ g.inputs) = cell.tableOnCandidates x args
  sameValues : ∀ x, compiled.complete.values x = compiled.selected.values x

/-- Flip one bit of a single grid coordinate. -/
def flipCoordinate {q : ℕ} (r : Fin q) (i : Fin (M q)) : Fin (M q) :=
  ⟨i.val ^^^ 2 ^ r.val, Nat.xor_lt_two_pow i.isLt
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) r.isLt)⟩

/-- The pairs used by at least one candidate edge, before adding a cell's own reads. -/
def usedTrackOffsets (q : ℕ) : List (Track q × Offset q) :=
  let zeros := (tracks q).filterMap fun t =>
    match t with
    | .outgoing r _ => if r.val + 1 < bM q then some (t, none) else none
    | _ => some (t, none)
  let flips := (List.finRange (bM q)).flatMap fun r =>
    let out := [(Track.outgoing r 0, some r), (Track.outgoing r 1, some r)]
    if h : r.val + 1 < bM q then
      out ++ [(Track.incoming ⟨r.val + 1, h⟩ 0, some r),
        (Track.incoming ⟨r.val + 1, h⟩ 1, some r)]
    else out
  zeros ++ flips

end Obfuscation.Routing

namespace Obfuscation.Statements

open Obfuscation.Routing

/-- `lem:routing` (A) gives the full graph's shape, order and bound on the closed shape charge. -/
def lem_routing_A : Prop :=
  (∀ q : ℕ, 0 < q → NetworkShape q) ∧
    ∃ K : ℕ, 0 < K ∧ ∀ q : ℕ, 0 < q →
      shapeWordWork q ≤ K * (siteCount q * bM q) ∧
        (∀ v : Position q, v.number.val < 2 ^ (K * bM q) ∧
          v.blockKey.1 < 2 ^ (K * bM q) ∧ v.blockKey.2.2.natAbs < 2 ^ (K * bM q))

/-- `lem:routing` (B) gives the selected and complete forms, fixed outputs, and equivalence. -/
def lem_routing_B : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (q N o : ℕ) (C : NormalCircuit N o),
    0 < q → 0 < o → C.WellFormed → C.siteDemand ≤ siteCount q →
      ∃ (fits : o ≤ siteCount q) (compiled : Compilation q N o),
        compile q C = some compiled ∧ CompilationMatches C fits compiled ∧
          compiled.wordWork ≤ K * (siteCount q * bM q + C.size)

/-- `lem:routing` (C) is the site-demand bound and fit at the circuit-size cap. -/
def lem_routing_C : Prop :=
  (∀ (τ N o : ℕ) (C : NormalCircuit N o), 0 < τ → C.WellFormed →
    C.inputs.size ≤ τ → o ≤ τ → C.gates.size ≤ 2 * τ →
      C.siteDemand ≤ 9 * τ + 2 ∧ 9 * τ + 2 ≤ 11 * τ) ∧
  (∀ (q τ N o : ℕ) (C : def_circuit N o), 0 < q → 0 < o → 0 < τ → circuitSize C ≤ τ →
    (normalize C).siteDemand ≤ 9 * τ + 2 ∧
      (16 * τ ≤ M q ^ 2 → 9 * τ + 2 ≤ M q ^ 2))

/-- `lem:routing` (D) identifies the address offsets and their actually used track pairs. -/
def lem_routing_D : Prop :=
  ∀ q : ℕ, 0 < q →
    Function.Bijective (@offsetCode q) ∧
    (∀ y : Site q, applyOffset none y = y) ∧
    (∀ (r : Fin (bM q)) (y : Site q),
      (∀ lo : r.val < q,
        (flipSite r y).row = y.row ∧ (flipSite r y).column = flipCoordinate ⟨r.val, lo⟩ y.column) ∧
      (∀ hi : q ≤ r.val,
        (flipSite r y).column = y.column ∧
          (flipSite r y).row = flipCoordinate ⟨r.val - q, by
            have hr : r.val < 2 * q := r.isLt
            omega⟩ y.row)) ∧
    (∀ (t : Track q) (offset : Offset q), (t, offset) ∈ usedTrackOffsets q ↔
      ∃ u v : Position q, Candidate u v ∧ u.track = t ∧ applyOffset offset v.site = u.site) ∧
    (usedTrackOffsets q).Nodup ∧ (usedTrackOffsets q).length = 8 * bM q - 3 ∧
    ((usedTrackOffsets q ++ (tracks q).map (fun t => (t, none))).eraseDups).length = 8 * bM q - 1

/-- `lem:routing` combines the four clauses (A)–(D). -/
def lem_routing : Prop := lem_routing_A ∧ lem_routing_B ∧ lem_routing_C ∧ lem_routing_D

end Obfuscation.Statements

end
