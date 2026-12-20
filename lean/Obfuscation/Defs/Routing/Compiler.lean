module

public import Obfuscation.Defs.Routing.Coloring
public import Obfuscation.Defs.Routing.Layout
public import Obfuscation.Defs.Routing.Normalize
public import Obfuscation.Defs.UnivConstruction

/-!
Provenance: new-here — `lem:routing` (B).

Place the referenced sources, the gates and their fan-out copies in forward
order and the output copies at the last `o` sites. At a given scale, route
requests within a pair on its direct turns. Group crossing requests into
four occurrence matchings, two per child, and ascend and descend through
the assigned ports. Every routed port is a unary copy; other ports are zero.
The complete form of the selected layout uses the fixed
predecessor list with the selected table composed with a projection, making
constants into constant tables. The routing compiler reuses `allocateSites`,
`SourceSites.copyWires` and `DemandAssignment.add` of the universal
compiler for placement and slot allocation on the already-normalized wires.
The copy trees and path recursion follow the paper's construction, which
credits Valiant [Val76]. The recursion uses the four-way split and physical
sites. Lean reports failure outside the domain of `lem:routing`. The compiler
prints both forms, with the source's zero-predecessor positions represented as nullary
gates in the complete form. The machine specification prints framed binary
records for these layouts and for the public graph. A gate's truth table
lists rows by increasing little-endian argument code.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (DemandAssignment WireDemand allocateSites)
open Turing.MultiTapeTM

abbrev AssignedCell (q N : ℕ) := (v : Position q) × Cell N v
abbrev CellArray (q N : ℕ) := Array (Option (AssignedCell q N))

def storeCell {q N : ℕ} (cells : CellArray q N) (v : Position q) (cell : Cell N v) :
    CellArray q N := cells.setIfInBounds v.number.val (some ⟨v, cell⟩)

def readCell {q N : ℕ} (cells : CellArray q N) (v : Position q) : Cell N v :=
  match cells.getD v.number.val none with
  | none => .zero
  | some ⟨w, cell⟩ => if h : w = v then h ▸ cell else .zero

def computePosition (q site : ℕ) : Option (Position q) :=
  if h : site < siteCount q then some ⟨.computation, ⟨site, h⟩⟩ else none

def Gate.fromPrefix {q : ℕ} (v : Position q) (arity : ℕ) (bounded : arity ≤ 6)
    (table : (Fin arity → Bool) → Bool) : Option (Gate v) :=
  if h : arity ≤ (predecessors v).length then
    some ⟨arity, bounded, Fin.castLE h, fun _ _ hlt => hlt, table⟩
  else none

def copyCell {q N : ℕ} (u v : Position q) : Option (Cell N v) := do
  let index ← (List.finRange (predecessors v).length).find? fun index =>
    decide (((predecessors v).get index).position = u)
  return .gate ⟨1, by decide, fun _ => index, fun i j h => by omega, fun args => args 0⟩

/-- Replace a selected cell by its table on the whole fixed predecessor list. -/
def completeCell {q N : ℕ} {v : Position q} (selected : Cell N v) : Cell N v :=
  if h : (predecessors v).length ≤ 6 then
    let arity := (predecessors v).length
    let full := fun table : (Fin arity → Bool) → Bool =>
      Cell.gate ⟨arity, h, id, fun _ _ hlt => hlt, table⟩
    match selected with
    | .input i => .input i
    | .zero => full (fun _ => false)
    | .const bit => full (fun _ => bit)
    | .gate gate => full (fun args => gate.table (args ∘ gate.inputs))
  else selected

def outputPosition {q o : ℕ} (fits : o ≤ siteCount q) (i : Fin o) : Position q :=
  ⟨.computation, ⟨siteCount q - o + i.val, by have := i.isLt; omega⟩⟩

/-- The operations stored on the computation track before routing. -/
inductive PlacementOp (N : ℕ) where
  | input (i : Fin N)
  | const (bit : Bool)
  | compute (gate : NormalGate)
  | copy
  | output (source : ℕ)

structure PlacementNode (N : ℕ) where
  site : ℕ
  op : PlacementOp N

/-- One computation site for each wire root. The range starts with the referenced
inputs and the two constant sources. The remaining roots carry gates. -/
def placementRoot {N o : ℕ} (C : NormalCircuit N o)
    (location : Fin C.wireCount → Obfuscation.Universal.SourceSites) (i : Fin C.wireCount) : PlacementNode N :=
  let op := if h : i.val < C.inputs.size then PlacementOp.input C.inputs[i.val]
    else if h' : i.val < C.sourceCount then .const (i.val == C.inputs.size + 1)
    else .compute (C.gates[i.val - C.sourceCount]'(by
      have hi := i.isLt
      unfold NormalCircuit.wireCount at hi
      omega))
  ⟨(location i).root, op⟩

/-- The placed nodes in materialization order. The unused interval before the outputs
has no entries. Copy chains come from the universal allocator. -/
def placementNodes {q N o : ℕ} (C : NormalCircuit N o)
    (location : Fin C.wireCount → Obfuscation.Universal.SourceSites)
    (fits : o ≤ siteCount q) : List (PlacementNode N) :=
  let sources := (List.finRange C.sourceCount).map fun i =>
    placementRoot C location (i.castLE (Nat.le_add_right _ _))
  let gates := (List.finRange C.gates.size).map fun i => placementRoot C location (i.natAdd C.sourceCount)
  let copies := (List.finRange C.wireCount).flatMap fun i =>
    (List.range (location i).copyCount).map fun j => ⟨(location i).firstCopy + j, .copy⟩
  let outputs := (List.finRange o).map fun i => ⟨(outputPosition fits i).site.val, .output (C.output i)⟩
  sources ++ gates ++ copies ++ outputs

def PlacementNode.reads {N : ℕ} (node : PlacementNode N) : List (ℕ × ℕ) :=
  match node.op with
  | .compute gate => gate.arguments.zipIdx.map fun (source, port) => (source, 2 * node.site + port)
  | .output source => [(source, 2 * node.site)]
  | _ => []

def PlacementOp.cell {q N : ℕ} (v : Position q) : PlacementOp N → Option (Cell N v)
  | .input i => some (.input i)
  | .const bit => some (.const bit)
  | .compute (.unary _ table) => (Gate.fromPrefix v 1 (by decide) fun args => table (args 0)).map Cell.gate
  | .compute (.binary _ _ table) => (Gate.fromPrefix v 2 (by decide) fun args => table (args 0) (args 1)).map Cell.gate
  | .copy | .output _ => (Gate.fromPrefix v 1 (by decide) fun args => args 0).map Cell.gate

def writePlacementNode {q N : ℕ} (cells : CellArray q N) (node : PlacementNode N) : Option (CellArray q N) := do
  let v ← computePosition q node.site
  let cell ← node.op.cell v
  return storeCell cells v cell

/-- Materialize the placed computation nodes and assign the occurrences in their
fixed order. Copy-chain links precede the requests from gates and outputs. -/
def placeCircuit {q N o : ℕ} (C : NormalCircuit N o) (fits : o ≤ siteCount q) :
    Option (CellArray q N × Array WireDemand) := do
  let (occupied, locations) := allocateSites C.sourceCount C.demands
  if siteCount q < occupied + o then none
  else if h : locations.size = C.wireCount then
    let nodes := placementNodes C (fun i => locations[i.val]'(h.symm ▸ i.isLt)) fits
    let cells ← nodes.foldlM writePlacementNode (Array.replicate (D q * siteCount q) none)
    let initial := DemandAssignment.mk (Array.replicate locations.size 0)
      (locations.flatMap Obfuscation.Universal.SourceSites.copyWires)
    let demands ← (nodes.flatMap PlacementNode.reads).foldlM
      (fun assignment (source, target) => assignment.add locations source target) initial
    return (cells, demands.wires)
  else none

def markForwardDemand (n : ℕ) (used : Array Bool × Array Bool) (wire : WireDemand) :
    Option (Array Bool × Array Bool) :=
  let (fromUsed, toUsed) := used
  if wire.target ≥ 2 * n || wire.source / 2 ≥ wire.target / 2 ||
      fromUsed.getD wire.source true || toUsed.getD wire.target true then
    none
  else some (fromUsed.setIfInBounds wire.source true, toUsed.setIfInBounds wire.target true)

/-- Validate a forward partial matching in a single scan of the port occurrences. -/
def forwardMatching (n : ℕ) (demands : Array WireDemand) : Bool :=
  (demands.foldlM (markForwardDemand n)
    (Array.replicate (2 * n) false, Array.replicate (2 * n) false)).isSome

structure PortRouting (q : ℕ) where
  previous : Array (Option (Position q))
  wordWork : ℕ

def PortRouting.connect {q : ℕ} (routing : PortRouting q) (source target : Position q) :
    PortRouting q :=
  { routing with previous := routing.previous.setIfInBounds target.number.val (some source) }

def framePort {q : ℕ} (r : Fin (bM q)) (residue slot : ℕ) (isOut : Bool) :
    Option (Position q) :=
  let y := (slot / 2) * 2 ^ r.val + residue
  let port : Port := ⟨slot % 2, Nat.mod_lt _ (by decide)⟩
  if h : y < siteCount q then
    some ⟨if isOut then .outgoing r port else .incoming r port, ⟨y, h⟩⟩
  else none

def routeTurn {q : ℕ} (level : Fin (bM q)) (residue : ℕ)
    (state : PortRouting q × Array WireDemand) (wire : WireDemand) :
    Option (PortRouting q × Array WireDemand) := do
  let (routing, crossing) := state
  if wire.source / 4 = wire.target / 4 then
    let u ← framePort level residue wire.source true
    let v ← framePort level residue wire.target false
    return (routing.connect u v, crossing)
  else return (routing, crossing.push wire)

/-- Route the same-pair requests directly and collect the crossing ones. -/
def routeTurns {q : ℕ} (level : Fin (bM q)) (residue : ℕ)
    (demands : Array WireDemand) (routing : PortRouting q) :
    Option (PortRouting q × Array WireDemand) :=
  demands.foldlM (routeTurn level residue) (routing, #[])

/-- The endpoint slots in the requested child, after dropping the parent pairing. -/
def childDemand (wire : WireDemand) (color : ℕ) : WireDemand :=
  ⟨2 * (wire.source / 4) + color % 2, 2 * (wire.target / 4) + color % 2⟩

def routeCrossing {q : ℕ} (level nextLevel : Fin (bM q)) (residue : ℕ) (colors : Array ℕ)
    (state : PortRouting q × Array WireDemand × Array WireDemand) (request : WireDemand × ℕ) :
    Option (PortRouting q × Array WireDemand × Array WireDemand) := do
  let (routing, low, high) := state
  let (wire, i) := request
  let color := colors.getD i 0
  let child := color / 2
  let demand := childDemand wire color
  let childResidue := residue + child * 2 ^ level.val
  let u ← framePort level residue wire.source true
  let ascent ← framePort nextLevel childResidue demand.source true
  let descent ← framePort nextLevel childResidue demand.target false
  let v ← framePort level residue wire.target false
  let next := (routing.connect u ascent).connect descent v
  if child = 0 then
    return (next, low.push demand, high)
  else return (next, low, high.push demand)

/-- Wire the crossing requests to their assigned children and collect the two child lists. -/
def routeCrossings {q : ℕ} (level nextLevel : Fin (bM q)) (residue : ℕ)
    (crossing : Array WireDemand) (colors : Array ℕ) (routing : PortRouting q) :
    Option (PortRouting q × Array WireDemand × Array WireDemand) :=
  crossing.zipIdx.foldlM (routeCrossing level nextLevel residue colors) (routing, #[], #[])

/-- Route requests between ports of a level-`r` subnetwork whose physical sites have
low bits `residue`. The child receives the pair numbers with slots given by the colour. -/
def routeFrame (q : ℕ) : ℕ → ℕ → ℕ → Array WireDemand → PortRouting q →
    Option (PortRouting q)
  | 0, _, _, demands, routing => if demands.isEmpty then some routing else none
  | layers + 1, r, residue, demands, routing => do
    if hr : r < bM q then
      let level : Fin (bM q) := ⟨r, hr⟩
      let pairs := 2 ^ layers
      let (routing, crossing) ← routeTurns level residue demands
        { routing with wordWork := routing.wordWork + 64 * (demands.size + 1) }
      if crossing.isEmpty then
        return routing
      else if hn : r + 1 < bM q then
        let nextLevel : Fin (bM q) := ⟨r + 1, hn⟩
        let (colors, charged) := colorPairs pairs
          (crossing.map fun wire => (wire.source / 4, wire.target / 4))
        let (routing, low, high) ← routeCrossings level nextLevel residue crossing colors
          { routing with wordWork := routing.wordWork + charged + 128 * crossing.size }
        let afterLow ← routeFrame q layers (r + 1) residue low routing
        routeFrame q layers (r + 1) (residue + 2 ^ r) high afterLow
      else none
    else none

structure Compilation (q N o : ℕ) where
  selected : Layout q N o
  complete : Layout q N o
  wordWork : ℕ

def connectSource {q : ℕ} (hq : 0 < bM q) (routing : PortRouting q) (request : WireDemand) :
    Option (PortRouting q) := do
  let u ← computePosition q (request.source / 2)
  let v ← framePort ⟨0, hq⟩ 0 request.source true
  return routing.connect u v

def writeLayoutCell {q N : ℕ} (cells : CellArray q N) (routing : PortRouting q)
    (state : CellArray q N × CellArray q N) (v : Position q) :
    Option (CellArray q N × CellArray q N) := do
  let (selected, complete) := state
  let cell ← match routing.previous.getD v.number.val none with
    | none => some (readCell cells v)
    | some u => copyCell u v
  return (storeCell selected v cell, storeCell complete v (completeCell cell))

/-- Deterministically compile and materialize both gate-list forms. The declared RAM charge
`wordWork` combines the routing passes tracked by `routeFrame` with a flat charge for
placement, matching, connection and materialization. Gate records have at most 64 table entries. -/
def compile (q : ℕ) {N o : ℕ} (C : NormalCircuit N o) : Option (Compilation q N o) := do
  if hq : 0 < bM q then
    if ho : o ≤ siteCount q then
      let (cells, requests) ← placeCircuit C ho
      if forwardMatching (siteCount q) requests then
        let start := PortRouting.mk (Array.replicate (D q * siteCount q) none) 0
        let routed ← routeFrame q (bM q) 0 0 requests start
        let routing ← requests.foldlM (connectSource hq) routed
        let vertices := positions q
        let (selected, complete) ← vertices.foldlM (writeLayoutCell cells routing)
          (cells, Array.replicate (D q * siteCount q) none)
        return ⟨⟨readCell selected, outputPosition ho⟩,
          ⟨readCell complete, outputPosition ho⟩,
          routing.wordWork + 512 * (vertices.length + requests.size + C.size + siteCount q)⟩
      else none
    else none
  else none

/-- Enumerate the full adjacency lists, signed block keys and public order in framed records.
Position numbers identify both the track and the site. Each incident record pairs a position
number with its use index. -/
def networkWord (q : ℕ) : List Bool :=
  let encIncident := encProd encNat encNat
  let encLinks := encList encIncident
  let encKey := encProd encNat (encProd encNat (encProd encBool encNat))
  let encRecord := encProd encNat (encProd encKey (encProd encLinks encLinks))
  let incident (edge : Incident q) := (edge.position.number.val, edge.useIndex.val)
  let records := (positions q).map fun v =>
    let (address, kind, level) := v.blockKey
    (v.number.val, (address, kind, decide (level < 0), level.natAbs),
      (predecessors v).map incident, (successors v).map incident)
  encProd (encList encRecord) (encList encNat)
    (records, (orderedPositions q).map fun v => v.number.val)

/-- Frame the wire numbers or predecessor ordinals and the truth table of a gate. -/
def encGateData : (List ℕ × List Bool) ↪ List Bool :=
  encProd (encList encNat) encBits

/-- A normal-circuit request records the input width, the original indices of the referenced
inputs, the gate argument lists and truth tables, and the ordered output wire numbers. -/
def normalCircuitWord {N o : ℕ} (C : NormalCircuit N o) : List Bool :=
  let gates := C.gates.toList.map fun g => (g.arguments, match g with
    | .unary _ f => [f false, f true]
    | .binary _ _ f => [f false false, f true false, f false true, f true true])
  encProd encNat (encProd (encList encNat) (encProd (encList encGateData) (encList encNat)))
    (N, C.inputs.toList.map Fin.val, gates, List.ofFn C.output)

/-- Two tag bits identify a cell's constructor, followed by its payload. -/
def Cell.word {q N : ℕ} {v : Position q} : Cell N v → List Bool
  | .zero => [false, false]
  | .const b => [false, true, b]
  | .input i => [true, false] ++ encNat i.val
  | .gate g =>
    let args := List.ofFn fun i => (g.inputs i).val
    let rows := (List.range (2 ^ g.arity)).map fun r => g.table (fun i => r.testBit i.val)
    [true, true] ++ encGateData (args, rows)

/-- A layout lists cells by position number and contains its ordered output positions.
Gate arguments are ordinals in the public predecessor list. -/
def layoutWord {q N o : ℕ} (layout : Layout q N o) : List Bool :=
  encProd (encList encBits) (encList encNat)
    ((positions q).map fun v => (layout.cell v).word, List.ofFn fun i => (layout.output i).number.val)

/-- The compiler's two layouts, with the selected form first. -/
def compilationWord {q N o : ℕ} (compiled : Compilation q N o) : List Bool :=
  encProd encBits encBits (layoutWord compiled.selected, layoutWord compiled.complete)

end Obfuscation.Routing

end
