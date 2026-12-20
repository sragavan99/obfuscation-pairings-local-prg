module

public import Obfuscation.Defs.UnivBenesBasis

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesRoute benesSwitchCount universalBenesCircuit)

/-- A connection from an outgoing slot to an incoming slot. A site's slots are consecutive. -/
structure WireDemand where
  source : ℕ
  target : ℕ
  deriving DecidableEq

def validDemands (depth : ℕ) (demands : Array WireDemand) : Bool :=
  let slots := 2 ^ (depth + 1)
  let sources := demands.map WireDemand.source
  let targets := demands.map WireDemand.target
  demands.toList.all (fun wire => wire.source / 2 < wire.target / 2 && wire.target < slots) &&
    sources.toList.eraseDups.length == demands.size &&
    targets.toList.eraseDups.length == demands.size

/-- Reverse the low `width` bits so the library's half-to-half switches pair adjacent slots. -/
def reversePort (width port : ℕ) : ℕ :=
  (List.range width).foldl (fun result bit => 2 * result + (port >>> bit) % 2) 0

def checkedPermutation {n : ℕ} (image inverse : Vector (Fin n) n) :
    Option (Equiv.Perm (Fin n)) :=
  if h : (∀ i, inverse.get (image.get i) = i) ∧ (∀ i, image.get (inverse.get i) = i) then
    some ⟨image.get, inverse.get, h.1, h.2⟩
  else none

/-- Pair unused output and input slots in index order to obtain a permutation in the
library's output-to-input convention. -/
def completePermutation (order : ℕ) (demands : Array WireDemand) :
    Option (Equiv.Perm (Fin (2 ^ order))) :=
  let n := 2 ^ order
  let assigned := demands.map fun wire => (wire.target, wire.source)
  let freeOutputs := (List.range n).filter fun i => !(assigned.any fun pair => pair.1 == i)
  let freeInputs := (List.range n).filter fun i => !(assigned.any fun pair => pair.2 == i)
  let pairs := assigned ++ (freeOutputs.zip freeInputs).toArray
  let index := fun i => (⟨reversePort order i % n, Nat.mod_lt _ (Nat.two_pow_pos order)⟩ : Fin n)
  let identity := Vector.ofFn (fun i : Fin n => i)
  let (image, inverse) := pairs.foldl (init := (identity, identity)) fun (image, inverse) pair =>
    let target := index pair.1
    let source := index pair.2
    (image.set target source, inverse.set source target)
  checkedPermutation image inverse

def switchPort {order : ℕ} (controls : Vector Bool (2 ^ order))
    (second : Bool) (port : Fin (2 ^ order)) : Fin (2 ^ (order + 1)) :=
  ⟨port.val + if second != controls.get port then 2 ^ order else 0, by
    rw [pow_succ]
    split <;> omega⟩

/-- Strip the outer layers and materialize the child permutation and its inverse.
The child's routing then uses table lookups in place of composed parent permutations. -/
def childPermutation {order : ℕ} (π : Equiv.Perm (Fin (2 ^ (order + 1))))
    (outSwitches inSwitches : Vector Bool (2 ^ order)) (second : Bool) :
    Option (Equiv.Perm (Fin (2 ^ order))) :=
  let restrict := fun (perm : Equiv.Perm (Fin (2 ^ (order + 1)))) controls =>
    Vector.ofFn fun port =>
      ⟨(perm (switchPort controls second port)).val % (2 ^ order),
        Nat.mod_lt _ (Nat.two_pow_pos order)⟩
  checkedPermutation (restrict π outSwitches) (restrict π.symm inSwitches)

/-- There is one bypass control per pair, in logical pair order, followed by both children. -/
def bypassWidth : ℕ → ℕ
  | 0 => 0
  | order + 1 => 2 ^ order + 2 * bypassWidth order

structure SplitDemands where
  bypasses : Array Bool
  first : Array WireDemand
  second : Array WireDemand

def splitDemands {order : ℕ} (inSwitches : Vector Bool (2 ^ order))
    (demands : Array WireDemand) : SplitDemands :=
  demands.foldl (init := ⟨Array.replicate (2 ^ order) false, #[], #[]⟩) fun state wire =>
    let sourcePair := wire.source / 2
    let targetPair := wire.target / 2
    if sourcePair = targetPair then
      { state with bypasses := state.bypasses.setIfInBounds targetPair true }
    else
      let switch := inSwitches.getD (reversePort order sourcePair) false
      let childWire : WireDemand := ⟨sourcePair, targetPair⟩
      if wire.source.testBit 0 != switch then
        { state with second := state.second.push childWire }
      else
        { state with first := state.first.push childWire }

/-- Use the outer switch settings of `benesRoute` at each recursion level. An actual demand
stops at its first common pair, with the bypass sending the first port to the second port.
The completed permutation still determines the same two child permutations as `benesRoute`. -/
def routeForward : (order : ℕ) → Equiv.Perm (Fin (2 ^ order)) → Array WireDemand →
    Option (Array Bool × Array Bool)
  | 0, _, _ => some (#[], #[])
  | 1, π, demands => some (Array.ofFn (benesRoute 1 π), #[!demands.isEmpty])
  | order + 2, π, demands => do
    let m := 2 ^ (order + 1)
    let c := benesSwitchCount (order + 1)
    let cfg := benesRoute (order + 2) π
    let inSwitches := Vector.ofFn fun j : Fin m => cfg (Fin.castAdd m (Fin.castAdd (c + c) j))
    let outSwitches := Vector.ofFn fun j : Fin m => cfg (Fin.natAdd (m + (c + c)) j)
    let split := splitDemands inSwitches demands
    let firstPerm ← childPermutation π outSwitches inSwitches false
    let secondPerm ← childPermutation π outSwitches inSwitches true
    let (firstSwitches, firstBypasses) ← routeForward (order + 1) firstPerm split.first
    let (secondSwitches, secondBypasses) ← routeForward (order + 1) secondPerm split.second
    pure (inSwitches.toArray ++ firstSwitches ++ secondSwitches ++ outSwitches.toArray,
      split.bypasses ++ firstBypasses ++ secondBypasses)

def routerControlWidth (depth : ℕ) : ℕ :=
  benesSwitchCount (depth + 1) + bypassWidth (depth + 1)

def programWidthAtDepth (depth : ℕ) : ℕ :=
  routerControlWidth depth + 4 * 2 ^ depth

/-- Compile the slot permutation and the controls for its forward bypasses. -/
def routerProgram (depth : ℕ) (demands : Array WireDemand) : Option (Array Bool) := do
  if !validDemands depth demands then none else do
    let perm ← completePermutation (depth + 1) demands
    let (switches, bypasses) ← routeForward (depth + 1) perm demands
    pure (switches ++ bypasses)

inductive Signal where
  | zero
  | input (index : ℕ)
  | block (index : ℕ)

inductive BlockKind where
  | switch
  | bypass
  | table

structure Block where
  kind : BlockKind
  control : ℕ
  first : Signal
  second : Signal

def blockOutput (control : ℕ) (arm : ℕ := 0) : Signal :=
  .block (2 * control + arm)

def outSwitchOffset (childOrder : ℕ) : ℕ :=
  2 ^ childOrder + 2 * benesSwitchCount childOrder

def routedInput (order switches bypasses : ℕ) (allowBypass : Bool) (port : ℕ) : Signal :=
  if allowBypass && port.testBit 0 then
    blockOutput (bypasses + port / 2)
  else
    match order with
    | 0 | 1 => .zero
    | order + 2 => blockOutput
        (switches + outSwitchOffset (order + 1) + reversePort (order + 1) (port / 2)) (port % 2)

/-- Each nonterminal node uses the outer switch layers of a Beneš network. Child inputs
come from the source pair. Child outputs arrive from strictly earlier pairs. The bypass
adds only a first-to-second path inside a pair, and is omitted between slots of one site. -/
def routerBlocks : (order switches bypasses : ℕ) → (allowBypass : Bool) →
    (ℕ → Signal) → List Block
  | 0, _, _, _, _ => []
  | 1, _, bypasses, allowBypass, source =>
    if allowBypass then [⟨.bypass, bypasses, .zero, source 0⟩] else []
  | order + 2, switches, bypasses, allowBypass, source =>
    let childOrder := order + 1
    let pairs := 2 ^ childOrder
    let childWidth := benesSwitchCount childOrder
    let firstSwitches := switches + pairs
    let secondSwitches := firstSwitches + childWidth
    let outSwitches := switches + outSwitchOffset childOrder
    let firstBypasses := bypasses + pairs
    let secondBypasses := firstBypasses + bypassWidth childOrder
    let switchIndex := reversePort childOrder
    let pairIndices := List.range pairs
    let entries := pairIndices.map fun pair =>
      Block.mk .switch (outSwitches + switchIndex pair)
        (routedInput childOrder firstSwitches firstBypasses true pair)
        (routedInput childOrder secondSwitches secondBypasses true pair)
    let exits := pairIndices.map fun pair =>
      Block.mk .switch (switches + switchIndex pair) (source (2 * pair)) (source (2 * pair + 1))
    let localBlocks := if allowBypass then pairIndices.map fun pair =>
      Block.mk .bypass (bypasses + pair) (blockOutput (outSwitches + switchIndex pair) 1)
        (source (2 * pair))
      else []
    let childSource := fun arm pair => blockOutput (switches + switchIndex pair) arm
    entries ++ exits ++ localBlocks ++
      routerBlocks childOrder firstSwitches firstBypasses true (childSource 0) ++
      routerBlocks childOrder secondSwitches secondBypasses true (childSource 1)

structure Assembly where
  programWidth : ℕ
  dataWidth : ℕ
  gates : Array (Boolean.Op × List ℕ)
  blockWires : Array (Option ℕ)

def Assembly.start (programWidth dataWidth : ℕ) : Assembly :=
  ⟨programWidth, dataWidth, #[(.const false, [])], Array.replicate (2 * programWidth) none⟩

def Assembly.zeroWire (assembly : Assembly) : ℕ :=
  assembly.programWidth + assembly.dataWidth

def Assembly.lookup (assembly : Assembly) : Signal → Option ℕ
  | .zero => some assembly.zeroWire
  | .input i =>
    if i < assembly.dataWidth then some (assembly.programWidth + i) else none
  | .block i => assembly.blockWires[i]?.join

def Assembly.appendCircuit {n o : ℕ} (assembly : Assembly) (C : def_circuit n o)
    (inputs : Fin n → ℕ) : Assembly × (Fin o → ℕ) :=
  let code := C.code
  let start := assembly.zeroWire + assembly.gates.size
  let wire := fun index => if h : index < n then inputs ⟨index, h⟩ else start + (index - n)
  let body := code.1.map fun (op, args) => (op, args.map wire)
  ({ assembly with gates := assembly.gates ++ body.toArray },
    fun i => (code.2[i.val]?.map wire).getD assembly.zeroWire)

def Assembly.mux (assembly : Assembly) (control low high : ℕ) : Assembly × ℕ :=
  if low = high then (assembly, low)
  else
    let (next, output) := assembly.appendCircuit (Boolean.muxCircuit 1) ![control, high, low]
    (next, output 0)

def Assembly.record (assembly : Assembly) (control wire : ℕ) (arm : ℕ := 0) : Assembly :=
  { assembly with blockWires := assembly.blockWires.setIfInBounds (2 * control + arm) (some wire) }

def benesSwitch : def_circuit 3 2 := convertB2 (universalBenesCircuit 1)

def Block.ready (assembly : Assembly) (block : Block) : Bool :=
  (assembly.lookup block.first).isSome && (assembly.lookup block.second).isSome

def Block.emit (assembly : Assembly) (block : Block) : Option Assembly := do
  let first ← assembly.lookup block.first
  let second ← assembly.lookup block.second
  let control := block.control
  match block.kind with
  | .switch =>
    let (next, output) := assembly.appendCircuit benesSwitch ![first, second, control]
    pure ((next.record control (output 0)).record control (output 1) 1)
  | .bypass =>
    let (next, output) := assembly.mux control first second
    pure (next.record control output)
  | .table =>
    let (next, low) := assembly.mux first control (control + 1)
    let (next, high) := next.mux first (control + 2) (control + 3)
    let (next, output) := next.mux second low high
    pure (next.record control output)

def emitBlocks : ℕ → List Block → Assembly → Option Assembly
  | _, [], assembly => some assembly
  | 0, _ :: _, _ => none
  | fuel + 1, remaining, assembly => do
    let (ready, waiting) := remaining.partition (Block.ready assembly)
    if ready.isEmpty then none else do
      let next ← ready.foldlM (init := assembly) Block.emit
      emitBlocks fuel waiting next

/-- Build a fixed straight-line evaluator. At the root both slots of a site carry the
same value, and routing into that site can depend only on strictly earlier sites. -/
def evaluatorAtDepth (depth n o : ℕ) : Option (def_circuit (programWidthAtDepth depth + n) o) := do
  let sites := 2 ^ depth
  if n + o > sites then none else do
    let order := depth + 1
    let bypassStart := benesSwitchCount order
    let tableStart := routerControlWidth depth
    let source := fun site => if site < n then Signal.input site else blockOutput (tableStart + 4 * site)
    let tables := (List.range' n (sites - n)).map fun site =>
      Block.mk .table (tableStart + 4 * site)
        (routedInput order 0 bypassStart false (2 * site))
        (routedInput order 0 bypassStart false (2 * site + 1))
    let blocks := routerBlocks order 0 bypassStart false (source ∘ (· / 2)) ++ tables
    let final ← emitBlocks blocks.length blocks (Assembly.start (programWidthAtDepth depth) n)
    let outputs ← (List.range' (sites - o) o).mapM fun site => final.lookup (source site)
    Circuit.ofCode (programWidthAtDepth depth + n) o (final.gates.toList, outputs)

end Obfuscation.Universal

end
