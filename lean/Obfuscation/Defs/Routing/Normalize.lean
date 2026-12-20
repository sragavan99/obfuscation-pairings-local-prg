module

public import Obfuscation.Defs.Circuits

/-!
Provenance: new-here — `conv:ttc-normalize` and `conv:model`.

The normal form lists the distinct referenced input indices, followed in the
wire numbering by two constant wires and by the topologically listed unary
and binary gates. Original argument positions and output positions can repeat
a wire. For each wire `w`, `demand w` counts both kinds of occurrence, and
`s(C) = N̄ + 2 + g + o + Σ_w (demand w − 2)` with truncated subtraction.
The actual normalizer reads the project's De Morgan circuit code. It merges
constant gates into the two constant wires and retains NOT as a unary gate.
The source circuit basis has fan-in at most two, as in `conv:model`.
-/

@[expose] public section

namespace Obfuscation.Routing

open Cslib.Circuits

/-- A truth-table gate together with the numbered wires in its argument slots. -/
inductive NormalGate where
  | unary (arg : ℕ) (table : Bool → Bool)
  | binary (first second : ℕ) (table : Bool → Bool → Bool)

def NormalGate.arguments : NormalGate → List ℕ
  | .unary arg _ => [arg]
  | .binary first second _ => [first, second]

def NormalGate.eval (read : ℕ → Bool) : NormalGate → Bool
  | .unary arg table => table (read arg)
  | .binary first second table => table (read first) (read second)

/-- The domain of the layout compiler. Inputs, constants and gates have consecutive
wire numbers. Output ports keep their order and may read the same wire. -/
structure NormalCircuit (N o : ℕ) where
  inputs : Array (Fin N)
  gates : Array NormalGate
  output : Fin o → ℕ

def NormalCircuit.sourceCount {N o : ℕ} (C : NormalCircuit N o) : ℕ := C.inputs.size + 2

def NormalCircuit.wireCount {N o : ℕ} (C : NormalCircuit N o) : ℕ :=
  C.sourceCount + C.gates.size

/-- All argument and output occurrences, with their multiplicities. -/
def NormalCircuit.reads {N o : ℕ} (C : NormalCircuit N o) : List ℕ :=
  (C.gates.toList.flatMap NormalGate.arguments) ++ List.ofFn C.output

def NormalCircuit.WellFormed {N o : ℕ} (C : NormalCircuit N o) : Prop :=
  C.inputs.toList.Nodup ∧
    (∀ j : Fin C.inputs.size, j.val ∈ C.reads) ∧
    (∀ j : Fin C.gates.size, ∀ w ∈ C.gates[j].arguments, w < C.sourceCount + j.val) ∧
    (∀ j, C.output j < C.wireCount)

def NormalCircuit.demands {N o : ℕ} (C : NormalCircuit N o) : Array ℕ :=
  C.reads.foldl (fun counts w => counts.setIfInBounds w (counts.getD w 0 + 1))
    (Array.replicate C.wireCount 0)

def NormalCircuit.demand {N o : ℕ} (C : NormalCircuit N o) (w : Fin C.wireCount) : ℕ :=
  C.reads.count w.val

/-- The exact number of occupied sites, including output copies. -/
def NormalCircuit.siteDemand {N o : ℕ} (C : NormalCircuit N o) : ℕ :=
  C.wireCount + o + (C.demands.toList.map fun d => d - 2).sum

def NormalCircuit.size {N o : ℕ} (C : NormalCircuit N o) : ℕ :=
  N + o + C.gates.size + 2 + C.reads.length

def NormalCircuit.values {N o : ℕ} (C : NormalCircuit N o) (x : def_bits N) : Array Bool :=
  C.gates.foldl (fun values g => values.push (g.eval fun w => values.getD w false))
    ((C.inputs.map x) ++ #[false, true])

def NormalCircuit.eval {N o : ℕ} (C : NormalCircuit N o) (x : def_bits N) : def_bits o :=
  let values := C.values x
  fun i => values.getD (C.output i) false

/-- The original code references an input at this index, including output-wire incidences. -/
def Referenced {N o : ℕ} (C : def_circuit N o) (i : Fin N) : Prop :=
  i.val ∈ C.code.1.flatMap Prod.snd ∨ i.val ∈ C.code.2

/-- Append a referenced input and record its compacted wire number. -/
def recordInput {N : ℕ} (read : Array Bool) (state : Array (Fin N) × Array ℕ)
    (i : Fin N) : Array (Fin N) × Array ℕ :=
  let (inputs, wireMap) := state
  if read.getD i.val false then
    (inputs.push i, wireMap.setIfInBounds i.val inputs.size)
  else state

/-- Map the next original wire either to a reserved constant or to a new gate with compacted
arguments. The last state component is the next original wire number. -/
def recordGate (inputCount : ℕ) (state : Array ℕ × Array NormalGate × ℕ)
    (line : Boolean.Op × List ℕ) : Array ℕ × Array NormalGate × ℕ :=
  let (wireMap, gates, oldWire) := state
  let (op, args) := line
  let first := wireMap.getD (args[0]?.getD 0) 0
  let second := wireMap.getD (args[1]?.getD 0) 0
  let newWire := inputCount + 2 + gates.size
  match op with
  | .const bit => (wireMap.setIfInBounds oldWire (inputCount + bit.toNat), gates, oldWire + 1)
  | .not => (wireMap.setIfInBounds oldWire newWire, gates.push (.unary first Bool.not), oldWire + 1)
  | .and => (wireMap.setIfInBounds oldWire newWire, gates.push (.binary first second Bool.and), oldWire + 1)
  | .or => (wireMap.setIfInBounds oldWire newWire, gates.push (.binary first second Bool.or), oldWire + 1)

/-- Compact original input and gate wire numbers into the normal form. -/
def normalize {N o : ℕ} (C : def_circuit N o) : NormalCircuit N o :=
  let code := C.code
  let read := (code.1.flatMap Prod.snd ++ code.2).foldl
    (fun flags w => flags.setIfInBounds w true) (Array.replicate N false)
  let (inputs, sourceMap) := (List.finRange N).foldl (recordInput read)
    (#[], Array.replicate (N + code.1.length) 0)
  let (wireMap, gates, _) := code.1.foldl (recordGate inputs.size) (sourceMap, #[], N)
  let outputs := code.2.toArray
  ⟨inputs, gates, fun i => wireMap.getD (outputs.getD i.val 0) 0⟩

end Obfuscation.Routing

end
