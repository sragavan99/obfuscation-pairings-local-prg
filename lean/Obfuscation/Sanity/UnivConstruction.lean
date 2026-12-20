module

import Obfuscation.Defs.UnivConstruction
-- The kernel checks unfold the switch circuit, routing, and vector evaluator.
import all CslibFrontier.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2
import all CslibFrontier.Computability.Circuit.Evaluation
import CslibFrontier.Computability.Circuit.FanIn

namespace Obfuscation.Sanity

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (universalBenesCircuit)
open Universal

private def tripleProjection : def_circuit 1 3 := Circuit.wiring Boolean.signature (fun _ => 0)

-- Each repeated output contributes a port and an incidence to the circuit size.
example : circuitSize tripleProjection = 7 := by decide

example : (normalizeCircuit 5 tripleProjection).map NormalizedCircuit.wires =
    some #[⟨1, 2⟩, ⟨0, 4⟩, ⟨2, 6⟩, ⟨3, 8⟩] := by
  cbv

-- The input with three uses needs one extra copy site.
example : (normalizeCircuit 4 tripleProjection).isNone = true := by
  cbv

private def runCompiled {n o : ℕ} (depth : ℕ) (circuit : def_circuit n o)
    (samples : List (def_bits n)) (editProgram : def_bits (programWidthAtDepth depth) →
      def_bits (programWidthAtDepth depth) := id) : Option (List (List Bool)) := do
  let program ← programAtDepth depth circuit
  let evaluator ← evaluatorAtDepth depth n o
  -- Circuit.get_evalVector identifies the stored outputs with ordinary evaluation.
  pure (samples.map fun input =>
    (evaluator.evalVector Boolean.interpretation (bitsAppend (editProgram program) input)).toList)

private def notGate : def_circuit 1 1 :=
  ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩

private def andGate : def_circuit 2 1 :=
  ⟨.gate .empty ⟨.and, fun i => .input i⟩, fun _ => .gate 0⟩

-- A true gate drives both a NOT and the first output.
private def forkGate : def_circuit 0 2 :=
  let root : Program Boolean.signature 0 1 := .gate .empty ⟨.const true, Fin.elim0⟩
  let other := root.gate ⟨.not, fun _ => .gate 0⟩
  ⟨other, ![.gate 0, .gate 1]⟩

private def singleProjection : def_circuit 1 1 := Circuit.wiring Boolean.signature (fun _ => 0)

private def doubleProjection : def_circuit 1 2 := Circuit.wiring Boolean.signature (fun _ => 0)

-- The AND consumes the first two uses of the input. The output consumes the third,
-- so normalization must allocate a copy site between the input and the AND.
private def projectionWithCopy : def_circuit 1 1 :=
  ⟨.gate .empty ⟨.and, fun _ => .input 0⟩, fun _ => .input 0⟩

private def eraseRouting (depth : ℕ) (program : def_bits (programWidthAtDepth depth)) :
    def_bits (programWidthAtDepth depth) :=
  fun i => if i.val < routerControlWidth depth then false else program i

section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem checkNot :
    runCompiled 2 notGate [![false], ![true]] = some [[true], [false]] := by
  decide +kernel

private theorem checkAnd :
    runCompiled 2 andGate [![false, false], ![false, true], ![true, false], ![true, true]] =
      some [[false], [false], [false], [true]] := by
  decide +kernel

private theorem checkFanoutTwo :
    runCompiled 2 forkGate [Fin.elim0] = some [[true, false]] := by
  decide +kernel

private theorem checkRepeatedOutput :
    runCompiled 2 doubleProjection [![true]] = some [[true, true]] := by
  decide +kernel

private theorem checkCopySite :
    runCompiled 2 projectionWithCopy [![true]] = some [[true]] := by
  decide +kernel

-- The same site tables can give a wrong answer with different routing controls.
private theorem checkWrongRouting :
    runCompiled 1 singleProjection [![true]] (eraseRouting 1) = some [[false]] ∧
      runCompiled 1 singleProjection [![true]] (eraseRouting 1) ≠ some [[true]] := by
  have computed : runCompiled 1 singleProjection [![true]] (eraseRouting 1) = some [[false]] := by
    decide +kernel
  rw [computed]
  decide

end

private theorem checkForwardDemand :
    (routerProgram 1 #[⟨0, 2⟩]).isSome = true := by
  cbv

private theorem checkBackwardDemand :
    (routerProgram 1 #[⟨2, 0⟩]).isNone = true := by
  decide +kernel

private theorem checkB2Conversion :
    let switch := universalBenesCircuit 1
    let samples : List (def_bits 3) := [![true, false, false], ![true, false, true]]
    (samples.map fun input => List.ofFn (evalCircuit (convertB2 switch) input)) =
      samples.map (fun input => List.ofFn (switch.eval fullInterpretation input)) := by
  decide +kernel

def emptyCircuit : BridgeCircuit 0 0 0 :=
  ⟨Circuit.wiring Boolean.signature Fin.elim0, by decide⟩

example : (def_univ_construction 0 0 0).compile emptyCircuit ⟨0, by decide⟩ = false := by
  cbv

def emptyAtOne : BridgeCircuit 1 0 0 :=
  ⟨emptyCircuit.val, by decide⟩

-- The first trailing bit is ignored by the evaluator and emitted as zero by the compiler.
example : (def_univ_construction 1 0 0).paddedProgram emptyAtOne
    ⟨bridgeProgramWidth 1, by decide⟩ = false := by
  simp [BridgeUniversal.paddedProgram]

/-- Each data input that can be selected by a program must occur in the static
evaluator's input support. -/
theorem projectionCapacity {p n : ℕ} (evaluator : def_circuit (p + n) 1)
    (compile : Fin n → def_bits p)
    (selects : ∀ i x, evalCircuit evaluator (bitsAppend (compile i) x) 0 = x i) :
    n ≤ evaluator.size + 1 := by
  let dataInputs := (Finset.univ : Finset (Fin n)).map (Fin.natAddEmb p)
  have hs : dataInputs ⊆ evaluator.inputSupport := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    by_contra missing
    let zeros : def_bits n := fun _ => false
    let onlyI : def_bits n := fun index => decide (index = i)
    have he := evaluator.dependsOn_eval Boolean.interpretation
      (x := bitsAppend (compile i) zeros) (y := bitsAppend (compile i) onlyI) (by
        intro index
        refine Fin.addCases (motive := fun index => index ∈ evaluator.inputSupport →
          bitsAppend (compile i) zeros index = bitsAppend (compile i) onlyI index) ?_ ?_ index
        · intro index _
          simp [bitsAppend]
        · intro index hindex
          have different : index ≠ i := fun eq => missing (eq ▸ hindex)
          simp [bitsAppend, zeros, onlyI, different])
    have contradiction : evalCircuit evaluator (bitsAppend (compile i) zeros) 0 =
        evalCircuit evaluator (bitsAppend (compile i) onlyI) 0 := congrFun he 0
    rw [selects i zeros, selects i onlyI] at contradiction
    simp [zeros, onlyI] at contradiction
  calc
    n = dataInputs.card := by simp [dataInputs]
    _ ≤ evaluator.inputSupport.card := Finset.card_le_card hs
    _ ≤ evaluator.size + 1 := by
      simpa [Nat.add_comm] using evaluator.card_inputSupport_le_size evaluator.fanInAtMost_two

-- Under a gate-count convention for the source circuits, which this formalization does
-- not use, the cap at S = 1 is 77824 gates. The 77826 zero-gate projections need more data
-- inputs in support than that cap permits.
private abbrev GateCountBounded (s n o : ℕ) := { C : def_circuit n o // C.size ≤ s }

example (p : ℕ) (evaluator : def_circuit (p + 77826) 1)
    (compile : GateCountBounded 1 77826 1 → def_bits p)
    (sizeBound : evaluator.size ≤ bridgeSizeBound 1) :
    ¬ ∀ circuit x, evalCircuit evaluator (bitsAppend (compile circuit) x) =
      evalCircuit circuit.val x := by
  intro correct
  let projection : Fin 77826 → GateCountBounded 1 77826 1 := fun i =>
    ⟨Circuit.wiring Boolean.signature (fun _ => i), by simp⟩
  have capacity := projectionCapacity evaluator (compile ∘ projection) (by
    intro i x
    exact congrFun (correct (projection i) x) 0)
  have bound : bridgeSizeBound 1 = 77824 := by decide
  omega

end Obfuscation.Sanity
