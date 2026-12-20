module

public import Obfuscation.Lib.CircuitSize
public import CslibFrontier.Computability.Circuit.FanIn

/-!
Relates `circuitSize` to gate arities and weighted program costs.

Outside Lean: CslibFrontier.Computability.Circuit.Encoding.Basic (`Circuit.code`,
`Program.code_gate`, `Line.length_code_snd`),
CslibFrontier.Computability.Circuit.FanIn (`Circuit.totalFanIn`),
Cslib.Computability.Circuit.Simulation (`Program.cost_gate`, `Program.cost_const`),
CslibFrontier.Computability.Circuit.Simulation (`Program.cost_eq_sum`),
and Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_add_distrib`).
-/

@[expose] public section

namespace Obfuscation

open Cslib.Circuits

private theorem program_wire_count {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    p.code.foldl (fun count gate => count + gate.2.length) 0 = p.cost σ.Arity := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [Program.code_gate, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Program.cost_gate, Line.length_code_snd, ih]

/-- The program contribution to circuit size counts each gate and each incoming gate wire. -/
theorem circuitGateCost_eq_size_add_totalFanIn {n o : ℕ} (C : def_circuit n o) :
    circuitGateCost C = C.size + C.totalFanIn := by
  change C.size + C.program.code.foldl (fun count gate => count + gate.2.length) 0 =
    C.size + C.program.cost Boolean.signature.Arity
  rw [program_wire_count]

/-- `circuitSize` counts an input port once, an output port and its incoming wire separately,
and each gate together with its incoming wires. -/
theorem circuitSize_eq_ports_add_size_add_totalFanIn {n o : ℕ} (C : def_circuit n o) :
    circuitSize C = n + 2 * o + C.size + C.totalFanIn := by
  simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_eq_size_add_totalFanIn, Nat.add_assoc]

/-- Each De Morgan operation has weight one for its gate plus its arity for its wires. -/
theorem circuitGateCost_eq_program_cost {n o : ℕ} (C : def_circuit n o) :
    circuitGateCost C = C.program.cost (fun op => 1 + Boolean.signature.Arity op) := by
  rw [circuitGateCost_eq_size_add_totalFanIn]
  change C.size + C.program.cost Boolean.signature.Arity = _
  calc
    C.size + C.program.cost Boolean.signature.Arity =
        C.program.cost (fun _ => 1) + C.program.cost Boolean.signature.Arity := by
      rw [Program.cost_const, Nat.one_mul]
    _ = _ := by simp only [Program.cost_eq_sum, Finset.sum_add_distrib]

/-- To use the program-cost algebra for circuit size, add the input ports and two per output. -/
theorem circuitSize_eq_ports_add_programCost {n o : ℕ} (C : def_circuit n o) :
    circuitSize C = n + 2 * o + C.program.cost (fun op => 1 + Boolean.signature.Arity op) := by
  rw [circuitSize_eq_ports_add_gateCost, circuitGateCost_eq_program_cost]

end Obfuscation

end
