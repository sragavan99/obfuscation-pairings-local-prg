module

public import Obfuscation.Lib.Size.ProgramCost
public import CslibFrontier.Computability.Circuit.Iteration
public import CslibFrontier.Computability.Circuit.Replication

/-!
Exact circuit sizes for the standard circuit combinators.

Outside Lean: CslibFrontier.Computability.Circuit.Simulation
(`Circuit.cost_program_comp`, `cost_program_append`, `cost_program_pi`,
`cost_program_wiring`, `cost_program_simulate`), CslibFrontier.Computability.Circuit.Parallel
(`Circuit.cost_program_parallel`), CslibFrontier.Computability.Circuit.Replication
(`Circuit.cost_program_parallelFamily`, `cost_program_replicate`),
CslibFrontier.Computability.Circuit.Iteration (`Circuit.cost_program_iterate`),
Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_add_distrib`, `Finset.sum_const`),
Mathlib.Data.Fintype.Card (`Finset.card_univ`, `Fintype.card_fin`),
Mathlib.Algebra.Group.Nat.Defs (`Nat.nsmul_eq_mul`), and Mathlib.Tactic.Ring (`ring`).
-/

@[expose] public section

namespace Obfuscation

open Cslib.Circuits

/-- Serial composition uses the intermediate wires internally. The port charges of the
two constituent circuits exceed the charge of the composite by three per intermediate wire. -/
theorem circuitSize_comp_add_ports {n m o : ℕ} (D : def_circuit m o) (C : def_circuit n m) :
    circuitSize (D.comp C) + 3 * m = circuitSize C + circuitSize D := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_comp]
  omega

/-- Appending on common inputs charges the input ports once. -/
theorem circuitSize_append_add_inputPorts {n m o : ℕ} (C : def_circuit n m)
    (D : def_circuit n o) :
    circuitSize (C.append D) + n = circuitSize C + circuitSize D := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_append]
  omega

/-- The circuits in a scalar family share the new circuit's input ports. -/
theorem circuitSize_pi {n o : ℕ} (cs : Fin o → def_circuit n 1) :
    circuitSize (Circuit.pi cs) = n + 2 * o + ∑ j, circuitGateCost (cs j) := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_pi,
    circuitGateCost_eq_program_cost]

/-- Pure wiring has only the input and output charges. -/
theorem circuitSize_wiring {n o : ℕ} (select : Fin o → Fin n) :
    circuitSize (Circuit.wiring Boolean.signature select) = n + 2 * o := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_wiring, Nat.add_zero]

/-- In a simulated circuit, each replaced gate contributes the internal cost of its replacement. -/
theorem circuitSize_simulate {σ : Signature} {n o : ℕ} (C : Circuit σ n o)
    (impl : ∀ op : σ.Op, def_circuit (σ.Arity op) 1) :
    circuitSize (C.simulate impl) =
      n + 2 * o + C.program.cost (fun op => circuitGateCost (impl op)) := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_simulate,
    circuitGateCost_eq_program_cost]

/-- Disjoint inputs preserve all port charges, so the full circuit sizes add. -/
theorem circuitSize_parallel {n m p q : ℕ} (C : def_circuit n m) (D : def_circuit p q) :
    circuitSize (C.parallel D) = circuitSize C + circuitSize D := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_parallel]
  omega

/-- A family of circuits on disjoint blocks has additive circuit size. -/
theorem circuitSize_parallelFamily {k n o : ℕ} (cs : Fin k → def_circuit n o) :
    circuitSize (Circuit.parallelFamily cs) = ∑ j, circuitSize (cs j) := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_parallelFamily,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  ring

/-- Replication on disjoint blocks multiplies the full circuit size. -/
theorem circuitSize_replicate {n o : ℕ} (C : def_circuit n o) (k : ℕ) :
    circuitSize (C.replicate k) = k * circuitSize C := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_replicate]
  ring

/-- Iteration with a fixed interface charges ports once and multiplies internal costs. -/
theorem circuitSize_iterate {n : ℕ} (C : def_circuit n n) (k : ℕ) :
    circuitSize (C.iterate k) = n + 2 * n + k * circuitGateCost C := by
  simp only [circuitSize_eq_ports_add_programCost, Circuit.cost_program_iterate,
    circuitGateCost_eq_program_cost]

end Obfuscation

end
