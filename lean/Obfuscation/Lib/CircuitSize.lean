module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Computability.Circuit.Pi

@[expose] public section

namespace Obfuscation

open Cslib.Circuits

private def wireIncidences {n g : ℕ} (p : Program Boolean.signature n g) : ℕ :=
  p.code.foldl (fun count gate => count + gate.2.length) 0

private theorem wireIncidences_gate {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) :
    wireIncidences (p.gate line) = wireIncidences p + Boolean.signature.Arity line.op := by
  simp [wireIncidences, List.foldl_append]

private theorem wireIncidences_append {n m g h : ℕ} (p : Program Boolean.signature n g)
    (feed : Fin m → Wire n g) (q : Program Boolean.signature m h) :
    wireIncidences (p.append feed q) = wireIncidences p + wireIncidences q := by
  induction q with
  | empty => simp [Program.append, wireIncidences]
  | gate q line ih =>
    rw [Program.append, wireIncidences_gate, wireIncidences_gate, ih, Nat.add_assoc]
    rfl

private theorem wireIncidences_mapInputs {n m g : ℕ} (p : Program Boolean.signature n g)
    (f : Fin n → Fin m) : wireIncidences (p.mapInputs f) = wireIncidences p := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.mapInputs_gate, wireIncidences_gate, wireIncidences_gate, ih]
    rfl

/-- The gates and their incoming wires. The remaining size is the input and output port
counts and one incoming wire per output port. -/
def circuitGateCost {n o : ℕ} (C : def_circuit n o) : ℕ :=
  C.size + C.code.1.foldl (fun count gate => count + gate.2.length) 0

theorem circuitSize_eq_ports_add_gateCost {n o : ℕ} (C : def_circuit n o) :
    circuitSize C = n + 2 * o + circuitGateCost C := by
  unfold circuitSize circuitGateCost
  omega

theorem circuitGateCost_le_circuitSize {n o : ℕ} (C : def_circuit n o) :
    circuitGateCost C ≤ circuitSize C := by
  rw [circuitSize_eq_ports_add_gateCost]
  exact Nat.le_add_left _ _

@[simp] theorem circuitGateCost_comp {n m o : ℕ} (D : def_circuit m o) (C : def_circuit n m) :
    circuitGateCost (D.comp C) = circuitGateCost C + circuitGateCost D := by
  change C.size + D.size + wireIncidences (C.program.append C.outputs D.program) =
    C.size + wireIncidences C.program + (D.size + wireIncidences D.program)
  rw [wireIncidences_append]
  omega

@[simp] theorem circuitGateCost_append {n m o : ℕ} (C : def_circuit n m) (D : def_circuit n o) :
    circuitGateCost (C.append D) = circuitGateCost C + circuitGateCost D := by
  change C.size + D.size + wireIncidences (C.program.append Wire.input D.program) =
    C.size + wireIncidences C.program + (D.size + wireIncidences D.program)
  rw [wireIncidences_append]
  omega

@[simp] theorem circuitGateCost_mapInputs {n m o : ℕ} (C : def_circuit n o) (f : Fin n → Fin m) :
    circuitGateCost (C.mapInputs f) = circuitGateCost C := by
  change C.size + wireIncidences (C.program.mapInputs f) = C.size + wireIncidences C.program
  rw [wireIncidences_mapInputs]

@[simp] theorem circuitGateCost_comapOutputs {n m o : ℕ}
    (C : def_circuit n o) (f : Fin m → Fin o) :
    circuitGateCost (C.comapOutputs f) = circuitGateCost C := rfl

@[simp] theorem circuitGateCost_wiring {n o : ℕ} (f : Fin o → Fin n) :
    circuitGateCost (Circuit.wiring Boolean.signature f) = 0 := rfl

@[simp] theorem circuitGateCost_constBitCircuit (n : ℕ) (b : Bool) :
    circuitGateCost (constBitCircuit n b) = 1 := by
  change 1 + wireIncidences (Program.empty.gate ⟨Boolean.Op.const b, Fin.elim0⟩) = 1
  rw [wireIncidences_gate]
  rfl

@[simp] theorem eval_constBitCircuit {n : ℕ} (b : Bool) (x : def_bits n) (j : Fin 1) :
    evalCircuit (constBitCircuit n b) x j = b := rfl

@[simp] theorem circuitGateCost_pi {n o : ℕ} (C : Fin o → def_circuit n 1) :
    circuitGateCost (Circuit.pi C) = ∑ j, circuitGateCost (C j) := by
  induction o with
  | zero => simp [Circuit.pi]
  | succ o ih => rw [Circuit.pi, circuitGateCost_append, ih, Fin.sum_univ_castSucc]

/-- Serial composition charges no more than both circuits' full sizes. -/
theorem circuitSize_comp_le {n m o : ℕ} (D : def_circuit m o) (C : def_circuit n m) :
    circuitSize (D.comp C) ≤ circuitSize D + circuitSize C := by
  simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_comp]
  omega

end Obfuscation

end
