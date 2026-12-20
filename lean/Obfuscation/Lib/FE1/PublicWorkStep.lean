module

public import Obfuscation.Lib.FE1.PublicWorkBatch
public import Obfuscation.Lib.FE1.QuadraticCircuit

/-!
Outside Lean: cslib and cslib-frontier's `Circuit.eval_comp`, `Circuit.eval_parallel`,
`Circuit.eval_comapOutputs`, `Circuit.code_comp`, and Lean's `List.ofFn_fin_append`.
This file checks composition of local register jobs and transport of their
register references through typed circuit evaluation and raw code emission.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork.Step

open Cslib.Circuits

/-- Read a word from existing registers with no gates. -/
def read {n o : ℕ} (wires : Fin o → Fin n) : Step n o :=
  ⟨o, wires, Circuit.id Boolean.signature o⟩

/-- A local computation without dynamic inputs. -/
def noInputs {n o : ℕ} (C : def_circuit 0 o) : Step n o := ⟨0, Fin.elim0, C⟩

/-- Apply a circuit to the output of a local job. -/
def serial {n o p : ℕ} (C : def_circuit o p) (S : Step n o) : Step n p :=
  ⟨S.inputs, S.wires, C.comp S.circuit⟩

/-- Two local jobs each refer to the same original registers. -/
def parallel {n o p : ℕ} (S : Step n o) (T : Step n p) : Step n (o + p) :=
  ⟨S.inputs + T.inputs, Fin.append S.wires T.wires, S.circuit.parallel T.circuit⟩

/-- Reorder the output of a local job with free wiring. -/
def outputMap {n o p : ℕ} (f : Fin p → Fin o) (S : Step n o) : Step n p :=
  ⟨S.inputs, S.wires, S.circuit.comapOutputs f⟩

/-- Interpret a local job on its named registers. -/
def evaluate {n o : ℕ} (S : Step n o) (x : def_bits n) : def_bits o :=
  evalCircuit S.circuit (x ∘ S.wires)

@[simp] theorem evaluate_read {n o : ℕ} (wires : Fin o → Fin n) (x : def_bits n) :
    (read wires).evaluate x = x ∘ wires := rfl

@[simp] theorem evaluate_noInputs {n o : ℕ} (C : def_circuit 0 o) (x : def_bits n) :
    (noInputs C).evaluate x = evalCircuit C Fin.elim0 := by
  apply congrArg (evalCircuit C)
  exact Subsingleton.elim _ _

@[simp] theorem evaluate_serial {n o p : ℕ} (C : def_circuit o p) (S : Step n o) (x : def_bits n) :
    (serial C S).evaluate x = evalCircuit C (S.evaluate x) := Circuit.eval_comp ..

@[simp] theorem evaluate_parallel {n o p : ℕ} (S : Step n o) (T : Step n p) (x : def_bits n) :
    (S.parallel T).evaluate x = bitsAppend (S.evaluate x) (T.evaluate x) := by
  have wires : x ∘ Fin.append S.wires T.wires = bitsAppend (x ∘ S.wires) (x ∘ T.wires) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp only [bitsAppend, Function.comp_apply, Fin.append_left]
    | right j => simp only [bitsAppend, Function.comp_apply, Fin.append_right]
  simp only [evaluate, parallel, wires, eval_parallel_words]

@[simp] theorem evaluate_outputMap {n o p : ℕ} (f : Fin p → Fin o) (S : Step n o) (x : def_bits n) :
    (outputMap f S).evaluate x = S.evaluate x ∘ f := rfl

@[simp] theorem gateCost_read {n o : ℕ} (wires : Fin o → Fin n) : circuitGateCost (read wires).circuit = 0 := rfl

@[simp] theorem gateCost_serial {n o p : ℕ} (C : def_circuit o p) (S : Step n o) :
    circuitGateCost (serial C S).circuit = circuitGateCost S.circuit + circuitGateCost C :=
  circuitGateCost_comp C S.circuit

@[simp] theorem gateCost_parallel {n o p : ℕ} (S : Step n o) (T : Step n p) :
    circuitGateCost (S.parallel T).circuit = circuitGateCost S.circuit + circuitGateCost T.circuit :=
  FE1.gateCost_parallel S.circuit T.circuit

@[simp] theorem gateCost_outputMap {n o p : ℕ} (f : Fin p → Fin o) (S : Step n o) :
    circuitGateCost (outputMap f S).circuit = circuitGateCost S.circuit := rfl

theorem rawInputs_parallel {n o p : ℕ} (S : Step n o) (T : Step n p) :
    (S.parallel T).raw.1 = S.raw.1 ++ T.raw.1 := by
  unfold raw parallel
  change List.ofFn (fun i => (Fin.append S.wires T.wires i).val) = _
  rw [show (fun i => (Fin.append S.wires T.wires i).val) =
      Fin.append (fun i => (S.wires i).val) (fun i => (T.wires i).val) from ?_, List.ofFn_fin_append]
  funext i
  cases i using Fin.addCases with
  | left j => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

end Obfuscation.FE1.PublicWorkNetwork.Step

end
