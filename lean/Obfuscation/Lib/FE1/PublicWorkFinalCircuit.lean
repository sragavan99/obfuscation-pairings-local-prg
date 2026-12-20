module

public import Obfuscation.Lib.FE1.PublicWorkMachine
public import Obfuscation.Lib.FE1.PublicWorkRegisters

/-!
Checks the circuit, printer, and running machine obtained from a completed
encryption network and its ordered ciphertext wires.
Outside Lean: Lean's `List.map_ofFn` and `List.ofFn_get`.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork.Network

private theorem ofFn_read {α β : Type} (xs : List α) (f : α → β) :
    (List.ofFn fun i => f (xs.get i)) = xs.map f := by
  calc
    _ = (List.ofFn xs.get).map f := (List.map_ofFn ..).symm
    _ = _ := by rw [List.ofFn_get]

/-- A typed list of retained wires determines the output circuit and both execution endpoints. -/
theorem certifyOutputList {message tapeWidth n o : ℕ} (N : Network (message + tapeWidth) n)
    (wires : List (Fin n)) (hLength : wires.length = o)
    (print : PrinterInput → List Bool) (p : PrinterInput)
    (hPrint : print p = printSteps (message + tapeWidth) N.rawSteps (wires.map Fin.val))
    (ciphertext : def_bits message → def_bits tapeWidth → List Bool)
    (hEval : ∀ x tape, wires.map (N.registers (bitsAppend x tape)) = ciphertext x tape) :
    ∃ enc : def_circuit (message + tapeWidth) o,
      circuitSize enc = message + tapeWidth + 2 * o + N.gateCost ∧
      print p = circuitWord enc ∧
      ∀ x tape, List.ofFn (evalCircuit enc (bitsAppend x tape)) = ciphertext x tape ∧
        runPrinted print (p.1, p.2, List.ofFn x, List.ofFn tape) = ciphertext x tape := by
  subst o
  let enc := N.outputCircuit wires.get
  have hWord : print p = circuitWord enc := by
    rw [hPrint]
    simpa only [ofFn_read] using printSteps_word N wires.get
  refine ⟨enc, N.size_outputCircuit wires.get, hWord, fun x tape => ?_⟩
  have hEndpoint : List.ofFn (evalCircuit enc (bitsAppend x tape)) = ciphertext x tape := by
    change List.ofFn (evalCircuit (N.outputCircuit wires.get) (bitsAppend x tape)) = _
    rw [N.eval_outputCircuit]
    exact (ofFn_read wires (N.registers (bitsAppend x tape))).trans (hEval x tape)
  exact ⟨hEndpoint, (runPrinted_word print p enc x tape hWord).trans hEndpoint⟩

end Obfuscation.FE1.PublicWorkNetwork.Network

end
