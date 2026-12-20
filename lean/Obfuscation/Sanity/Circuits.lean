module

public import Obfuscation.Defs.Circuits

namespace Obfuscation.Sanity

open Cslib.Circuits

private def pair : def_bits 2 := bitsAppend (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)

-- def:bits. Both indices are present, including the leading zero.
example : List.ofFn pair = [false, true] := by decide

-- Reversing the convention on concatenation changes the first bit.
example : bitsLeft (m := 1) pair 0 ≠ true := by decide

private def andGate : def_circuit 2 1 :=
  ⟨.gate .empty ⟨.and, fun i => .input i⟩, fun _ => .gate 0⟩

-- def:circuit. The AND has three ports, one gate and three wire incidences.
example : circuitSize andGate = 7 ∧ evalCircuit andGate (fun _ => true) 0 = true := by decide

-- An OR gate would return true on these inputs.
example : evalCircuit andGate pair 0 ≠ true := by decide

private def projection (i : Fin 2) : BoundedCircuit 4 2 1 :=
  ⟨Circuit.wiring Boolean.signature (fun _ => i), by change 4 ≤ 4; exact le_rfl⟩

-- The unused input still contributes a port.
example : circuitSize (projection 0).val = 4 := by decide

private def wireCodeBit : Fin (codeLength 4 2 1) := ⟨3, by decide⟩

-- def:code. This wire number is zero in the first projection.
example : def_code (projection 0) wireCodeBit = false := by decide

-- Encoding only the empty gate list loses the designated output wire.
example : def_code (projection 0) wireCodeBit ≠ def_code (projection 1) wireCodeBit := by decide

end Obfuscation.Sanity
