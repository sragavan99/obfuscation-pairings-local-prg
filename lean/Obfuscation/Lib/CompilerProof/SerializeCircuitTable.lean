module

public import Obfuscation.Lib.CompilerProof.CountedCircuitTable
public import Obfuscation.Lib.CompilerProof.EncodeCodeRows

public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Cslib.Encoding (delimit length_delimit)
open Turing.MultiTapeTM

private def selectGateTable (s wires o : ℕ) :
    Fin ((s * (3 + (wires + wires))) + (s + 1)) →
      Fin (((s * (3 + (wires + wires))) + o * wires) + (s + 1)) :=
  Fin.addCases (Fin.castAdd (s + 1) ∘ Fin.castAdd (o * wires))
    (Fin.natAdd ((s * (3 + (wires + wires))) + o * wires))

private def selectOutputTable (s wires o : ℕ) :
    Fin (o * wires) → Fin (((s * (3 + (wires + wires))) + o * wires) + (s + 1)) :=
  Fin.castAdd (s + 1) ∘ Fin.natAdd (s * (3 + (wires + wires)))

private theorem eval_selectGateTable {s wires o : ℕ}
    (g : def_bits (s * (3 + (wires + wires)))) (outs : def_bits (o * wires))
    (count : def_bits (s + 1)) :
    bitsAppend (bitsAppend g outs) count ∘ selectGateTable s wires o = bitsAppend g count := by
  funext j
  cases j using Fin.addCases <;> simp [selectGateTable, bitsAppend]

private theorem eval_selectOutputTable {s wires o : ℕ}
    (g : def_bits (s * (3 + (wires + wires)))) (outs : def_bits (o * wires))
    (count : def_bits (s + 1)) :
    bitsAppend (bitsAppend g outs) count ∘ selectOutputTable s wires o = outs := by
  funext j
  simp only [selectOutputTable, Function.comp_apply, Fin.append_left, Fin.append_right]

/-- Serialize a table with an explicit live gate count into the fixed-width circuit codec. -/
def serializeCountedCircuitTable (s n o : ℕ) :
    def_circuit (circuitTableWidth n s o + (s + 1)) (codeLength s n o) :=
  let cap := codeWordBound s n o
  let gates := (encodeGateRows s (n + s) cap).mapInputs (selectGateTable s (n + s) o)
  let outputs := (encodeOutputRows o (n + s) cap).mapInputs (selectOutputTable s (n + s) o)
  let framedGates := (frameBufferedWord cap cap).comp gates
  let code := (appendBufferedWords cap cap cap).comp (framedGates.append outputs)
  (encodeFrame cap).comp code

theorem eval_serializeCountedCircuitTable {s n o : ℕ} (C : BoundedCircuit s n o) :
    evalCircuit (serializeCountedCircuitTable s n o) (encodeCountedCircuitTable n s o C.val.code) =
      def_code C := by
  let cap := codeWordBound s n o
  let code := C.val.code
  let gates := encList (Circuit.encGate circuitGateEncoding) code.1
  let outputs := encList encNat code.2
  have hFit : (Circuit.encCode circuitGateEncoding code).length ≤ cap := projectCodeWord_length C
  have hAll : (delimit gates ++ outputs).length ≤ cap := hFit
  have hFrame : (delimit gates).length ≤ cap := by rw [List.length_append] at hAll; omega
  have hGates : gates.length ≤ cap := by rw [length_delimit] at hFrame; omega
  have hOut : outputs.length ≤ cap := by rw [List.length_append] at hAll; omega
  have hS : code.1.length ≤ s := by
    change C.val.code.1.length ≤ _
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize _).trans C.property
  obtain ⟨hValid, hNumOutputs, hOutputWires⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := code)).mp (by change (Circuit.ofCode n o C.val.code).isSome = true; simp)
  have hArity (g : Boolean.Op × List ℕ) (hg : g ∈ code.1) :
      g.2.length = Boolean.signature.Arity g.1 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    exact (hValid.getElem j hj).1
  have hWires (g : Boolean.Op × List ℕ) (hg : g ∈ code.1) (w : ℕ) (hw : w ∈ g.2) :
      w < n + s := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    exact ((hValid.getElem j hj).2 w hw).trans_le (by omega)
  have hOutputWires' (w : ℕ) (hw : w ∈ code.2) : w < n + s :=
    (hOutputWires w hw).trans_le (by omega)
  have hGatesEval := eval_encodeGateRows code.1 hS hArity hWires hGates
  have hOutEval := eval_encodeOutputRows code.2 hNumOutputs hOutputWires' hOut
  dsimp only [serializeCountedCircuitTable]
  simp only [codeLength, circuitTableWidth, eval_comp, eval_append, eval_mapInputs, encodeCountedCircuitTable, encodeCircuitTable,
    eval_selectGateTable, eval_selectOutputTable]
  change evalCircuit (encodeFrame cap)
    (evalCircuit (appendBufferedWords cap cap cap)
      (bitsAppend (evalCircuit (frameBufferedWord cap cap) _) _)) = _
  rw [hGatesEval, hOutEval, eval_frameBufferedWord _ _ hFrame,
    eval_appendBufferedWords _ _ hFrame hOut hAll, eval_encodeFrame]
  rfl

/-- The gate bound for serializing the counted gate table and the designated output rows. -/
@[expose] def serializeCountedCircuitTableCost (s n o : ℕ) : ℕ :=
  let cap := codeWordBound s n o
  encodeGateRowsCost s (n + s) cap + (2 * cap + 1) +
    o * (wireTokenCost (n + s) cap + appendWordCost cap) + frameWordCost cap cap +
    appendWordCost cap + (2 * cap + 1) * (6 * cap + 12)

theorem gateCost_serializeCountedCircuitTable_le (s n o : ℕ) :
    circuitGateCost (serializeCountedCircuitTable s n o) ≤ serializeCountedCircuitTableCost s n o := by
  let cap := codeWordBound s n o
  have hGs := gateCost_encodeGateRows_le s (n + s) cap
  have hOs := gateCost_encodeOutputRows_le o (n + s) cap
  have hF : circuitGateCost (frameBufferedWord cap cap) ≤ frameWordCost cap cap :=
    gateCost_frameBufferedWord_le _ _
  have hJoin : circuitGateCost (appendBufferedWords cap cap cap) ≤ appendWordCost cap :=
    gateCost_appendBufferedWords_le _ _ _
  have hFin := gateCost_encodeFrame_le cap
  change circuitGateCost _ ≤ encodeGateRowsCost s (n + s) cap + (2 * cap + 1) +
    o * (wireTokenCost (n + s) cap + appendWordCost cap) + frameWordCost cap cap +
    appendWordCost cap + (2 * cap + 1) * (6 * cap + 12)
  have hEq : circuitGateCost (serializeCountedCircuitTable s n o) =
      circuitGateCost (encodeGateRows s (n + s) cap) + circuitGateCost (frameBufferedWord cap cap) +
      circuitGateCost (encodeOutputRows o (n + s) cap) +
      circuitGateCost (appendBufferedWords cap cap cap) + circuitGateCost (encodeFrame cap) := by
    simp only [serializeCountedCircuitTable, codeLength, circuitTableWidth, circuitGateCost_comp, circuitGateCost_append,
      circuitGateCost_mapInputs]
    rfl
  rw [hEq]
  omega

end Obfuscation.Compiler

end
