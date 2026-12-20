module

public import Obfuscation.Lib.Univ.ShapeTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev CircuitCode := List (Boolean.Op × List ℕ) × List ℕ

/-- Relabel the wire indices in a raw circuit code, retaining its gates and output order. -/
def relabelCode (rename : ℕ → ℕ) (code : CircuitCode) : CircuitCode :=
  (code.1.map fun gate => (gate.1, gate.2.map rename), code.2.map rename)

/-- Numbered program lines and outputs respect a compatible renaming of their typed wires. -/
theorem code_mapInputs {n n' o : ℕ} (C : def_circuit n o) (f : Fin n → Fin n')
    (rename : ℕ → ℕ)
    (hRename : ∀ {g : ℕ} (w : Wire n g), (w.mapInputs f).toNat = rename w.toNat) :
    (C.mapInputs f).code = relabelCode rename C.code := by
  have hLine {g : ℕ} (line : Line Boolean.signature n g) :
      (line.mapInputs f).code = (line.code.1, line.code.2.map rename) := by
    simp only [Line.code, Line.mapInputs, List.map_ofFn, Function.comp_def]
    congr
    funext i
    exact hRename (line.wires i)
  have hProg {g : ℕ} (p : Program Boolean.signature n g) :
      (p.mapInputs f).code = p.code.map fun gate => (gate.1, gate.2.map rename) := by
    induction p with
    | empty => rfl
    | gate p line ih =>
      simp only [Program.mapInputs_gate, Program.code_gate, List.map_append, List.map_singleton, ih, hLine]
  refine Prod.ext (hProg C.program) ?_
  simp only [Circuit.code, Circuit.mapInputs, relabelCode, List.map_ofFn, Function.comp_def]
  congr
  funext j
  exact hRename (C.outputs j)

/-- Padding leaves the original program ports in place and shifts every following wire. -/
def padWire (raw padded wire : ℕ) : ℕ :=
  if wire < raw then wire else padded + (wire - raw)

/-- Numbered code for the padded evaluator is a direct wire renaming of the raw code. -/
theorem paddedEvaluator_code {S n o : ℕ} (U : BridgeUniversal S n o) (hS : 0 < S) :
    (U.paddedEvaluator hS).code =
      relabelCode (padWire (bridgeProgramWidth S) (bridgePaddedProgramWidth S)) U.evaluator.code := by
  unfold BridgeUniversal.paddedEvaluator
  apply code_mapInputs
  intro g w
  cases w with
  | input i =>
    induction i using Fin.addCases with
    | left j =>
      have hj := j.isLt
      simp [padWire, Wire.mapInputs, hj]
    | right j =>
      simp [padWire, Wire.mapInputs]
  | gate j =>
    simp [padWire, Wire.mapInputs, Nat.add_assoc]

private theorem binaryPadWire {α : Type} {enc : α ↪ List Bool}
    {raw padded wire : α → ℕ}
    (hRaw : ComputableInPolyTime raw enc encNat) (hPadded : ComputableInPolyTime padded enc encNat)
    (hWire : ComputableInPolyTime wire enc encNat) :
    ComputableInPolyTime (fun a => padWire (raw a) (padded a) (wire a)) enc encNat := by
  have hLt := binary_lt.comp (hWire.prod hRaw)
  simpa only [padWire, Function.comp_def, decide_eq_true_eq] using
    ite' hLt hWire (binary_add' hPadded (binary_sub' hWire hRaw))

/-- The padding transformation runs in polynomial time on the unary shape and binary raw code. -/
theorem paddedEvaluator_code_polyTime :
    ComputableInPolyTime (fun p : ℕ × CircuitCode => relabelCode
      (padWire (bridgeProgramWidth p.1) (bridgePaddedProgramWidth p.1)) p.2)
      (encProd encUnary (Circuit.encCode circuitGateEncoding)) (Circuit.encCode circuitGateEncoding) := by
  let encGate := Circuit.encGate circuitGateEncoding
  let encCode := Circuit.encCode circuitGateEncoding
  let encGateInput := encProd encUnary encGate
  let encWireInput := encProd encUnary encNat
  have hWire : ComputableInPolyTime (fun p : ℕ × ℕ =>
      padWire (bridgeProgramWidth p.1) (bridgePaddedProgramWidth p.1) p.2) encWireInput encNat :=
    binaryPadWire (unary_to_binary.comp (bridgeProgramWidth_polyTime.comp (fst encUnary encNat)))
      (unary_to_binary.comp (bridgePaddedProgramWidth_polyTime.comp (fst encUnary encNat)))
      (snd encUnary encNat)
  have hGate : ComputableInPolyTime (fun p : ℕ × (Boolean.Op × List ℕ) =>
      (p.2.1, p.2.2.map (padWire (bridgeProgramWidth p.1) (bridgePaddedProgramWidth p.1))))
      encGateInput encGate := by
    have hFields := snd encUnary encGate
    exact hFields.fst'.prod (mapWith hWire (fst encUnary encGate) hFields.snd')
  let encInput := encProd encUnary encCode
  have hFields := snd encUnary encCode
  have hGates := mapWith hGate (fst encUnary encCode) hFields.fst'
  have hOutputs := mapWith hWire (fst encUnary encCode) hFields.snd'
  exact hGates.prod hOutputs

/-- Polynomial-time production of the raw gate code suffices for the evaluator machine clause. -/
theorem paddedEvaluator_uniform_of_rawCode
    (hRaw : ComputableInPolyTime
      (fun p : UnivParameters => (def_univ_construction p.1 p.2.1 p.2.2).evaluator.code)
        univParameterEncoding (Circuit.encCode circuitGateEncoding)) :
    ∃ buildEvaluator : UnivParameters → List Bool,
      ComputableInPolyTime buildEvaluator univParameterEncoding encBits ∧
      ∀ S n o (hS : 0 < S), n + o ≤ S →
        buildEvaluator (S, n, o) = circuitWord (paddedUniversal S n o hS).evaluator := by
  let raw := fun p : UnivParameters => (def_univ_construction p.1 p.2.1 p.2.2).evaluator.code
  let build := fun p : UnivParameters => (Circuit.encCode circuitGateEncoding)
    (relabelCode (padWire (bridgeProgramWidth p.1) (bridgePaddedProgramWidth p.1)) (raw p))
  have hPair : ComputableInPolyTime (fun p : UnivParameters => (p.1, raw p))
      univParameterEncoding (encProd encUnary (Circuit.encCode circuitGateEncoding)) :=
    (fst encUnary _).prod hRaw
  refine ⟨build, (paddedEvaluator_code_polyTime.comp hPair).encoding_comp, ?_⟩
  intro S n o hS _
  change _ = (Circuit.encCode circuitGateEncoding)
    (((def_univ_construction S n o).paddedEvaluator hS).code)
  rw [paddedEvaluator_code]

end Obfuscation.Universal

end
