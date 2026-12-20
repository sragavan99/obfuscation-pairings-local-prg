module

public import Obfuscation.Lib.CompilerProof.CodeGates
public import Obfuscation.Lib.CompilerProof.EncodedEvaluation
public import Obfuscation.Lib.CompilerProof.UniformCircuitCode

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- Stream buffers hold the circuit code and can read a complete three-bit operation tag. -/
abbrev circuitStreamWidth (s n o : ℕ) : ℕ := max 3 (codeWordBound s n o)

private def outerPayload (cap width : ℕ) : def_circuit (2 * cap + 1) width :=
  (resizeCircuit cap width).comp ((decodeFrame cap).comapOutputs (Fin.castAdd (cap + 1)))

private theorem eval_outerPayload {cap width : ℕ} (word : List Bool) (hword : word.length ≤ cap) :
    evalCircuit (outerPayload cap width) (BitString.ofList (2 * cap + 1) (BitString.padWord cap word)) =
      BitString.ofList width word := by
  simp only [outerPayload, eval_comp, eval_comapOutputs, BitString.padWord, eval_decodeFrame _ _ hword,
    bufferedWord, eval_resizeCircuit]
  rw [show bitsAppend (BitString.ofList cap word) (oneHot ⟨word.length, by omega⟩) ∘
      Fin.castAdd (cap + 1) = BitString.ofList cap word from funext (Fin.append_left _ _)]
  exact resize_ofList_of_length_le _ hword

private theorem gateCost_outerPayload_le (cap width : ℕ) :
    circuitGateCost (outerPayload cap width) ≤ (2 * cap + 1) * (3 * cap + 9) + 1 := by
  simpa only [outerPayload, circuitGateCost_comp, circuitGateCost_comapOutputs] using
    Nat.add_le_add (gateCost_decodeFrame_le cap) (gateCost_resizeCircuit_le cap width)

private def splitStreams (width : ℕ) : def_circuit width (width + width) :=
  (popFrame width width).comapOutputs (Fin.addCases
    (Fin.castAdd width ∘ Fin.castAdd (width + 1)) (Fin.natAdd (width + (width + 1))))

private theorem eval_splitStreams {width : ℕ} (gates outputs : List Bool)
    (fit : (Cslib.Encoding.delimit gates ++ outputs).length ≤ width) :
    evalCircuit (splitStreams width)
      (BitString.ofList width (Cslib.Encoding.delimit gates ++ outputs)) =
      bitsAppend (BitString.ofList width gates) (BitString.ofList width outputs) := by
  have hGates : gates.length ≤ width := by
    rw [List.length_append, Cslib.Encoding.length_delimit] at fit
    omega
  simp only [splitStreams, eval_comapOutputs, eval_popFrame _ _ hGates fit, bufferedWord]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left, Function.comp_apply, bitsAppend, Fin.append_left]
  · simp only [Fin.addCases_right, Function.comp_apply, bitsAppend, Fin.append_right]

/-- Split the fixed-length circuit encoding into its two framed lists. -/
def circuitStreams (s n o : ℕ) :
    def_circuit (codeLength s n o) (circuitStreamWidth s n o + circuitStreamWidth s n o) :=
  (splitStreams (circuitStreamWidth s n o)).comp
    (outerPayload (codeWordBound s n o) (circuitStreamWidth s n o))

theorem eval_circuitStreams {s n o : ℕ} (c : BoundedCircuit s n o) :
    evalCircuit (circuitStreams s n o) (def_code c) =
      bitsAppend
        (BitString.ofList (circuitStreamWidth s n o)
          (encList (Circuit.encGate circuitGateEncoding) c.val.code.1))
        (BitString.ofList (circuitStreamWidth s n o) (encList encNat c.val.code.2)) := by
  have hc : (Circuit.encCode circuitGateEncoding c.val.code).length ≤ codeWordBound s n o :=
    projectCodeWord_length c
  simp only [circuitStreams, def_code, codeLength, eval_comp]
  rw [eval_outerPayload _ hc, Circuit.encCode, Cslib.Encoding.encProd_apply]
  exact eval_splitStreams _ _ (hc.trans (Nat.le_max_right 3 _))

theorem gateCost_circuitStreams_le (s n o : ℕ) :
    circuitGateCost (circuitStreams s n o) ≤
      let c := codeWordBound s n o
      let w := circuitStreamWidth s n o
      (2 * c + 1) * (3 * c + 9) + 1 +
      ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3)) := by
  dsimp only
  simp only [circuitStreams, codeLength, circuitGateCost_comp, splitStreams, circuitGateCost_comapOutputs]
  exact Nat.add_le_add (gateCost_outerPayload_le _ _) (gateCost_popFrame_le _ _)

/-- Decode the two streams using the bounded parser for the head gate. -/
def decodeCircuitTableWith (s n o : ℕ)
    (pop : def_circuit (circuitStreamWidth s n o)
      ((3 + ((n + s) + (n + s))) + circuitStreamWidth s n o)) :
    def_circuit (codeLength s n o) (circuitTableWidth n s o) :=
  (parallelCircuit (decodeRows pop s) (decodeRows (popWire (circuitStreamWidth s n o) (n + s)) o)).comp
    (circuitStreams s n o)

theorem eval_decodeCircuitTableWith {s n o : ℕ}
    (pop : def_circuit (circuitStreamWidth s n o)
      ((3 + ((n + s) + (n + s))) + circuitStreamWidth s n o))
    (hpop₀ : evalCircuit pop (BitString.ofList (circuitStreamWidth s n o) []) =
      bitsAppend (encodeTableGate (n + s) (.const false, []))
        (BitString.ofList (circuitStreamWidth s n o) []))
    (hpop : ∀ (g : Boolean.Op × List ℕ) (tail : List Bool),
      g.2.length = Boolean.signature.Arity g.1 → (∀ i ∈ g.2, i < n + s) →
      (Cslib.Encoding.delimit (Circuit.encGate circuitGateEncoding g) ++ tail).length ≤
        circuitStreamWidth s n o →
      evalCircuit pop (BitString.ofList (circuitStreamWidth s n o)
        (Cslib.Encoding.delimit (Circuit.encGate circuitGateEncoding g) ++ tail)) =
      bitsAppend (encodeTableGate (n + s) g) (BitString.ofList (circuitStreamWidth s n o) tail))
    (c : BoundedCircuit s n o) :
    evalCircuit (decodeCircuitTableWith s n o pop) (def_code c) = encodeCircuitTable n s o c.val.code := by
  obtain ⟨hGates, hOut, hWires⟩ :=
    (Circuit.isSome_ofCode_iff (n := n) (m := o) (code := c.val.code)).mp (by simp)
  have hCount : c.val.code.1.length ≤ s := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize c.val).trans c.property
  have hCode : (circuitWord c.val).length ≤ circuitStreamWidth s n o :=
    (projectCodeWord_length c).trans (Nat.le_max_right 3 _)
  simp only [circuitWord, Circuit.encCode, Cslib.Encoding.length_encProd] at hCode
  have hgates : (encList (Circuit.encGate circuitGateEncoding) c.val.code.1).length ≤
      circuitStreamWidth s n o := by omega
  have houtputs : (encList encNat c.val.code.2).length ≤ circuitStreamWidth s n o := by omega
  have hvalid : ∀ g ∈ c.val.code.1,
      g.2.length = Boolean.signature.Arity g.1 ∧ ∀ i ∈ g.2, i < n + s := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have h := hGates.getElem j hj
    exact ⟨h.1, fun i hi => by have := h.2 i hi; omega⟩
  have hg := eval_decodeRows pop (Circuit.encGate circuitGateEncoding)
    (encodeTableGate (n + s)) (encodeTableGate (n + s) (.const false, []))
    (fun g => g.2.length = Boolean.signature.Arity g.1 ∧ ∀ i ∈ g.2, i < n + s)
    hpop₀ (fun g rest hg hfit => by
      rw [encList_cons] at hfit ⊢
      exact hpop _ _ hg.1 hg.2 hfit) s c.val.code.1 hvalid hgates
  have ho := eval_decodeWireRows (circuitStreamWidth s n o) (n + s) o
    (show 1 ≤ circuitStreamWidth s n o from le_trans (by decide) (Nat.le_max_left ..))
    c.val.code.2 (fun i hi => by have := hWires i hi; omega) houtputs
  rw [decodeCircuitTableWith, eval_comp, eval_circuitStreams, eval_parallelCircuit, hg, ho,
    encodeCircuitTable]
  apply congrArg₂ bitsAppend
  · congr 1
    funext j
    rw [List.getD_eq_getElem?_getD]
    cases c.val.code.1[j.val]? <;> rfl
  · congr 1
    funext j
    have hj : j.val < c.val.code.2.length := by rw [hOut]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl

theorem gateCost_decodeCircuitTableWith_le {s n o : ℕ}
    (pop : def_circuit (circuitStreamWidth s n o)
      ((3 + ((n + s) + (n + s))) + circuitStreamWidth s n o)) :
    circuitGateCost (decodeCircuitTableWith s n o pop) ≤
      let c := codeWordBound s n o
      let w := circuitStreamWidth s n o
      ((2 * c + 1) * (3 * c + 9) + 1 +
        ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3))) +
      s * circuitGateCost pop +
      o * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3) +
        (n + s) * (12 * w + 9)) := by
  simp only [decodeCircuitTableWith, circuitGateCost_comp, gateCost_parallelCircuit, gateCost_decodeRows]
  rw [← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right (gateCost_circuitStreams_le s n o) _)
    (Nat.mul_le_mul_left _ (gateCost_popWire_le _ _))

/-- Decode the frozen padded circuit encoding into gate rows and output addresses. -/
def decodeCircuitTable (s n o : ℕ) : def_circuit (codeLength s n o) (circuitTableWidth n s o) :=
  decodeCircuitTableWith s n o (popGate (circuitStreamWidth s n o) (n + s))

theorem eval_decodeCircuitTable {s n o : ℕ} (c : BoundedCircuit s n o) :
    evalCircuit (decodeCircuitTable s n o) (def_code c) = encodeCircuitTable n s o c.val.code := by
  have width : 3 ≤ circuitStreamWidth s n o := Nat.le_max_left _ _
  exact eval_decodeCircuitTableWith _ (eval_popGate_empty (by omega))
    (fun g tail hg hwires hfit => eval_popGate width g hg hwires tail hfit) c

theorem gateCost_decodeCircuitTable_le (s n o : ℕ) :
    circuitGateCost (decodeCircuitTable s n o) ≤
      let c := codeWordBound s n o
      let w := circuitStreamWidth s n o
      ((2 * c + 1) * (3 * c + 9) + 1 +
        ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3))) +
      s * circuitGateCost (popGate w (n + s)) +
      o * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3) +
        (n + s) * (12 * w + 9)) :=
  gateCost_decodeCircuitTableWith_le _

/-- A circuit that evaluates the frozen padded code followed by the input data. -/
def evaluatePaddedCode (s n o : ℕ) : def_circuit (codeLength s n o + n) o :=
  (tableEvaluator n s o).comp
    (parallelCircuit (decodeCircuitTable s n o) (Circuit.id Boolean.signature n))

theorem eval_evaluatePaddedCode {s n o : ℕ} (c : BoundedCircuit s n o) (x : def_bits n) :
    evalCircuit (evaluatePaddedCode s n o) (bitsAppend (def_code c) x) = evalCircuit c.val x := by
  rw [evaluatePaddedCode, eval_comp, eval_parallelCircuit, eval_id, eval_decodeCircuitTable,
    eval_tableEvaluator]

theorem gateCost_evaluatePaddedCode_le (s n o : ℕ) :
    circuitGateCost (evaluatePaddedCode s n o) ≤ circuitGateCost (decodeCircuitTable s n o) +
      (1 + s * (12 * (n + s) + 66) + o * (6 * (n + s) + 3)) := by
  have hzero : circuitGateCost (Circuit.id Boolean.signature n) = 0 := rfl
  rw [evaluatePaddedCode, circuitGateCost_comp, gateCost_parallelCircuit, hzero, Nat.add_zero]
  exact Nat.add_le_add_left (gateCost_tableEvaluator_le n s o) _

end Obfuscation.Compiler

end
