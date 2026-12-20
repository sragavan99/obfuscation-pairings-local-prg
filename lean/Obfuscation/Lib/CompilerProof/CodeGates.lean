module

public import Obfuscation.Lib.CompilerProof.CodeList
public import Obfuscation.Lib.CompilerProof.EncodedEvaluation

public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Cslib.Encoding (delimit length_delimit)
open Turing.MultiTapeTM

private def maskGateAddresses (wires : ℕ) :
    def_circuit (3 + (wires + wires)) (3 + (wires + wires)) :=
  let tag0 : Formula Boolean.signature (3 + (wires + wires)) :=
    .input (Fin.castAdd (wires + wires) 0)
  let tag1 : Formula Boolean.signature (3 + (wires + wires)) :=
    .input (Fin.castAdd (wires + wires) 1)
  let first := Circuit.pi fun j : Fin wires =>
    ((tag0.or tag1).and (.input (Fin.natAdd 3 (Fin.castAdd wires j)))).toCircuit
  let second := Circuit.pi fun j : Fin wires =>
    (tag0.and (.input (Fin.natAdd 3 (Fin.natAdd wires j)))).toCircuit
  (Circuit.wiring Boolean.signature (Fin.castAdd (wires + wires) : Fin 3 → _)).append
    (first.append second)

private theorem eval_maskGateAddresses {wires : ℕ} (tag : def_bits 3)
    (first second : def_bits wires) :
    evalCircuit (maskGateAddresses wires) (bitsAppend tag (bitsAppend first second)) =
      bitsAppend tag (bitsAppend (fun j => (tag 0 || tag 1) && first j)
        (fun j => tag 0 && second j)) := by
  simp only [maskGateAddresses, eval_append, Circuit.eval_pi, Formula.eval_toCircuit,
    Formula.eval_and, Formula.eval_or, Formula.eval_input, Fin.append_left, Fin.append_right]
  congr 1
  exact left_append _ _

private theorem gateCost_maskGateAddresses_le (wires : ℕ) :
    circuitGateCost (maskGateAddresses wires) ≤ 9 * wires := by
  simp only [maskGateAddresses, circuitGateCost_append, circuitGateCost_wiring, Nat.zero_add,
    circuitGateCost_pi]
  have firstBound (j : Fin wires) := gateCost_formula_le
    (((Formula.input (σ := Boolean.signature) (Fin.castAdd (wires + wires) (0 : Fin 3))).or
      (.input (Fin.castAdd (wires + wires) (1 : Fin 3)))).and
      (.input (Fin.natAdd 3 (Fin.castAdd wires j))))
  have secondBound (j : Fin wires) := gateCost_formula_le
    ((Formula.input (σ := Boolean.signature) (Fin.castAdd (wires + wires) (0 : Fin 3))).and
      (.input (Fin.natAdd 3 (Fin.natAdd wires j))))
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => firstBound j)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => secondBound j)
  calc
    _ ≤ wires * 6 + wires * 3 := by simpa using Nat.add_le_add hf hs
    _ = _ := by omega

private def extractFrameBits (width out : ℕ) : def_circuit (width + (width + 1)) out :=
  (resizeCircuit width out).comp (Circuit.wiring Boolean.signature (Fin.castAdd (width + 1) :
    Fin width → Fin (width + (width + 1))))

private theorem eval_extractFrameBits {width out : ℕ} (word : List Bool) (h : word.length ≤ width) :
    evalCircuit (extractFrameBits width out) (bufferedWord width word h) =
      Cslib.BitString.ofList out word := by
  simp only [extractFrameBits, eval_comp, eval_resizeCircuit, bufferedWord]
  have hl : evalCircuit (Circuit.wiring Boolean.signature (Fin.castAdd (width + 1))) (bufferedWord width word h) =
      Cslib.BitString.ofList width word := left_append _ _
  simp only [bufferedWord] at hl
  rw [hl, resize_ofList_of_length_le _ h]

private theorem gateCost_extractFrameBits_le (width out : ℕ) :
    circuitGateCost (extractFrameBits width out) ≤ 1 := by
  simp only [extractFrameBits, circuitGateCost_comp, circuitGateCost_wiring, Nat.zero_add]
  exact gateCost_resizeCircuit_le _ _

private def decodeGateArgs (width wires : ℕ) : def_circuit width (wires + wires) :=
  (decodeRows (popWire width wires) 2).comapOutputs (Fin.cast (Nat.two_mul wires).symm)

private theorem packTwoRows {wires : ℕ} (rows : Fin 2 → def_bits wires) :
    Cslib.BitString.blocksEquiv.symm rows ∘ Fin.cast (Nat.two_mul wires).symm =
      bitsAppend (rows 0) (rows 1) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    change Cslib.BitString.blocksEquiv.symm rows
        (Fin.cast (Nat.two_mul wires).symm (Fin.castAdd wires j)) =
      bitsAppend (rows 0) (rows 1) (Fin.castAdd wires j)
    simp only [bitsAppend, Fin.append_left]
    rw [show Fin.cast (Nat.two_mul wires).symm (Fin.castAdd wires j) =
      finProdFinEquiv ((0 : Fin 2), j) by
        apply Fin.ext
        simp [finProdFinEquiv_apply_val]]
    exact congrFun (congrFun (Cslib.BitString.block_blocksEquiv_symm rows) 0) j
  | right j =>
    change Cslib.BitString.blocksEquiv.symm rows
        (Fin.cast (Nat.two_mul wires).symm (Fin.natAdd wires j)) =
      bitsAppend (rows 0) (rows 1) (Fin.natAdd wires j)
    simp only [bitsAppend, Fin.append_right]
    rw [show Fin.cast (Nat.two_mul wires).symm (Fin.natAdd wires j) =
      finProdFinEquiv ((1 : Fin 2), j) by
        apply Fin.ext
        simp [finProdFinEquiv_apply_val, Nat.add_comm]]
    exact congrFun (congrFun (Cslib.BitString.block_blocksEquiv_symm rows) 1) j

private theorem eval_decodeGateArgs {width wires : ℕ} (hwidth : 1 ≤ width) (args : List ℕ)
    (hw : ∀ w ∈ args, w < wires) (hfit : (encList encNat args).length ≤ width) :
    evalCircuit (decodeGateArgs width wires) (Cslib.BitString.ofList width (encList encNat args)) =
      bitsAppend (optionalWire wires (some (args.getD 0 0))) (optionalWire wires (some (args.getD 1 0))) := by
  rw [decodeGateArgs, eval_comapOutputs, eval_decodeWireRows width wires 2 hwidth args hw hfit]
  exact packTwoRows _

private def decodeGateBody (width wires : ℕ) : def_circuit width (3 + (wires + wires)) :=
  (maskGateAddresses wires).comp
    ((parallelCircuit (extractFrameBits width 3) (decodeGateArgs width wires)).comp (popFrame width width))

private theorem maskGateAddress_first (wires : ℕ) (op : Boolean.Op) (args : List ℕ)
    (h : args.length = Boolean.signature.Arity op) :
    (fun j => let tag := Cslib.BitString.ofList 3 (circuitGateTag op)
      (tag 0 || tag 1) && optionalWire wires (some (args.getD 0 0)) j) = encodeTableAddress wires args[0]? := by
  funext j
  cases op <;> cases args <;> simp [circuitGateTag, Cslib.BitString.ofList, optionalWire,
    encodeTableAddress] at h ⊢

private theorem maskGateAddress_second (wires : ℕ) (op : Boolean.Op) (args : List ℕ)
    (h : args.length = Boolean.signature.Arity op) :
    (fun j => let tag := Cslib.BitString.ofList 3 (circuitGateTag op)
      tag 0 && optionalWire wires (some (args.getD 1 0)) j) = encodeTableAddress wires args[1]? := by
  funext j
  cases args with
  | nil => cases op <;> simp [circuitGateTag, Cslib.BitString.ofList, optionalWire,
      encodeTableAddress] at h ⊢
  | cons a rest =>
    cases rest <;> cases op <;> simp [circuitGateTag, Cslib.BitString.ofList, optionalWire,
      encodeTableAddress] at h ⊢

private theorem eval_decodeGateBody {width wires : ℕ} (hwidth : 3 ≤ width)
    (gate : Boolean.Op × List ℕ) (harity : gate.2.length = Boolean.signature.Arity gate.1)
    (hwires : ∀ w ∈ gate.2, w < wires) (hfit : (Circuit.encGate circuitGateEncoding gate).length ≤ width) :
    evalCircuit (decodeGateBody width wires)
      (Cslib.BitString.ofList width (Circuit.encGate circuitGateEncoding gate)) =
      encodeTableGate wires gate := by
  have hTagLen : (circuitGateTag gate.1).length = 3 := by cases gate.1 <;> rfl
  change (delimit (circuitGateTag gate.1) ++ encList encNat gate.2).length ≤ width at hfit
  change evalCircuit (decodeGateBody width wires)
    (Cslib.BitString.ofList width (delimit (circuitGateTag gate.1) ++ encList encNat gate.2)) = _
  have hArgs : (encList encNat gate.2).length ≤ width := by
    rw [List.length_append] at hfit
    omega
  simp only [decodeGateBody, eval_comp, eval_popFrame _ _ (hTagLen.le.trans hwidth) hfit,
    eval_parallelCircuit, eval_extractFrameBits, eval_decodeGateArgs (by omega : 1 ≤ width) _ hwires hArgs,
    eval_maskGateAddresses, encodeTableGate]
  rw [maskGateAddress_first wires gate.1 gate.2 harity, maskGateAddress_second wires gate.1 gate.2 harity]

private theorem eval_decodeGateBody_empty {width wires : ℕ} (hwidth : 1 ≤ width) :
    evalCircuit (decodeGateBody width wires) (Cslib.BitString.ofList width []) =
      encodeTableGate wires (.const false, []) := by
  have hargs : evalCircuit (decodeGateArgs width wires) (Cslib.BitString.ofList width []) =
      bitsAppend (optionalWire wires (some 0)) (optionalWire wires (some 0)) :=
    eval_decodeGateArgs hwidth [] (by simp) (by simp)
  simp only [decodeGateBody, eval_comp, eval_popFrame_empty (cap := width) hwidth,
    eval_parallelCircuit, eval_extractFrameBits, hargs, eval_maskGateAddresses]
  simp only [encodeTableGate, circuitGateTag, Cslib.BitString.ofList, List.getD_nil,
    Bool.or_self, Bool.false_and, List.getElem?_nil]
  apply congrArg₂ bitsAppend
  · funext j
    fin_cases j <;> rfl
  · rfl

/-- Read one framed gate record and shift its remaining stream for the next parser. -/
def popGate (width wires : ℕ) : def_circuit width ((3 + (wires + wires)) + width) :=
  let body := (decodeGateBody width wires).comp (extractFrameBits width width)
  (parallelCircuit body (Circuit.id Boolean.signature width)).comp (popFrame width width)

theorem eval_popGate {width wires : ℕ} (hwidth : 3 ≤ width) (gate : Boolean.Op × List ℕ)
    (harity : gate.2.length = Boolean.signature.Arity gate.1) (hwires : ∀ w ∈ gate.2, w < wires)
    (suffix : List Bool) (hfit : (delimit (Circuit.encGate circuitGateEncoding gate) ++ suffix).length ≤ width) :
    evalCircuit (popGate width wires)
      (Cslib.BitString.ofList width (delimit (Circuit.encGate circuitGateEncoding gate) ++ suffix)) =
      bitsAppend (encodeTableGate wires gate) (Cslib.BitString.ofList width suffix) := by
  have hGate : (Circuit.encGate circuitGateEncoding gate).length ≤ width := by
    rw [List.length_append, length_delimit] at hfit
    omega
  simp only [popGate, eval_comp, eval_popFrame _ _ hGate hfit, eval_parallelCircuit,
    eval_extractFrameBits, eval_decodeGateBody hwidth gate harity hwires hGate, eval_id]

theorem eval_popGate_empty {width wires : ℕ} (hwidth : 1 ≤ width) :
    evalCircuit (popGate width wires) (Cslib.BitString.ofList width []) =
      bitsAppend (encodeTableGate wires (.const false, [])) (Cslib.BitString.ofList width []) := by
  simp only [popGate, eval_comp, eval_popFrame_empty (cap := width) hwidth, eval_parallelCircuit,
    eval_extractFrameBits, eval_decodeGateBody_empty hwidth, eval_id]

theorem gateCost_popGate_le (width wires : ℕ) :
    circuitGateCost (popGate width wires) ≤
      2 * ((2 * width + 1) * (3 * width + 9) + 1 + width * (6 * (width + 1) + 3)) +
      2 * ((2 * width + 1) * (3 * width + 9) + 1 + width * (6 * (width + 1) + 3) +
        wires * (12 * width + 9)) + 9 * wires + 2 := by
  have hId : circuitGateCost (Circuit.id Boolean.signature width) = 0 := rfl
  have hFrame := gateCost_popFrame_le width width
  have hTag := gateCost_extractFrameBits_le width 3
  have hBody := gateCost_extractFrameBits_le width width
  have hArgsBound := Nat.mul_le_mul_left 2 (gateCost_popWire_le width wires)
  have hMask := gateCost_maskGateAddresses_le wires
  simp only [popGate, decodeGateBody, decodeGateArgs, circuitGateCost_comp,
    gateCost_parallelCircuit, hId, Nat.add_zero, circuitGateCost_comapOutputs, gateCost_decodeRows]
  omega

end Obfuscation.Compiler

end
