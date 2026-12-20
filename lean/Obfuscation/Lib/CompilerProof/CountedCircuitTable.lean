module

public import Obfuscation.Lib.CompilerProof.DecodeCircuitTable

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- Include the unpadded gate count so later code assembly can place the next gate immediately
after the existing gates. -/
@[expose] def encodeCountedCircuitTable (n s o : ℕ) (code : RawCode) :
    def_bits (circuitTableWidth n s o + (s + 1)) :=
  bitsAppend (encodeCircuitTable n s o code) (encodeTableAddress (s + 1) (some code.1.length))

private def nextGateFlag (width : ℕ) (hw : 1 ≤ width) : def_circuit width (1 + width) :=
  (Circuit.wiring Boolean.signature (fun _ : Fin 1 => ⟨0, hw⟩)).append
    ((popFrame width width).comapOutputs (Fin.natAdd (width + (width + 1))))

private theorem eval_nextGateFlag_empty {width : ℕ} (hw : 1 ≤ width) :
    evalCircuit (nextGateFlag width hw) (BitString.ofList width []) =
      bitsAppend (fun _ => false) (BitString.ofList width []) := by
  simp only [nextGateFlag, eval_append, eval_comapOutputs, eval_popFrame_empty (cap := width) hw]
  apply congrArg₂ bitsAppend
  · rfl
  · exact funext (Fin.append_right _ _)

private theorem eval_nextGateFlag {width : ℕ} (hw : 1 ≤ width) (g : Boolean.Op × List ℕ)
    (suffix : List Bool)
    (fit : (Cslib.Encoding.delimit (Circuit.encGate circuitGateEncoding g) ++ suffix).length ≤ width) :
    evalCircuit (nextGateFlag width hw)
      (BitString.ofList width (Cslib.Encoding.delimit (Circuit.encGate circuitGateEncoding g) ++ suffix)) =
      bitsAppend (fun _ => true) (BitString.ofList width suffix) := by
  let gateWord := Circuit.encGate circuitGateEncoding g
  have hGate : gateWord.length ≤ width := by
    dsimp only [gateWord]
    rw [List.length_append, Cslib.Encoding.length_delimit] at fit
    exact Nat.le_trans (by omega) fit
  have nonempty : gateWord ≠ [] := by
    intro h
    have hLen : gateWord.length = 0 := by simp [h]
    simp only [gateWord, Circuit.encGate, Cslib.Encoding.length_encProd] at hLen
    omega
  simp only [nextGateFlag, eval_append, eval_comapOutputs]
  apply congrArg₂ bitsAppend
  · funext j
    change (Cslib.Encoding.delimit gateWord ++ suffix).getD 0 false = true
    cases h : gateWord with
    | nil => contradiction
    | cons b rest => rfl
  · rw [eval_popFrame _ _ hGate fit]
    exact funext (Fin.append_right _ _)

private theorem gateCost_nextGateFlag_le (width : ℕ) (hw : 1 ≤ width) :
    circuitGateCost (nextGateFlag width hw) ≤
      (2 * width + 1) * (3 * width + 9) + 1 + width * (6 * (width + 1) + 3) := by
  simpa only [nextGateFlag, circuitGateCost_append, circuitGateCost_wiring,
    circuitGateCost_comapOutputs, Nat.zero_add] using gateCost_popFrame_le width width

private def flagPosition {s : ℕ} (i : Fin s) : Fin (s * 1) :=
  finProdFinEquiv (i, (0 : Fin 1))

private def gateCountBit (s : ℕ) (count : Fin (s + 1)) : Formula Boolean.signature (s * 1) :=
  let before := if h : 0 < count.val then
      Formula.input (flagPosition (⟨count.val - 1, by omega⟩ : Fin s))
    else .const true
  let after := if h : count.val < s then
      (Formula.input (flagPosition (⟨count.val, h⟩ : Fin s))).not
    else .const true
  before.and after

private def countFromFlags (s : ℕ) : def_circuit (s * 1) (s + 1) :=
  Circuit.pi fun j => (gateCountBit s j).toCircuit

private theorem eval_countFromFlags {s length : ℕ} (hLen : length ≤ s) :
    evalCircuit (countFromFlags s)
      (BitString.blocksEquiv.symm fun i : Fin s => fun _ : Fin 1 => decide (i.val < length)) =
      encodeTableAddress (s + 1) (some length) := by
  let flags : def_bits (s * 1) :=
    BitString.blocksEquiv.symm fun i : Fin s => fun _ : Fin 1 => decide (i.val < length)
  have flag (i : Fin s) : flags (flagPosition i) = decide (i.val < length) :=
    congrFun (congrFun (BitString.block_blocksEquiv_symm _) i) 0
  funext j
  simp only [countFromFlags, evalCircuit, Circuit.eval_pi, Formula.eval_toCircuit]
  change (gateCountBit s j).eval Boolean.interpretation flags = _
  rw [Bool.eq_iff_iff, gateCountBit, Formula.eval_and, Bool.and_eq_true]
  simp only [encodeTableAddress, decide_eq_true_eq, Option.some.injEq]
  have before :
      (if h : 0 < j.val then Formula.input (flagPosition (⟨j.val - 1, by omega⟩ : Fin s))
        else Formula.const true).eval Boolean.interpretation flags = true ↔ j.val ≤ length := by
    split
    · simp only [Formula.eval_input, flag, decide_eq_true_eq]
      omega
    · simp only [Formula.eval_const, true_iff]
      omega
  have after :
      (if h : j.val < s then (Formula.input (flagPosition (⟨j.val, h⟩ : Fin s))).not
        else Formula.const true).eval Boolean.interpretation flags = true ↔ length ≤ j.val := by
    split
    · simp only [Formula.eval_not, Formula.eval_input, flag, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    · simp only [Formula.eval_const, true_iff]
      omega
  rw [before, after]
  omega

private theorem gateCost_countFromFlags_le (s : ℕ) : circuitGateCost (countFromFlags s) ≤ 9 * (s + 1) := by
  rw [countFromFlags, circuitGateCost_pi]
  have hsize (j : Fin (s + 1)) : (gateCountBit s j).size ≤ 3 := by
    simp only [gateCountBit, Formula.size_and]
    split <;> split <;> simp
  have per (j : Fin (s + 1)) :
      circuitGateCost (gateCountBit s j).toCircuit ≤ 9 :=
    (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (hsize j))
  simpa [Nat.mul_comm] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => per j)

private theorem eval_gateFlags (width s : ℕ) (hw : 1 ≤ width)
    (gates : List (Boolean.Op × List ℕ))
    (fit : (encList (Circuit.encGate circuitGateEncoding) gates).length ≤ width) :
    evalCircuit (decodeRows (nextGateFlag width hw) s)
      (BitString.ofList width (encList (Circuit.encGate circuitGateEncoding) gates)) =
      BitString.blocksEquiv.symm fun j : Fin s => fun _ : Fin 1 => decide (j.val < gates.length) := by
  have h := eval_decodeRows (nextGateFlag width hw) (Circuit.encGate circuitGateEncoding)
    (fun _ _ => true) (fun _ => false) (fun _ => True)
    (eval_nextGateFlag_empty hw) (fun g rest _ hfit => by
      rw [encList_cons] at hfit ⊢
      exact eval_nextGateFlag hw g _ hfit) s gates (fun _ _ => trivial) fit
  rw [h]
  congr 1
  funext j
  by_cases hj : j.val < gates.length
  · rw [List.getElem?_eq_getElem hj]
    simp [hj]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hj]

private def decodeGateCount (s n o : ℕ) :
    def_circuit (codeLength s n o) (s + 1) :=
  let w := circuitStreamWidth s n o
  let firstStream := (circuitStreams s n o).comapOutputs (Fin.castAdd w)
  (countFromFlags s).comp ((decodeRows (nextGateFlag w (le_trans (by decide) (Nat.le_max_left ..))) s).comp
    firstStream)

private theorem eval_decodeGateCount {s n o : ℕ} (c : BoundedCircuit s n o) :
    evalCircuit (decodeGateCount s n o) (def_code c) =
      encodeTableAddress (s + 1) (some c.val.code.1.length) := by
  have hCount : c.val.code.1.length ≤ s := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize c.val).trans c.property
  have hCode : (circuitWord c.val).length ≤ circuitStreamWidth s n o :=
    (projectCodeWord_length c).trans (Nat.le_max_right 3 _)
  simp only [circuitWord, Circuit.encCode, Cslib.Encoding.length_encProd] at hCode
  have hgates : (encList (Circuit.encGate circuitGateEncoding) c.val.code.1).length ≤
      circuitStreamWidth s n o := by omega
  simp only [decodeGateCount, eval_comp, eval_comapOutputs, eval_circuitStreams]
  rw [show bitsAppend _ _ ∘ Fin.castAdd (circuitStreamWidth s n o) = _ from funext (Fin.append_left _ _)]
  rw [eval_gateFlags _ _ _ _ hgates, eval_countFromFlags hCount]

/-- Decode the frozen circuit encoding and record the number of active gates. -/
def decodeCountedCircuitTable (s n o : ℕ) :
    def_circuit (codeLength s n o) (circuitTableWidth n s o + (s + 1)) :=
  (decodeCircuitTable s n o).append (decodeGateCount s n o)

theorem eval_decodeCountedCircuitTable {s n o : ℕ} (c : BoundedCircuit s n o) :
    evalCircuit (decodeCountedCircuitTable s n o) (def_code c) =
      encodeCountedCircuitTable n s o c.val.code := by
  rw [decodeCountedCircuitTable, eval_append, eval_decodeCircuitTable, eval_decodeGateCount,
    encodeCountedCircuitTable]

theorem gateCost_decodeCountedCircuitTable_le (s n o : ℕ) :
    circuitGateCost (decodeCountedCircuitTable s n o) ≤
      let w := circuitStreamWidth s n o
      circuitGateCost (decodeCircuitTable s n o) + circuitGateCost (circuitStreams s n o) +
        s * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3)) + 9 * (s + 1) := by
  dsimp only
  simp only [decodeCountedCircuitTable, decodeGateCount, circuitGateCost_append, circuitGateCost_comp,
    circuitGateCost_comapOutputs, gateCost_decodeRows, Nat.add_assoc]
  have hw : 1 ≤ circuitStreamWidth s n o := le_trans (by decide) (Nat.le_max_left ..)
  have h := Nat.add_le_add (Nat.mul_le_mul_left s (gateCost_nextGateFlag_le _ hw))
    (gateCost_countFromFlags_le s)
  simpa only [Nat.add_assoc] using
    Nat.add_le_add_left (Nat.add_le_add_left h (circuitGateCost (circuitStreams s n o)))
      (circuitGateCost (decodeCircuitTable s n o))

end Obfuscation.Compiler

end
