module

public import Obfuscation.Lib.CompilerProof.CodeFrame
public import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Mathlib.Data.List.GetD

public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Cslib.Encoding (delimit length_delimit)
open Turing.MultiTapeTM

theorem resize_ofList_of_length_le {inWidth outWidth : ℕ} (word : List Bool)
    (h : word.length ≤ inWidth) :
    resize (Cslib.BitString.ofList inWidth word) = Cslib.BitString.ofList outWidth word := by
  funext j
  unfold resize
  split
  · rfl
  · exact (List.getD_eq_default word false (by omega)).symm

private def suffixWire (width : ℕ) {cap : ℕ} (length : Fin (cap + 1)) (j : Fin width) :
    Option (Fin width) :=
  let offset := 2 * length.val + 1 + j.val
  if h : offset < width then some ⟨offset, h⟩ else none

private def frameSuffix (width cap : ℕ) : def_circuit ((cap + (cap + 1)) + width) width :=
  (indexedRead (suffixWire width (cap := cap))).mapInputs
    (Fin.addCases (Fin.castAdd width ∘ Fin.natAdd cap) (Fin.natAdd (cap + (cap + 1))))

/-- Remove the first framed word from a padded buffer. Return its payload and length
along with the remaining bits shifted to the beginning of their buffer. -/
def popFrame (width cap : ℕ) :
    def_circuit width ((cap + (cap + 1)) + width) :=
  let withInput := ((decodeFrame cap).comp (resizeCircuit width (2 * cap + 1))).append
    (Circuit.id Boolean.signature width)
  let keepFrame := Circuit.wiring Boolean.signature (Fin.castAdd width :
    Fin (cap + (cap + 1)) → Fin ((cap + (cap + 1)) + width))
  (keepFrame.append (frameSuffix width cap)).comp withInput

private theorem eval_frameSuffix {width cap : ℕ} (word tail : List Bool) (hw : word.length ≤ cap)
    (hraw : (delimit word ++ tail).length ≤ width) :
    evalCircuit (frameSuffix width cap)
      (bitsAppend (bufferedWord cap word hw) (Cslib.BitString.ofList width (delimit word ++ tail))) =
      Cslib.BitString.ofList width tail := by
  let length : Fin (cap + 1) := ⟨word.length, by omega⟩
  rw [frameSuffix, eval_mapInputs]
  have hreroute :
      (bitsAppend (bufferedWord cap word hw) (Cslib.BitString.ofList width (delimit word ++ tail))) ∘
        Fin.addCases (Fin.castAdd width ∘ Fin.natAdd cap) (Fin.natAdd (cap + (cap + 1))) =
      bitsAppend (oneHot length) (Cslib.BitString.ofList width (delimit word ++ tail)) := by
    funext j
    cases j using Fin.addCases <;> simp [bufferedWord, bitsAppend, length]
  rw [hreroute, eval_indexedRead]
  funext j
  simp only [suffixWire]
  split
  next h =>
    change (delimit word ++ tail).getD (2 * word.length + 1 + j.val) false = tail.getD j.val false
    rw [List.getD_append_right _ _ _ _ (by simp [length_delimit]), length_delimit,
      Nat.add_sub_cancel_left]
  next h =>
    change ¬ (2 * word.length + 1 + j.val < width) at h
    rw [List.length_append, length_delimit] at hraw
    exact (List.getD_eq_default tail false (by omega)).symm

theorem eval_popFrame {width cap : ℕ} (word tail : List Bool) (hw : word.length ≤ cap)
    (hraw : (delimit word ++ tail).length ≤ width) :
    evalCircuit (popFrame width cap) (Cslib.BitString.ofList width (delimit word ++ tail)) =
      bitsAppend (bufferedWord cap word hw) (Cslib.BitString.ofList width tail) := by
  simp only [popFrame, eval_comp, eval_append, eval_resizeCircuit, eval_id,
    resize_ofList_of_length_le _ hraw, eval_decodeFrame word tail hw,
    eval_frameSuffix word tail hw hraw]
  congr 1
  funext j
  exact Fin.append_left _ _ j

theorem gateCost_popFrame_le (width cap : ℕ) :
    circuitGateCost (popFrame width cap) ≤
      (2 * cap + 1) * (3 * cap + 9) + 1 + width * (6 * (cap + 1) + 3) := by
  simp only [popFrame, frameSuffix, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_wiring, circuitGateCost_mapInputs, Nat.zero_add, Nat.add_zero]
  have hframe := gateCost_decodeFrame_le cap
  have hresize := gateCost_resizeCircuit_le width (2 * cap + 1)
  have hsuffix := gateCost_indexedRead_le (suffixWire width (cap := cap))
  have hid : circuitGateCost (Circuit.id Boolean.signature width) = 0 := rfl
  omega

/-- Compare a word with a literal bit pattern. -/
@[expose] def matchWord {width : ℕ} (pattern : def_bits width) :
    Formula Boolean.signature width :=
  scanAnd fun j => if pattern j then .input j else (Formula.input j).not

theorem eval_matchWord_eq_true {width : ℕ} (pattern data : def_bits width) :
    (matchWord pattern).eval Boolean.interpretation data = true ↔ pattern = data := by
  rw [matchWord, eval_scanAnd_eq_true, funext_iff]
  apply forall_congr'
  intro j
  cases hp : pattern j <;> cases hd : data j <;> simp [hd]

theorem size_matchWord_le {width : ℕ} (pattern : def_bits width) :
    (matchWord pattern).size ≤ 2 * width + 1 := by
  rw [matchWord, Nat.mul_comm]
  exact size_scanAnd_le _ fun j => by split <;> simp

private theorem oneHot_injective (n : ℕ) : Function.Injective (@oneHot n) := by
  intro a b h
  have heq := congrFun h a
  simpa using heq.symm

theorem bufferedWord_inj {cap : ℕ} {a b : List Bool} {ha : a.length ≤ cap} {hb : b.length ≤ cap}
    (h : bufferedWord cap a ha = bufferedWord cap b hb) : a = b := by
  have hp := congrArg (bitsLeft (m := cap + 1)) h
  simp only [bufferedWord, left_append] at hp
  have hlen := congrArg (bitsRight (n := cap)) h
  simp only [bufferedWord, right_append] at hlen
  have hl : a.length = b.length := congrArg Fin.val (oneHot_injective _ hlen)
  have hTake (word : List Bool) (hw : word.length ≤ cap) :
      (List.ofFn (Cslib.BitString.ofList cap word)).take word.length = word := by
    rw [Cslib.BitString.ofFn_ofList_eq_take, List.take_take, Nat.min_eq_left hw, List.take_left]
  rw [← hTake a ha, ← hTake b hb, hp, hl]

/-- Decode a buffered word by comparing with a table of literals. A match sets its bit in
the output word. Rows whose literal exceeds the input capacity have no match. -/
def decodeLiteralTable {rows : ℕ} (cap : ℕ) (table : Fin rows → List Bool) :
    def_circuit (cap + (cap + 1)) rows :=
  Circuit.pi fun j =>
    (if hj : (table j).length ≤ cap then matchWord (bufferedWord cap (table j) hj)
      else Formula.const false).toCircuit

theorem eval_decodeLiteralTable {rows cap : ℕ} (table : Fin rows → List Bool)
    (word : List Bool) (hw : word.length ≤ cap) :
    evalCircuit (decodeLiteralTable cap table) (bufferedWord cap word hw) =
      fun j => decide (table j = word) := by
  funext j
  simp only [decodeLiteralTable, Circuit.eval_pi, Formula.eval_toCircuit]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  split
  next h =>
    rw [eval_matchWord_eq_true]
    constructor
    · exact bufferedWord_inj
    · intro he
      subst word
      rfl
  next h =>
    simp only [Formula.eval_const, Bool.false_eq_true, false_iff]
    intro he
    subst word
    contradiction

theorem gateCost_decodeLiteralTable_le {rows : ℕ} (cap : ℕ) (table : Fin rows → List Bool) :
    circuitGateCost (decodeLiteralTable cap table) ≤ rows * (12 * cap + 9) := by
  rw [decodeLiteralTable, circuitGateCost_pi]
  have hs (j : Fin rows) : (if hj : (table j).length ≤ cap then matchWord (bufferedWord cap (table j) hj)
      else Formula.const false).size ≤ 2 * (cap + (cap + 1)) + 1 := by
    split
    · exact size_matchWord_le _
    · simp
  have h (j : Fin rows) := (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (hs j))
  calc
    _ ≤ rows * (3 * (2 * (cap + (cap + 1)) + 1)) := by
      have hb := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => h j)
      simpa using hb
    _ = _ := by ring

/-- Decode the binary encoding of a wire number to a one-hot wire index. -/
def decodeWire (cap wires : ℕ) : def_circuit (cap + (cap + 1)) wires :=
  decodeLiteralTable cap (fun j => encNat j.val)

theorem eval_decodeWire {cap wires : ℕ} (wire : Fin wires) (hw : (encNat wire.val).length ≤ cap) :
    evalCircuit (decodeWire cap wires) (bufferedWord cap (encNat wire.val) hw) = oneHot wire := by
  rw [decodeWire, eval_decodeLiteralTable]
  funext j
  simp [oneHot_apply, Fin.ext_iff]

theorem eval_decodeWire_zero (cap wires : ℕ) :
    evalCircuit (decodeWire cap wires) (bufferedWord cap [] (Nat.zero_le cap)) =
      fun j => decide (j.val = 0) := by
  have hZero : encNat 0 = [] := rfl
  rw [decodeWire, eval_decodeLiteralTable, ← hZero]
  funext j
  simp

theorem gateCost_decodeWire_le (cap wires : ℕ) :
    circuitGateCost (decodeWire cap wires) ≤ wires * (12 * cap + 9) :=
  gateCost_decodeLiteralTable_le _ _

end Obfuscation.Compiler

end
