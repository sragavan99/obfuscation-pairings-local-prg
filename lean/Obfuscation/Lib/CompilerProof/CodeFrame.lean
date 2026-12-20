module

public import Obfuscation.Lib.CompilerProof.CodeScan
import Mathlib.Data.List.GetD

public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Cslib.Encoding (delimit delimit_nil delimit_cons)

-- All word circuits operate on zero-padded payload buffers and a separate index for length.

/-- Encode a bounded word by its zero-padded payload and one-hot length. -/
@[expose] def bufferedWord (cap : ℕ) (word : List Bool) (fit : word.length ≤ cap) :
    def_bits (cap + (cap + 1)) :=
  bitsAppend (Cslib.BitString.ofList cap word) (oneHot ⟨word.length, by omega⟩)

private theorem read_tag_true (word tail : List Bool) (j : ℕ) (h : j < word.length) :
    (delimit word ++ tail).getD (2 * j) false = true := by
  induction word generalizing j with
  | nil => simp at h
  | cons b word ih =>
    cases j with
    | zero => simp [delimit_cons]
    | succ j =>
      simpa [delimit_cons, Nat.mul_succ] using ih j (by simpa using h)

private theorem read_delimiter (word tail : List Bool) :
    (delimit word ++ tail).getD (2 * word.length) false = false := by
  induction word with
  | nil => simp
  | cons b word ih =>
    rw [show 2 * (b :: word).length = 2 * word.length + 2 by simp [Nat.mul_succ]]
    exact ih

private theorem read_data_bit (word tail : List Bool) (j : ℕ) (h : j < word.length) :
    (delimit word ++ tail).getD (2 * j + 1) false = word.getD j false := by
  induction word generalizing j with
  | nil => simp at h
  | cons b word ih =>
    cases j with
    | zero => simp [delimit_cons]
    | succ j =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]
      simpa [delimit_cons] using ih j (by simpa using h)

private def tagFormula (cap j : ℕ) (hj : j ≤ cap) :
    Formula Boolean.signature (2 * cap + 1) :=
  .input ⟨2 * j, by omega⟩

private def beforeDelimiter (cap count : ℕ) (hc : count ≤ cap + 1) :
    Formula Boolean.signature (2 * cap + 1) :=
  scanAnd fun j : Fin count => tagFormula cap j.val (by omega)

private def dataBitFormula (cap : ℕ) (j : Fin cap) :
    Formula Boolean.signature (2 * cap + 1) :=
  (beforeDelimiter cap (j.val + 1) (by omega)).and (.input ⟨2 * j + 1, by omega⟩)

private def lengthBitFormula (cap : ℕ) (j : Fin (cap + 1)) :
    Formula Boolean.signature (2 * cap + 1) :=
  (beforeDelimiter cap j.val (by omega)).and (tagFormula cap j.val (by omega)).not

/-- Peel the first frame. The cap bounds the unframed word and determines the input
window, which can contain the beginning of a following frame as well. -/
def decodeFrame (cap : ℕ) : def_circuit (2 * cap + 1) (cap + (cap + 1)) :=
  (Circuit.pi fun j => (dataBitFormula cap j).toCircuit).append
    (Circuit.pi fun j => (lengthBitFormula cap j).toCircuit)

private theorem eval_beforeDelimiter {cap count : ℕ} (hc : count ≤ cap + 1)
    (word tail : List Bool) (_hw : word.length ≤ cap) :
    (beforeDelimiter cap count hc).eval Boolean.interpretation
      (Cslib.BitString.ofList (2 * cap + 1) (delimit word ++ tail)) = true ↔
      count ≤ word.length := by
  rw [beforeDelimiter, eval_scanAnd_eq_true]
  constructor
  · intro p
    by_contra! h
    have hf := p ⟨word.length, h⟩
    change (delimit word ++ tail).getD (2 * word.length) false = true at hf
    rw [read_delimiter] at hf
    contradiction
  · intro h j
    exact read_tag_true word tail j.val (by have := j.isLt; omega)

theorem eval_decodeFrame {cap : ℕ} (word tail : List Bool) (hw : word.length ≤ cap) :
    evalCircuit (decodeFrame cap)
      (Cslib.BitString.ofList (2 * cap + 1) (delimit word ++ tail)) = bufferedWord cap word hw := by
  simp only [decodeFrame, evalCircuit, Circuit.eval_append, bufferedWord]
  apply congrArg₂ bitsAppend
  · funext j
    simp only [Circuit.eval_pi, Formula.eval_toCircuit, dataBitFormula, Formula.eval_and]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, eval_beforeDelimiter _ _ _ hw]
    by_cases h : j.val < word.length
    · change (j.val + 1 ≤ word.length ∧
        (delimit word ++ tail).getD (2 * j.val + 1) false = true) ↔ word.getD j.val false = true
      rw [read_data_bit word tail j.val h, and_iff_right (show j.val + 1 ≤ word.length from h)]
    · have hD : word.getD j.val false = false := List.getD_eq_default word false (by omega)
      change (j.val + 1 ≤ word.length ∧ _) ↔ word.getD j.val false = true
      simp only [show ¬ j.val + 1 ≤ word.length by omega, false_and, hD, Bool.false_eq_true]
  · funext j
    simp only [Circuit.eval_pi, Formula.eval_toCircuit, lengthBitFormula, Formula.eval_and, Formula.eval_not,
      oneHot_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', eval_beforeDelimiter _ _ _ hw, decide_eq_true_eq]
    constructor
    · intro ⟨hle, hfalse⟩
      have hnot : ¬ j.val < word.length := by
        intro h
        have htrue := read_tag_true word tail j.val h
        change (delimit word ++ tail).getD (2 * j.val) false = false at hfalse
        rw [htrue] at hfalse
        contradiction
      exact Fin.ext (show j.val = word.length by omega)
    · intro h
      subst j
      exact ⟨le_rfl, read_delimiter word tail⟩

theorem gateCost_decodeFrame_le (cap : ℕ) :
    circuitGateCost (decodeFrame cap) ≤ (2 * cap + 1) * (3 * cap + 9) := by
  have hBefore (j : ℕ) (hj : j ≤ cap + 1) : (beforeDelimiter cap j hj).size ≤ j + 1 := by
    simpa [beforeDelimiter, tagFormula] using
      (size_scanAnd_le (q := 0) (fun i : Fin j => tagFormula cap i.val (by omega))
        (fun i => by simp [tagFormula]))
  have dataBound (j : Fin cap) : (dataBitFormula cap j).size ≤ cap + 3 := by
    have h := hBefore (j.val + 1) (by omega)
    simp only [dataBitFormula, Formula.size_and, Formula.size_input, Nat.add_zero]
    omega
  have lenBound (j : Fin (cap + 1)) : (lengthBitFormula cap j).size ≤ cap + 3 := by
    have h := hBefore j.val (by omega)
    simp only [lengthBitFormula, Formula.size_and, Formula.size_not, tagFormula, Formula.size_input,
      Nat.zero_add]
    omega
  rw [decodeFrame, circuitGateCost_append, circuitGateCost_pi, circuitGateCost_pi]
  have hD (j : Fin cap) := (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (dataBound j))
  have hL (j : Fin (cap + 1)) := (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (lenBound j))
  have hDSum := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hD j
  have hLSum := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hL j
  calc
    _ ≤ cap * (3 * (cap + 3)) + (cap + 1) * (3 * (cap + 3)) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
        Nat.add_le_add hDSum hLSum
    _ = _ := by ring

private def activeTag (cap index : ℕ) : Formula Boolean.signature (cap + (cap + 1)) :=
  scanOr fun length : Fin (cap + 1) =>
    if index < length.val then .input (Fin.natAdd cap length) else .const false

private theorem eval_activeTag {cap index : ℕ} (word : List Bool) (hw : word.length ≤ cap) :
    (activeTag cap index).eval Boolean.interpretation (bufferedWord cap word hw) =
      decide (index < word.length) := by
  rw [Bool.eq_iff_iff, activeTag, eval_scanOr_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    split at hj
    · have h : j.val = word.length :=
        congrArg Fin.val (by simpa [bufferedWord, bitsAppend] using hj)
      omega
    · simp at hj
  · intro h
    let j : Fin (cap + 1) := ⟨word.length, by omega⟩
    refine ⟨j, ?_⟩
    have hj : index < j.val := h
    simp only [ite_eq_left hj, Formula.eval_input, bufferedWord]
    exact (Fin.append_right _ _ j).trans (by simp [j])

private def frameBit (cap : ℕ) (j : Fin (2 * cap + 1)) :
    Formula Boolean.signature (cap + (cap + 1)) :=
  let tag := activeTag cap (j.val / 2)
  if j.val % 2 = 1 then
    if hj : j.val / 2 < cap then tag.and (.input (Fin.castAdd (cap + 1) ⟨j.val / 2, hj⟩))
    else .const false
  else tag

/-- Encode and pad one frame as in the fixed-width circuit codec. -/
def encodeFrame (cap : ℕ) : def_circuit (cap + (cap + 1)) (2 * cap + 1) :=
  Circuit.pi fun j => (frameBit cap j).toCircuit

private theorem read_padWord_past (cap : ℕ) (word : List Bool) (j : ℕ)
    (hj : 2 * word.length ≤ j) : (Cslib.BitString.padWord cap word).getD j false = false := by
  by_cases he : j = 2 * word.length
  · subst j
    exact read_delimiter _ _
  · have hlen : (delimit word).length ≤ j := by
      rw [Cslib.Encoding.length_delimit]
      omega
    rw [Cslib.BitString.padWord, List.getD_append_right _ _ _ _ hlen, List.getD_eq_getElem?_getD]
    simp

theorem eval_encodeFrame {cap : ℕ} (word : List Bool) (hw : word.length ≤ cap) :
    evalCircuit (encodeFrame cap) (bufferedWord cap word hw) =
      Cslib.BitString.ofList (2 * cap + 1) (Cslib.BitString.padWord cap word) := by
  funext j
  simp only [encodeFrame, Circuit.eval_pi, Formula.eval_toCircuit, frameBit]
  have hj := j.isLt
  split
  next hodd =>
    rw [dite_eq_left (show j.val / 2 < cap by omega), Formula.eval_and, eval_activeTag]
    simp only [Formula.eval_input, bufferedWord, Fin.append_left]
    change (decide (j.val / 2 < word.length) && word.getD (j.val / 2) false) =
      (Cslib.BitString.padWord cap word).getD j.val false
    by_cases h : j.val / 2 < word.length
    · have hd := read_data_bit word (List.replicate (2 * (cap - word.length)) false) (j.val / 2) h
      rw [show 2 * (j.val / 2) + 1 = j.val by omega] at hd
      rw [decide_eq_true h, Bool.true_and]
      exact hd.symm
    · rw [decide_eq_false h, Bool.false_and, read_padWord_past cap word _ (by omega)]
  next heven =>
    rw [eval_activeTag]
    change decide (j.val / 2 < word.length) =
      (Cslib.BitString.padWord cap word).getD j.val false
    by_cases h : j.val / 2 < word.length
    · have ht := read_tag_true word (List.replicate (2 * (cap - word.length)) false) (j.val / 2) h
      rw [show 2 * (j.val / 2) = j.val by omega] at ht
      rw [decide_eq_true h]
      exact ht.symm
    · rw [decide_eq_false h, read_padWord_past cap word _ (by omega)]

theorem gateCost_encodeFrame_le (cap : ℕ) :
    circuitGateCost (encodeFrame cap) ≤ (2 * cap + 1) * (6 * cap + 12) := by
  have htag (index : ℕ) : (activeTag cap index).size ≤ (cap + 1) * (1 + 1) + 1 := by
    unfold activeTag
    exact size_scanOr_le _ fun j => by split <;> simp
  have hsize (j : Fin (2 * cap + 1)) : (frameBit cap j).size ≤ 2 * cap + 4 := by
    have hb := htag (j.val / 2)
    dsimp only [frameBit]
    split
    · split
      · simp only [Formula.size_and, Formula.size_input, Nat.add_zero]
        omega
      · simp
    · omega
  rw [encodeFrame, circuitGateCost_pi]
  have h (j : Fin (2 * cap + 1)) := (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (hsize j))
  calc
    _ ≤ (2 * cap + 1) * (3 * (2 * cap + 4)) := by
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => h j)
      simpa using hs
    _ = _ := by ring

end Obfuscation.Compiler

end
