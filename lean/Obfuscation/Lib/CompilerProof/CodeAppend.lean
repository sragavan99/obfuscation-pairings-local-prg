module

public import Obfuscation.Lib.CompilerProof.CodeList
import Mathlib.Data.List.GetD

public section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.BitString
open Cslib.Encoding (delimit)
open Turing.MultiTapeTM

private def appendWordWire (a b out : ℕ) (length : Fin (a + 1)) (j : Fin out) :
    Option (Fin (a + b)) :=
  if h : j.val < length.val then some (Fin.castAdd b ⟨j.val, by omega⟩)
  else if h : j.val - length.val < b then some (Fin.natAdd a ⟨j.val - length.val, h⟩)
  else none

private def appendWordData (a b out : ℕ) :
    def_circuit ((a + (a + 1)) + (b + (b + 1))) out :=
  (indexedRead (appendWordWire a b out)).mapInputs
    (Fin.addCases (Fin.castAdd (b + (b + 1)) ∘ Fin.natAdd a)
      (Fin.addCases (Fin.castAdd (b + (b + 1)) ∘ Fin.castAdd (a + 1))
        (Fin.natAdd (a + (a + 1)) ∘ Fin.castAdd (b + 1))))

private def appendWordLength (a b out : ℕ) :
    def_circuit ((a + (a + 1)) + (b + (b + 1))) (out + 1) :=
  (indexedRead fun (length : Fin (a + 1)) (j : Fin (out + 1)) =>
      if h : length.val ≤ j.val ∧ j.val - length.val < b + 1 then
        some (⟨j.val - length.val, h.2⟩ : Fin (b + 1))
      else none).mapInputs
    (Fin.addCases (Fin.castAdd (b + (b + 1)) ∘ Fin.natAdd a)
      (Fin.natAdd (a + (a + 1)) ∘ Fin.natAdd b))

/-- Concatenate two buffered words. The result's public capacity can be chosen independently
of the input capacities, provided the actual concatenation fits. -/
def appendBufferedWords (a b out : ℕ) :
    def_circuit ((a + (a + 1)) + (b + (b + 1))) (out + (out + 1)) :=
  (appendWordData a b out).append (appendWordLength a b out)

theorem eval_appendBufferedWords {a b out : ℕ} (left right : List Bool)
    (hl : left.length ≤ a) (hr : right.length ≤ b) (ho : (left ++ right).length ≤ out) :
    evalCircuit (appendBufferedWords a b out)
      (bitsAppend (bufferedWord a left hl) (bufferedWord b right hr)) =
      bufferedWord out (left ++ right) ho := by
  let l : Fin (a + 1) := ⟨left.length, by omega⟩
  let r : Fin (b + 1) := ⟨right.length, by omega⟩
  rw [appendBufferedWords, eval_append]
  apply congrArg₂ bitsAppend
  · rw [appendWordData, eval_mapInputs]
    have hroute :
        (bitsAppend (bufferedWord a left hl) (bufferedWord b right hr)) ∘
          Fin.addCases (Fin.castAdd (b + (b + 1)) ∘ Fin.natAdd a)
            (Fin.addCases (Fin.castAdd (b + (b + 1)) ∘ Fin.castAdd (a + 1))
              (Fin.natAdd (a + (a + 1)) ∘ Fin.castAdd (b + 1))) =
        bitsAppend (oneHot l) (bitsAppend (ofList a left) (ofList b right)) := by
      funext j
      cases j using Fin.addCases with
      | left j => simp [bufferedWord, bitsAppend, l]
      | right j =>
        cases j using Fin.addCases <;> simp [bufferedWord, bitsAppend, l]
    rw [hroute, eval_indexedRead]
    funext j
    unfold appendWordWire
    split
    next h =>
      simp only [Option.map_some, Option.getD_some, Fin.append_left]
      exact (List.getD_append _ _ _ _ h).symm
    next h =>
      have hge : left.length ≤ j.val := by change ¬ j.val < left.length at h; omega
      split
      next h' =>
        simp only [Option.map_some, Option.getD_some, Fin.append_right]
        exact (List.getD_append_right _ _ _ _ hge).symm
      next h' =>
        have hright : right.length ≤ j.val - left.length := by
          change ¬ j.val - left.length < b at h'
          omega
        simp only [Option.map_none, Option.getD_none, ofList]
        rw [List.getD_append_right _ _ _ _ hge, List.getD_eq_default _ _ hright]
  · rw [appendWordLength, eval_mapInputs]
    have hroute :
        (bitsAppend (bufferedWord a left hl) (bufferedWord b right hr)) ∘
          Fin.addCases (Fin.castAdd (b + (b + 1)) ∘ Fin.natAdd a)
            (Fin.natAdd (a + (a + 1)) ∘ Fin.natAdd b) =
        bitsAppend (oneHot l) (oneHot r) := by
      funext j
      cases j using Fin.addCases <;> simp [bufferedWord, bitsAppend, l, r]
    rw [hroute, eval_indexedRead]
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [oneHot_apply, Fin.ext_iff, decide_eq_true_eq, List.length_append]
    split
    next h =>
      simp only [Option.map_some, Option.getD_some, oneHot_apply, Fin.ext_iff, decide_eq_true_eq]
      change left.length ≤ j.val ∧ j.val - left.length < b + 1 at h
      change j.val - left.length = right.length ↔ j.val = left.length + right.length
      omega
    next h =>
      simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff]
      change ¬ (left.length ≤ j.val ∧ j.val - left.length < b + 1) at h
      omega

theorem gateCost_appendBufferedWords_le (a b out : ℕ) :
    circuitGateCost (appendBufferedWords a b out) ≤ (2 * out + 1) * (6 * (a + 1) + 3) := by
  simp only [appendBufferedWords, appendWordData, appendWordLength, circuitGateCost_append,
    circuitGateCost_mapInputs]
  calc
    _ ≤ out * (6 * (a + 1) + 3) + (out + 1) * (6 * (a + 1) + 3) :=
      Nat.add_le_add (gateCost_indexedRead_le _) (gateCost_indexedRead_le _)
    _ = _ := by ring

private theorem ofList_append_zeros (width : ℕ) (word : List Bool) (extra : ℕ) :
    ofList width (word ++ List.replicate extra false) = ofList width word := by
  funext j
  simp only [ofList]
  by_cases h : j.val < word.length
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default word false (by omega),
      List.getD_eq_getElem?_getD]
    simp

private def framedLength (a out : ℕ) (length : Fin (a + 1)) : def_bits (out + 1) :=
  if h : 2 * length.val + 1 ≤ out then oneHot ⟨2 * length.val + 1, by omega⟩ else fun _ => false

/-- Frame one buffered word and store the result at a separately specified output capacity. -/
def frameBufferedWord (a out : ℕ) :
    def_circuit (a + (a + 1)) (out + (out + 1)) :=
  let data := (resizeCircuit (2 * a + 1) out).comp (encodeFrame a)
  let length := (indexedConstant (framedLength a out)).mapInputs (Fin.natAdd a)
  data.append length

theorem eval_frameBufferedWord {a out : ℕ} (word : List Bool) (ha : word.length ≤ a)
    (ho : (delimit word).length ≤ out) :
    evalCircuit (frameBufferedWord a out) (bufferedWord a word ha) =
      bufferedWord out (delimit word) ho := by
  rw [frameBufferedWord, eval_append, eval_comp, eval_encodeFrame, eval_resizeCircuit,
    resize_ofList_of_length_le _ (length_padWord ha).le, padWord, ofList_append_zeros]
  congr 1
  rw [eval_mapInputs]
  have hLift : bufferedWord a word ha ∘ Fin.natAdd a =
      oneHot (⟨word.length, by omega⟩ : Fin (a + 1)) := right_append _ _
  rw [hLift, eval_indexedConstant]
  simp only [framedLength, Cslib.Encoding.length_delimit] at ho ⊢
  rw [dite_eq_left ho]

theorem gateCost_frameBufferedWord_le (a out : ℕ) :
    circuitGateCost (frameBufferedWord a out) ≤
      (2 * a + 1) * (6 * a + 12) + 1 + (out + 1) * (6 * (a + 1) + 3) := by
  simp only [frameBufferedWord, circuitGateCost_append, circuitGateCost_comp, circuitGateCost_mapInputs]
  exact Nat.add_le_add (Nat.add_le_add (gateCost_encodeFrame_le _) (gateCost_resizeCircuit_le _ _))
    (gateCost_indexedConstant_le _)

/-- Encode a one-hot wire number in binary at the chosen word capacity. -/
def encodeWire (wires cap : ℕ) : def_circuit wires (cap + (cap + 1)) :=
  indexedConstant fun row =>
    if h : (encNat row.val).length ≤ cap then bufferedWord cap (encNat row.val) h
    else bufferedWord cap [] (Nat.zero_le _)

theorem eval_encodeWire {wires cap : ℕ} (row : Fin wires) (hf : (encNat row.val).length ≤ cap) :
    evalCircuit (encodeWire wires cap) (oneHot row) = bufferedWord cap (encNat row.val) hf := by
  rw [encodeWire, eval_indexedConstant, dite_eq_left hf]

theorem gateCost_encodeWire_le (wires cap : ℕ) :
    circuitGateCost (encodeWire wires cap) ≤ (2 * cap + 1) * (6 * wires + 3) := by
  calc
    _ ≤ (cap + (cap + 1)) * (6 * wires + 3) := gateCost_indexedConstant_le _
    _ = _ := by ring

end Obfuscation.Compiler

end
