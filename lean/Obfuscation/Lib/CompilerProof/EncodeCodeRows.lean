module

public import Obfuscation.Lib.CompilerProof.EncodeGateCode
import Mathlib.Data.List.GetD

public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Cslib.Encoding (delimit)
open Turing.MultiTapeTM

/-- Encode successive fixed-width rows, concatenate their variable-width records, and
keep a buffer at the declared capacity. -/
def encodeRows {row cap : ℕ} (encodeRow : def_circuit row (cap + (cap + 1))) :
    (count : ℕ) → def_circuit (count * row) (cap + (cap + 1))
  | 0 => literal (bufferedWord cap [] (Nat.zero_le _))
  | count + 1 =>
    (appendBufferedWords cap cap cap).comp
      ((parallelCircuit encodeRow (encodeRows encodeRow count)).mapInputs
        (Fin.cast (packLengthEq count row).symm))

private theorem packRows_cons_inverse {count row : ℕ} (rows : Fin (count + 1) → def_bits row) :
    Cslib.BitString.blocksEquiv.symm rows ∘ Fin.cast (packLengthEq count row).symm =
      bitsAppend (rows 0) (Cslib.BitString.blocksEquiv.symm fun j => rows j.succ) := by
  conv_lhs =>
    rw [packRows_cons]
  funext j
  rfl

theorem eval_encodeRows {row cap : ℕ} (encodeRow : def_circuit row (cap + (cap + 1)))
    (count : ℕ) (rows : Fin count → def_bits row) (words : Fin count → List Bool)
    (hw : ∀ j, (words j).length ≤ cap)
    (hRows : ∀ j, evalCircuit encodeRow (rows j) = bufferedWord cap (words j) (hw j))
    (fit : (List.ofFn words).flatten.length ≤ cap) :
    evalCircuit (encodeRows encodeRow count) (Cslib.BitString.blocksEquiv.symm rows) =
      bufferedWord cap (List.ofFn words).flatten fit := by
  induction count with
  | zero => simp only [encodeRows, eval_literal]; rfl
  | succ count ih =>
    have hWords : (List.ofFn words).flatten =
        words 0 ++ (List.ofFn (fun j : Fin count => words j.succ)).flatten := by
      rw [List.ofFn_succ, List.flatten_cons]
    have htail : (List.ofFn (fun j : Fin count => words j.succ)).flatten.length ≤ cap := by
      rw [hWords, List.length_append] at fit
      omega
    have hAll : (words 0 ++ (List.ofFn (fun j : Fin count => words j.succ)).flatten).length ≤ cap :=
      hWords ▸ fit
    simp only [encodeRows, eval_comp, eval_mapInputs, packRows_cons_inverse, eval_parallelCircuit,
      hRows 0, ih (fun j => rows j.succ) (fun j => words j.succ) (fun j => hw j.succ)
        (fun j => hRows j.succ) htail, eval_appendBufferedWords _ _ (hw 0) htail hAll]
    congr 1
    exact hWords.symm

theorem gateCost_encodeRows_le {row cap : ℕ} (encodeRow : def_circuit row (cap + (cap + 1)))
    (count : ℕ) :
    circuitGateCost (encodeRows encodeRow count) ≤
      (2 * cap + 1) + count * (circuitGateCost encodeRow + appendWordCost cap) := by
  induction count with
  | zero => simp [encodeRows]; omega
  | succ count ih =>
    have h : circuitGateCost (appendBufferedWords cap cap cap) ≤ appendWordCost cap :=
      gateCost_appendBufferedWords_le _ _ _
    simp only [encodeRows, circuitGateCost_comp, circuitGateCost_mapInputs, gateCost_parallelCircuit,
      Nat.succ_mul]
    omega

private theorem length_le_flatten {α : Type} (word : List α) (words : List (List α))
    (hm : word ∈ words) : word.length ≤ words.flatten.length := by
  induction words with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hm with h | h
    · simp [h]
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem flatMap_buffered_list {α : Type} (encode : α → List Bool)
    (count : ℕ) (xs : List α) (hcount : xs.length ≤ count) :
    (List.ofFn (fun j : Fin count => ((xs[j.val]?).map encode).getD [])).flatten = xs.flatMap encode := by
  induction count generalizing xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx]
  | succ count ih =>
    cases xs with
    | nil =>
      have hh := ih [] (by simp)
      simp only [List.ofFn_succ, List.getElem?_nil, Option.map_none, Option.getD_none,
        List.flatten_cons, List.nil_append, List.flatMap_nil]
      exact hh
    | cons x xs =>
      rw [List.ofFn_succ, List.flatten_cons, List.flatMap_cons]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.map_some, Option.getD_some]
      exact congrArg (encode x ++ ·) (ih xs (by simpa using hcount))

private def gateActive {s row : ℕ} (index : Fin s) : Formula Boolean.signature ((s * row) + (s + 1)) :=
  scanOr fun length : Fin (s + 1) =>
    if index.val < length.val then .input (Fin.natAdd (s * row) length) else .const false

private theorem eval_gateActive {s row length : ℕ} (hl : length ≤ s) (index : Fin s)
    (rows : Fin s → def_bits row) :
    (gateActive index).eval Boolean.interpretation
      (bitsAppend (Cslib.BitString.blocksEquiv.symm rows) (oneHot ⟨length, by omega⟩)) =
        decide (index.val < length) := by
  rw [Bool.eq_iff_iff, gateActive, eval_scanOr_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    split at hj
    · simp only [Formula.eval_input, Fin.append_right, oneHot_apply, decide_eq_true_eq] at hj
      subst j
      assumption
    · simp at hj
  · intro h
    let j : Fin (s + 1) := ⟨length, by omega⟩
    refine ⟨j, ?_⟩
    have hj : index.val < j.val := h
    simp only [ite_eq_left hj, Formula.eval_input, Fin.append_right, oneHot_apply, decide_eq_true_eq]
    rfl

private def attachCount (s row : ℕ) :
    def_circuit ((s * row) + (s + 1)) (s * (1 + row)) :=
  Circuit.pi fun j =>
    let (i, col) := (finProdFinEquiv (m := s) (n := 1 + row)).symm j
    Fin.addCases (fun _ => (gateActive i).toCircuit)
      (fun k => Circuit.wiring Boolean.signature fun _ =>
        Fin.castAdd (s + 1) (finProdFinEquiv (i, k))) col

private theorem eval_attachCount {s row length : ℕ} (hl : length ≤ s) (rows : Fin s → def_bits row) :
    evalCircuit (attachCount s row)
      (bitsAppend (Cslib.BitString.blocksEquiv.symm rows) (oneHot ⟨length, by omega⟩)) =
        Cslib.BitString.blocksEquiv.symm fun j =>
          bitsAppend (fun _ : Fin 1 => decide (j.val < length)) (rows j) := by
  funext j
  let p := (finProdFinEquiv (m := s) (n := 1 + row)).symm j
  have hj : j = finProdFinEquiv p := (Equiv.apply_symm_apply _ _).symm
  rw [hj]
  rcases p with ⟨i, col⟩
  simp only [attachCount, Circuit.eval_pi, Equiv.symm_apply_apply]
  change _ = Cslib.BitString.block (Cslib.BitString.blocksEquiv.symm _) i col
  rw [Cslib.BitString.block_blocksEquiv_symm]
  cases col using Fin.addCases with
  | left c =>
    simp only [Fin.addCases_left, bitsAppend, Fin.append_left, Formula.eval_toCircuit]
    exact eval_gateActive hl i rows
  | right k =>
    simp only [Fin.addCases_right, bitsAppend, Fin.append_right]
    exact (Fin.append_left _ _ _).trans
      (congrFun (congrFun (Cslib.BitString.block_blocksEquiv_symm rows) i) k)

private theorem gateCost_attachCount_le (s row : ℕ) :
    circuitGateCost (attachCount s row) ≤ s * (1 + row) * (6 * s + 9) := by
  have hsize (j : Fin s) : (gateActive (row := row) j).size ≤ (s + 1) * (1 + 1) + 1 := by
    unfold gateActive
    exact size_scanOr_le _ fun i => by split <;> simp
  have hActive (j : Fin s) : circuitGateCost (gateActive (row := row) j).toCircuit ≤ 6 * s + 9 :=
    (gateCost_formula_le _).trans (by have h := hsize j; omega)
  rw [attachCount, circuitGateCost_pi]
  have h (j : Fin (s * (1 + row))) :
      (let (i, col) := (finProdFinEquiv (m := s) (n := 1 + row)).symm j
       circuitGateCost (Fin.addCases (fun _ => (gateActive (row := row) i).toCircuit)
          (fun k => Circuit.wiring Boolean.signature fun _ => Fin.castAdd (s + 1)
            (finProdFinEquiv (i, k))) col)) ≤ 6 * s + 9 := by
    rcases (finProdFinEquiv (m := s) (n := 1 + row)).symm j with ⟨i, col⟩
    dsimp only
    cases col using Fin.addCases with
    | left k => simpa only [Fin.addCases_left] using hActive i
    | right k => simp only [Fin.addCases_right, circuitGateCost_wiring]; omega
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => h j)

private def encodeActiveGate (wires cap : ℕ) :
    def_circuit (1 + (3 + (wires + wires))) (cap + (cap + 1)) :=
  let control := Circuit.wiring Boolean.signature (Fin.castAdd (3 + (wires + wires)) : Fin 1 → _)
  let word := (encodeGateToken wires cap).mapInputs (Fin.natAdd 1)
  select control (literal (bufferedWord cap [] (Nat.zero_le _))) word

private theorem eval_encodeActiveGate {wires cap : ℕ} (gate : Boolean.Op × List ℕ)
    (flag : Bool) (hArity : flag = true → gate.2.length = Boolean.signature.Arity gate.1)
    (hWires : flag = true → ∀ w ∈ gate.2, w < wires)
    (hFit : (if flag then delimit (Circuit.encGate circuitGateEncoding gate) else []).length ≤ cap) :
    evalCircuit (encodeActiveGate wires cap)
      (bitsAppend (fun _ : Fin 1 => flag) (encodeTableGate wires gate)) =
      bufferedWord cap (if flag then delimit (Circuit.encGate circuitGateEncoding gate) else []) hFit := by
  have hControl : evalCircuit (Circuit.wiring Boolean.signature (Fin.castAdd (3 + (wires + wires))))
      (bitsAppend (fun _ : Fin 1 => flag) (encodeTableGate wires gate)) 0 = flag := by
    change Fin.append (fun _ : Fin 1 => flag) (encodeTableGate wires gate)
      (Fin.castAdd (3 + (wires + wires)) 0) = flag
    exact Fin.append_left _ _ _
  simp only [encodeActiveGate, eval_select_bits, hControl, eval_mapInputs, eval_literal]
  cases flag
  · rfl
  · have h : (delimit (Circuit.encGate circuitGateEncoding gate)).length ≤ cap := hFit
    rw [show bitsAppend (fun _ : Fin 1 => true) (encodeTableGate wires gate) ∘ Fin.natAdd 1 =
      encodeTableGate wires gate from right_append _ _, eval_encodeGateToken gate (hArity rfl)
        (hWires rfl) h]
    rfl

private theorem gateCost_encodeActiveGate_le (wires cap : ℕ) :
    circuitGateCost (encodeActiveGate wires cap) ≤ gateTokenCost wires cap + 10 * (2 * cap + 1) + 3 := by
  have hm := gateCost_muxCircuit_le (cap + (cap + 1))
  have hGate := gateCost_encodeGateToken_le wires cap
  simp only [encodeActiveGate, select, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_wiring, circuitGateCost_mapInputs, Nat.zero_add, gateCost_literal]
  omega

/-- Encode the live gates of a padded gate table and retain the framed list in a buffer. -/
def encodeGateRows (s wires cap : ℕ) :
    def_circuit ((s * (3 + (wires + wires))) + (s + 1)) (cap + (cap + 1)) :=
  (encodeRows (encodeActiveGate wires cap) s).comp (attachCount s (3 + (wires + wires)))

private theorem active_gate_word {gates : List (Boolean.Op × List ℕ)} (j : ℕ) :
    (if decide (j < gates.length) then
        delimit (Circuit.encGate circuitGateEncoding (gates.getD j (.const false, []))) else []) =
      (gates[j]?.map (delimit ∘ Circuit.encGate circuitGateEncoding)).getD [] := by
  by_cases h : j < gates.length <;> simp [h, List.getD_eq_getElem?_getD]

theorem eval_encodeGateRows {s wires cap : ℕ} (gates : List (Boolean.Op × List ℕ))
    (hCount : gates.length ≤ s)
    (hArity : ∀ g ∈ gates, g.2.length = Boolean.signature.Arity g.1)
    (hWires : ∀ g ∈ gates, ∀ w ∈ g.2, w < wires)
    (hFit : (encList (Circuit.encGate circuitGateEncoding) gates).length ≤ cap) :
    evalCircuit (encodeGateRows s wires cap)
      (bitsAppend (Cslib.BitString.blocksEquiv.symm fun j : Fin s =>
        encodeTableGate wires (gates.getD j.val (.const false, [])))
        (encodeTableAddress (s + 1) (some gates.length))) =
      bufferedWord cap (encList (Circuit.encGate circuitGateEncoding) gates) hFit := by
  let draw (j : Fin s) := gates.getD j.val (.const false, [])
  let flag (j : Fin s) := decide (j.val < gates.length)
  let rows (j : Fin s) := bitsAppend (fun _ : Fin 1 => flag j) (encodeTableGate wires (draw j))
  let words (j : Fin s) := if flag j then delimit (Circuit.encGate circuitGateEncoding (draw j)) else []
  have hall : (List.ofFn words).flatten = encList (Circuit.encGate circuitGateEncoding) gates := by
    have hpoint : words = fun (j : Fin s) =>
        (gates[j.val]?.map (delimit ∘ Circuit.encGate circuitGateEncoding)).getD [] :=
      funext fun j => active_gate_word j.val
    rw [hpoint, flatMap_buffered_list _ _ gates hCount]
    rfl
  have hLength : (List.ofFn words).flatten.length ≤ cap := hall ▸ hFit
  have hOne (j : Fin s) : (words j).length ≤ cap :=
    (length_le_flatten _ _ (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans hLength
  have hMem (j : Fin s) (hj : flag j = true) : draw j ∈ gates := by
    have h : j.val < gates.length := of_decide_eq_true hj
    dsimp only [draw]
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  rw [encodeGateRows, eval_comp, encodeTableAddress_some (show gates.length < s + 1 by omega),
    eval_attachCount hCount]
  change evalCircuit (encodeRows (encodeActiveGate wires cap) s)
    (Cslib.BitString.blocksEquiv.symm rows) = _
  rw [eval_encodeRows _ s rows words hOne
    (fun j => eval_encodeActiveGate (draw j) (flag j) (fun h => hArity _ (hMem j h))
      (fun h => hWires _ (hMem j h)) (hOne j)) hLength]
  congr 1

/-- The gate bound for serializing the live portion of a padded gate table. -/
@[expose] def encodeGateRowsCost (s wires cap : ℕ) : ℕ :=
  s * (1 + (3 + (wires + wires))) * (6 * s + 9) + (2 * cap + 1) +
    s * (gateTokenCost wires cap + 10 * (2 * cap + 1) + 3 + appendWordCost cap)

theorem gateCost_encodeGateRows_le (s wires cap : ℕ) :
    circuitGateCost (encodeGateRows s wires cap) ≤ encodeGateRowsCost s wires cap := by
  rw [encodeGateRows, circuitGateCost_comp, encodeGateRowsCost]
  have hCount := gateCost_attachCount_le s (3 + (wires + wires))
  have hRows := gateCost_encodeRows_le (encodeActiveGate wires cap) s
  have hStep := gateCost_encodeActiveGate_le wires cap
  have hScaled := Nat.mul_le_mul_left s (Nat.add_le_add_right hStep (appendWordCost cap))
  omega

/-- Encode the fixed number of designated output addresses as framed wire numbers. -/
def encodeOutputRows (o wires cap : ℕ) :
    def_circuit (o * wires) (cap + (cap + 1)) :=
  encodeRows (encodeWireToken wires cap) o

theorem eval_encodeOutputRows {o wires cap : ℕ} (outputs : List ℕ) (hNum : outputs.length = o)
    (hWires : ∀ x ∈ outputs, x < wires) (hFit : (encList encNat outputs).length ≤ cap) :
    evalCircuit (encodeOutputRows o wires cap)
      (Cslib.BitString.blocksEquiv.symm fun j : Fin o => encodeTableAddress wires outputs[j.val]?) =
      bufferedWord cap (encList encNat outputs) hFit := by
  let rows (j : Fin o) := encodeTableAddress wires outputs[j.val]?
  let words (j : Fin o) := (outputs[j.val]?.map (delimit ∘ encNat)).getD []
  have hall : (List.ofFn words).flatten = encList encNat outputs :=
    flatMap_buffered_list _ _ outputs hNum.le
  have hLength : (List.ofFn words).flatten.length ≤ cap := hall ▸ hFit
  have hOne (j : Fin o) : (words j).length ≤ cap :=
    (length_le_flatten _ _ (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans hLength
  have hRow (j : Fin o) : evalCircuit (encodeWireToken wires cap) (rows j) = bufferedWord cap (words j) (hOne j) := by
    have hj : j.val < outputs.length := by omega
    have hh := List.getElem?_eq_getElem hj
    have hwire := hWires outputs[j.val] (List.getElem_mem hj)
    have hToken : (delimit (encNat outputs[j.val])).length ≤ cap := by
      simpa only [words, hh, Option.map_some, Option.getD_some, Function.comp_apply] using hOne j
    simp only [rows, hh]
    rw [encodeTableAddress_some hwire, eval_encodeWireToken ⟨outputs[j.val], hwire⟩ hToken]
    congr 1
    simp only [words, hh, Option.map_some, Option.getD_some, Function.comp_apply]
  rw [encodeOutputRows, eval_encodeRows _ o rows words hOne hRow hLength]
  congr 1

theorem gateCost_encodeOutputRows_le (o wires cap : ℕ) :
    circuitGateCost (encodeOutputRows o wires cap) ≤
      (2 * cap + 1) + o * (wireTokenCost wires cap + appendWordCost cap) := by
  apply (gateCost_encodeRows_le (encodeWireToken wires cap) o).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (gateCost_encodeWireToken_le _ _) _)) _

end Obfuscation.Compiler

end
