module

public import Obfuscation.Lib.CompilerProof.SizeCircuits

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- Encode a bounded position by a word with one true bit. -/
def oneHot {n : ℕ} (position : Fin n) : def_bits n := fun j => decide (j = position)

@[simp] theorem oneHot_apply {n : ℕ} (position j : Fin n) :
    oneHot position j = decide (j = position) := rfl

/-- The disjunction of a family of formulas. -/
def scanOr {n m : ℕ} (terms : Fin m → Formula Boolean.signature n) :
    Formula Boolean.signature n :=
  Formula.orList (List.ofFn terms)

/-- The conjunction of a family of formulas. -/
def scanAnd {n m : ℕ} (terms : Fin m → Formula Boolean.signature n) :
    Formula Boolean.signature n :=
  Formula.andList (List.ofFn terms)

theorem eval_scanOr_eq_true {n m : ℕ} (terms : Fin m → Formula Boolean.signature n)
    (inputWord : def_bits n) :
    (scanOr terms).eval Boolean.interpretation inputWord = true ↔
      ∃ j, (terms j).eval Boolean.interpretation inputWord = true := by
  simp [scanOr, List.any_eq_true]

theorem eval_scanAnd_eq_true {n m : ℕ} (terms : Fin m → Formula Boolean.signature n)
    (inputWord : def_bits n) :
    (scanAnd terms).eval Boolean.interpretation inputWord = true ↔
      ∀ j, (terms j).eval Boolean.interpretation inputWord = true := by
  simp [scanAnd, List.all_eq_true]

private theorem sum_formula_sizes_le {n m q : ℕ} (terms : Fin m → Formula Boolean.signature n)
    (h : ∀ j, (terms j).size ≤ q) :
    ((List.ofFn terms).map Formula.size).sum ≤ m * q := by
  rw [List.map_ofFn, List.sum_ofFn]
  simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j)

theorem size_scanOr_le {n m q : ℕ} (terms : Fin m → Formula Boolean.signature n)
    (h : ∀ j, (terms j).size ≤ q) : (scanOr terms).size ≤ m * (q + 1) + 1 := by
  by_cases he : List.ofFn terms = []
  · simp [scanOr, he]
  have hsize := Formula.size_orList_add_one he
  have hsum := sum_formula_sizes_le terms h
  simp only [List.length_ofFn] at hsize
  rw [Nat.mul_add, Nat.mul_one]
  unfold scanOr
  omega

theorem size_scanAnd_le {n m q : ℕ} (terms : Fin m → Formula Boolean.signature n)
    (h : ∀ j, (terms j).size ≤ q) : (scanAnd terms).size ≤ m * (q + 1) + 1 := by
  by_cases he : List.ofFn terms = []
  · simp [scanAnd, he]
  have hsize := Formula.size_andList_add_one he
  have hsum := sum_formula_sizes_le terms h
  simp only [List.length_ofFn] at hsize
  rw [Nat.mul_add, Nat.mul_one]
  unfold scanAnd
  omega

theorem gateCost_formula_le {n : ℕ} (f : Formula Boolean.signature n) :
    circuitGateCost f.toCircuit ≤ 3 * f.size := by
  have h := circuitSize_le_of_gateCount f.toCircuit
    (show f.toCircuit.size ≤ f.size by simp)
  rw [circuitSize_eq_ports_add_gateCost] at h
  omega

/-- Read an output word from a table of static wiring patterns, with zero for a missing wire.
The first input word is a one-hot row index, and the second contains the available wires. -/
def indexedRead {rows wires out : ℕ} (wire : Fin rows → Fin out → Option (Fin wires)) :
    def_circuit (rows + wires) out :=
  Circuit.pi fun j =>
    (scanOr fun row => match wire row j with
      | some i => (Formula.input (Fin.castAdd wires row)).and (.input (Fin.natAdd rows i))
      | none => Formula.const false).toCircuit

theorem eval_indexedRead {rows wires out : ℕ} (wire : Fin rows → Fin out → Option (Fin wires))
    (row : Fin rows) (x : def_bits wires) :
    evalCircuit (indexedRead wire) (bitsAppend (oneHot row) x) =
      fun j => ((wire row j).map x).getD false := by
  funext j
  simp only [indexedRead, Circuit.eval_pi, Formula.eval_toCircuit]
  rw [Bool.eq_iff_iff, eval_scanOr_eq_true]
  constructor
  · rintro ⟨a, ha⟩
    cases h : wire a j with
    | none => simp [h] at ha
    | some i =>
      simp only [h, Formula.eval_and, Formula.eval_input, Fin.append_left, Fin.append_right,
        oneHot_apply, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨rfl, hi⟩ := ha
      simp [h, hi]
  · intro h
    refine ⟨row, ?_⟩
    cases hwire : wire row j with
    | none => simp [hwire] at h
    | some i => simpa [hwire, bitsAppend] using h

theorem gateCost_indexedRead_le {rows wires out : ℕ}
    (wire : Fin rows → Fin out → Option (Fin wires)) :
    circuitGateCost (indexedRead wire) ≤ out * (6 * rows + 3) := by
  rw [indexedRead, circuitGateCost_pi]
  have bound (j : Fin out) : (scanOr (n := rows + wires) fun row => match wire row j with
      | some i => (Formula.input (Fin.castAdd wires row)).and (.input (Fin.natAdd rows i))
      | none => Formula.const false).size ≤ rows * (1 + 1) + 1 :=
    size_scanOr_le _ fun row => by cases wire row j <;> simp
  have h (j : Fin out) := (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (bound j))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => h j
  simpa [Nat.mul_add, Nat.mul_comm rows 2, ← Nat.mul_assoc] using hsum

/-- Set each output wire to its statically specified value for the chosen row. -/
def indexedConstant {rows out : ℕ} (table : Fin rows → def_bits out) :
    def_circuit rows out :=
  Circuit.pi fun j =>
    (scanOr fun row => if table row j then Formula.input row else Formula.const false).toCircuit

theorem eval_indexedConstant {rows out : ℕ} (table : Fin rows → def_bits out)
    (row : Fin rows) :
    evalCircuit (indexedConstant table) (oneHot row) = table row := by
  funext j
  simp only [indexedConstant, Circuit.eval_pi, Formula.eval_toCircuit]
  rw [Bool.eq_iff_iff, eval_scanOr_eq_true]
  constructor
  · rintro ⟨r, h⟩
    split at h
    · have : r = row := by simpa using h
      simpa [this] using ‹table r j = true›
    · simp at h
  · intro h
    exact ⟨row, by simp [h]⟩

theorem gateCost_indexedConstant_le {rows out : ℕ} (table : Fin rows → def_bits out) :
    circuitGateCost (indexedConstant table) ≤ out * (6 * rows + 3) := by
  rw [indexedConstant, circuitGateCost_pi]
  have bound (j : Fin out) :
      (scanOr fun row => if table row j then Formula.input row else Formula.const false).size ≤
        rows * (1 + 1) + 1 :=
    size_scanOr_le _ fun row => by split <;> simp
  have h (j : Fin out) := (gateCost_formula_le _).trans (Nat.mul_le_mul_left 3 (bound j))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => h j
  simpa [Nat.mul_add, Nat.mul_comm rows 2, ← Nat.mul_assoc] using hsum

/-- Copy a window at the selected start position, with zero for addresses past the word. -/
def indexedWindow (starts width out : ℕ) : def_circuit (starts + width) out :=
  indexedRead fun row j => if h : row.val + j.val < width then some ⟨row.val + j.val, h⟩ else none

theorem eval_indexedWindow {starts width out : ℕ}
    (row : Fin starts) (x : def_bits width) :
    evalCircuit (indexedWindow starts width out) (bitsAppend (oneHot row) x) =
      field x row.val := by
  rw [indexedWindow, eval_indexedRead]
  funext j
  simp only [field]
  split <;> simp_all

theorem gateCost_indexedWindow_le (starts width out : ℕ) :
    circuitGateCost (indexedWindow starts width out) ≤ out * (6 * starts + 3) :=
  gateCost_indexedRead_le _

/-- The gate-cost of a circuit composition formed by repeating a public list of stages. -/
theorem gateCost_foldl_comp_le {n width steps : ℕ} (stages : Fin steps → def_circuit width width)
    (init : def_circuit n width) (bound : ℕ) (hs : ∀ j, circuitGateCost (stages j) ≤ bound) :
    circuitGateCost (Fin.foldl steps (fun acc j => (stages j).comp acc) init) ≤
      circuitGateCost init + steps * bound := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Fin.foldl_succ_last, circuitGateCost_comp, Nat.succ_mul]
    have hprev := ih (stages ∘ Fin.castSucc) (fun j => hs j.castSucc)
    dsimp only [Function.comp_apply] at hprev
    have hlast := hs (Fin.last steps)
    omega

end Obfuscation.Compiler

end
