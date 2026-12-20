module

public import Obfuscation.Lib.CompilerProof.CodeTokens

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Turing.MultiTapeTM

/-- Apply two circuits to the two fields of an input word. Each operand keeps its own inputs. -/
def parallelCircuit {a b c d : ℕ} (left : def_circuit a c) (right : def_circuit b d) :
    def_circuit (a + b) (c + d) :=
  (left.mapInputs (Fin.castAdd b)).append (right.mapInputs (Fin.natAdd a))

@[simp] theorem eval_parallelCircuit {a b c d : ℕ} (left : def_circuit a c) (right : def_circuit b d)
    (x : def_bits a) (y : def_bits b) :
    evalCircuit (parallelCircuit left right) (bitsAppend x y) =
      bitsAppend (evalCircuit left x) (evalCircuit right y) := by
  simp only [parallelCircuit, eval_append, eval_mapInputs]
  exact congrArg₂ bitsAppend (congrArg (evalCircuit left) (left_append x y))
    (congrArg (evalCircuit right) (right_append x y))

@[simp] theorem gateCost_parallelCircuit {a b c d : ℕ} (left : def_circuit a c)
    (right : def_circuit b d) :
    circuitGateCost (parallelCircuit left right) = circuitGateCost left + circuitGateCost right := by
  simp [parallelCircuit]

theorem packLengthEq (count row : ℕ) : (count + 1) * row = row + count * row := by
  rw [Nat.succ_mul, Nat.add_comm]

/-- Read a fixed number of successive rows, carrying the unused suffix from each read to the next. -/
def decodeRows {width row : ℕ} (step : def_circuit width (row + width)) :
    (count : ℕ) → def_circuit width (count * row)
  | 0 => Circuit.wiring Boolean.signature fun j => Fin.elim0 (j.cast (Nat.zero_mul row))
  | count + 1 =>
    let headWire := Circuit.id Boolean.signature row
    let rows := (parallelCircuit headWire (decodeRows step count)).comp step
    rows.comapOutputs (Fin.cast (packLengthEq count row))

theorem packRows_cons {count row : ℕ} (word : Fin (count + 1) → def_bits row) :
    Cslib.BitString.blocksEquiv.symm word =
      bitsAppend (word 0) (Cslib.BitString.blocksEquiv.symm (fun j => word j.succ)) ∘
        Fin.cast (packLengthEq count row) := by
  apply List.ofFn_inj.mp
  rw [Cslib.BitString.ofFn_blocksEquiv_symm, List.ofFn_succ, List.flatten_cons]
  have eqCast {a b : ℕ} (h : a = b) (w : def_bits b) :
      List.ofFn (w ∘ Fin.cast h) = List.ofFn w := by subst b; rfl
  rw [eqCast, List.ofFn_fin_append, Cslib.BitString.ofFn_blocksEquiv_symm]

private theorem eval_decodeRows_succ {width row : ℕ}
    (step : def_circuit width (row + width)) (count : ℕ) (input : def_bits width)
    (head : def_bits row) (rest : def_bits width)
    (hs : evalCircuit step input = bitsAppend head rest) :
    evalCircuit (decodeRows step (count + 1)) input =
      bitsAppend head (evalCircuit (decodeRows step count) rest) ∘
        Fin.cast (packLengthEq count row) := by
  simp only [decodeRows, eval_comapOutputs, eval_comp, hs, eval_parallelCircuit, eval_id]

theorem gateCost_decodeRows (width row count : ℕ) (step : def_circuit width (row + width)) :
    circuitGateCost (decodeRows step count) = count * circuitGateCost step := by
  induction count with
  | zero => simp [decodeRows]
  | succ count ih =>
    have hId : circuitGateCost (Circuit.id Boolean.signature row) = 0 := rfl
    simp only [decodeRows, circuitGateCost_comapOutputs, circuitGateCost_comp,
      gateCost_parallelCircuit, hId, Nat.zero_add, ih, Nat.succ_mul]
    omega

/-- Decode the requested rows of a framed list. When the list is exhausted, a parser for
an empty stream returns the stated default row. -/
theorem eval_decodeRows {α : Type} {width row : ℕ} (step : def_circuit width (row + width))
    (codec : α ↪ List Bool) (render : α → def_bits row) (defaultRow : def_bits row)
    (valid : α → Prop)
    (hZero : evalCircuit step (Cslib.BitString.ofList width []) =
      bitsAppend defaultRow (Cslib.BitString.ofList width []))
    (hStep : ∀ x xs, valid x → (encList codec (x :: xs)).length ≤ width →
      evalCircuit step (Cslib.BitString.ofList width (encList codec (x :: xs))) =
        bitsAppend (render x) (Cslib.BitString.ofList width (encList codec xs)))
    (count : ℕ) (xs : List α) (hx : ∀ x ∈ xs, valid x) (fit : (encList codec xs).length ≤ width) :
    evalCircuit (decodeRows step count) (Cslib.BitString.ofList width (encList codec xs)) =
      Cslib.BitString.blocksEquiv.symm fun j => (xs[j.val]?.map render).getD defaultRow := by
  induction count generalizing xs with
  | zero =>
    funext j
    exact Fin.elim0 (j.cast (Nat.zero_mul row))
  | succ count ih =>
    cases xs with
    | nil =>
      rw [encList_nil, eval_decodeRows_succ step count _ _ _ hZero, packRows_cons]
      rw [← encList_nil codec, ih [] hx]
      · rfl
      · simp
    | cons x xs =>
      have hx' : ∀ a ∈ xs, valid a := fun a ha => hx a (by simp [ha])
      have hfit' : (encList codec xs).length ≤ width := by
        rw [encList_cons, List.length_append] at fit
        omega
      have h := hStep x xs (hx x (by simp)) fit
      rw [eval_decodeRows_succ step count _ _ _ h, ih xs hx' hfit', packRows_cons]
      rfl

/-- Map the binary value of a framed wire number to its output row, and return the
unprocessed portion of the stream. -/
def popWire (width wires : ℕ) : def_circuit width (wires + width) :=
  (parallelCircuit (decodeWire width wires) (Circuit.id Boolean.signature width)).comp
    (popFrame width width)

theorem eval_popWire {width wires : ℕ} (wire : Fin wires) (suffix : List Bool)
    (fit : (Cslib.Encoding.delimit (encNat wire.val) ++ suffix).length ≤ width) :
    evalCircuit (popWire width wires)
      (Cslib.BitString.ofList width (Cslib.Encoding.delimit (encNat wire.val) ++ suffix)) =
      bitsAppend (oneHot wire) (Cslib.BitString.ofList width suffix) := by
  have hw : (encNat wire.val).length ≤ width := by
    rw [List.length_append, Cslib.Encoding.length_delimit] at fit
    omega
  simp only [popWire, eval_comp, eval_popFrame _ _ hw fit, eval_parallelCircuit, eval_decodeWire,
    eval_id]

theorem gateCost_popWire_le (width wires : ℕ) :
    circuitGateCost (popWire width wires) ≤
      (2 * width + 1) * (3 * width + 9) + 1 + width * (6 * (width + 1) + 3) +
        wires * (12 * width + 9) := by
  have hId : circuitGateCost (Circuit.id Boolean.signature width) = 0 := rfl
  simp only [popWire, circuitGateCost_comp, gateCost_parallelCircuit, hId, Nat.add_zero]
  exact Nat.add_le_add (gateCost_popFrame_le _ _) (gateCost_decodeWire_le _ _)

/-- The one-hot representation of a possibly absent wire. -/
def optionalWire (wires : ℕ) (wire : Option ℕ) : def_bits wires :=
  fun j => decide (wire = some j.val)

theorem optionalWire_some {wires : ℕ} (wire : Fin wires) :
    optionalWire wires (some wire.val) = oneHot wire := by
  funext j
  simp [optionalWire, oneHot_apply, Fin.ext_iff, eq_comm]

private theorem ofList_false_singleton (width : ℕ) :
    Cslib.BitString.ofList width [false] = Cslib.BitString.ofList width [] := by
  funext j
  change [false].getD j.val false = [].getD j.val false
  rcases j.val with _ | j <;> rfl

theorem eval_popFrame_empty {width cap : ℕ} (h : 1 ≤ width) :
    evalCircuit (popFrame width cap) (Cslib.BitString.ofList width []) =
      bitsAppend (bufferedWord cap [] (Nat.zero_le cap)) (Cslib.BitString.ofList width []) := by
  have hp := eval_popFrame (width := width) (cap := cap) [] [] (by simp) (by simpa using h)
  change evalCircuit (popFrame width cap) (Cslib.BitString.ofList width [false]) =
    bitsAppend (bufferedWord cap [] (Nat.zero_le cap)) (Cslib.BitString.ofList width []) at hp
  simpa only [ofList_false_singleton] using hp

theorem eval_popWire_empty {width wires : ℕ} (h : 1 ≤ width) :
    evalCircuit (popWire width wires) (Cslib.BitString.ofList width []) =
      bitsAppend (optionalWire wires (some 0)) (Cslib.BitString.ofList width []) := by
  simp only [popWire, eval_comp, eval_popFrame_empty (cap := width) h, eval_parallelCircuit,
    eval_id]
  congr 1
  rw [eval_decodeWire_zero]
  funext j
  simp [optionalWire, eq_comm]

theorem eval_decodeWireRows (width wires count : ℕ) (hwidth : 1 ≤ width) (xs : List ℕ)
    (hx : ∀ x ∈ xs, x < wires) (fit : (encList encNat xs).length ≤ width) :
    evalCircuit (decodeRows (popWire width wires) count)
      (Cslib.BitString.ofList width (encList encNat xs)) =
      Cslib.BitString.blocksEquiv.symm fun j =>
        optionalWire wires (some (xs.getD j.val 0)) := by
  have h := eval_decodeRows (popWire width wires) encNat (fun x => optionalWire wires (some x))
    (optionalWire wires (some 0)) (· < wires) (eval_popWire_empty hwidth)
    (fun x rest hx hf => by
      rw [encList_cons] at hf ⊢
      rw [eval_popWire ⟨x, hx⟩ _ hf, optionalWire_some ⟨x, hx⟩])
    count xs hx fit
  rw [h]
  congr 1
  funext j
  rw [List.getD_eq_getElem?_getD]
  cases xs[j.val]? <;> rfl

end Obfuscation.Compiler

end
