module

public import Obfuscation.Lib.CompilerProof.CodeScan
public import Obfuscation.Lib.CompilerProof.LevelEvaluation
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits

/-- The table has one row for each gate at the cap and one address for each output. -/
abbrev circuitTableWidth (n s o : ℕ) : ℕ :=
  s * (3 + ((n + s) + (n + s))) + o * (n + s)

/-- A missing or out-of-range address has no true bit. -/
@[expose] def encodeTableAddress (width : ℕ) (address : Option ℕ) : def_bits width :=
  fun i => decide (address = some i.val)

theorem encodeTableAddress_some {width index : ℕ} (h : index < width) :
    encodeTableAddress width (some index) = oneHot ⟨index, h⟩ := by
  funext i
  simp only [encodeTableAddress, oneHot_apply, Option.some.injEq, Fin.ext_iff]
  exact Bool.eq_iff_iff.mpr (by simp [eq_comm])

/-- The row holds the operation tag followed by the addresses of its arguments. -/
@[expose] def encodeTableGate (width : ℕ) (gate : Boolean.Op × List ℕ) :
    def_bits (3 + (width + width)) :=
  bitsAppend (BitString.ofList 3 (circuitGateTag gate.1))
    (bitsAppend (encodeTableAddress width gate.2[0]?) (encodeTableAddress width gate.2[1]?))

/-- Pad a circuit's gate list with false constants and encode its designated outputs. -/
@[expose] def encodeCircuitTable (n s o : ℕ) (code : List (Boolean.Op × List ℕ) × List ℕ) :
    def_bits (circuitTableWidth n s o) :=
  bitsAppend
    (BitString.blocksEquiv.symm fun j : Fin s =>
      encodeTableGate (n + s) (code.1.getD j.val (.const false, [])))
    (BitString.blocksEquiv.symm fun j : Fin o =>
      encodeTableAddress (n + s) code.2[j.val]?)

private def selectAddress {inputs width : ℕ} (address value : Fin width → Fin inputs) :
    def_circuit inputs 1 :=
  (scanOr fun i => (Formula.input (address i)).and (.input (value i))).toCircuit

private theorem eval_selectAddress {inputs width : ℕ} (address value : Fin width → Fin inputs)
    (x : def_bits inputs) (a : Option ℕ)
    (h : ∀ j, x (address j) = encodeTableAddress width a j) :
    evalCircuit (selectAddress address value) x 0 =
      (a.map fun i => if valid : i < width then x (value ⟨i, valid⟩) else false).getD false := by
  simp only [selectAddress, evalCircuit, Formula.eval_toCircuit]
  rw [Bool.eq_iff_iff, eval_scanOr_eq_true]
  simp only [Formula.eval_and, Formula.eval_input, Bool.and_eq_true, h, encodeTableAddress,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, rfl, hv⟩
    simpa [j.isLt] using hv
  · cases a with
    | none => simp
    | some i =>
      by_cases hi : i < width
      · simp only [Option.map_some, dite_eq_left hi, Option.getD_some]
        exact fun hv => ⟨⟨i, hi⟩, rfl, hv⟩
      · simp [hi]

private theorem gateCost_selectAddress_le {inputs width : ℕ}
    (address value : Fin width → Fin inputs) :
    circuitGateCost (selectAddress address value) ≤ 6 * width + 3 := by
  calc
    _ ≤ 3 * (width * (1 + 1) + 1) :=
      (gateCost_formula_le _).trans (Nat.mul_le_mul_left _ (size_scanOr_le _ (fun _ => by simp)))
    _ = _ := by ring

private def gateFormula : Formula Boolean.signature (3 + (1 + 1)) :=
  let high := Formula.input 0
  let low := Formula.input 1
  let constant := Formula.input 2
  let a := Formula.input 3
  let b := Formula.input 4
  ((high.and low).and (a.or b)).or
    (((high.and low.not).and (a.and b)).or
      (((high.not.and low).and a.not).or ((high.not.and low.not).and constant)))

private theorem eval_gateFormula (op : Boolean.Op) (a b : Bool) :
    gateFormula.eval Boolean.interpretation
      (bitsAppend (BitString.ofList 3 (circuitGateTag op))
        (bitsAppend (fun _ : Fin 1 => a) (fun _ : Fin 1 => b))) =
      Boolean.interpretation op (fun j => if j.val = 0 then a else b) := by
  cases op <;> cases a <;> cases b <;> rfl

private theorem gateCost_gateFormula_le :
    circuitGateCost gateFormula.toCircuit ≤ 60 :=
  (gateCost_formula_le _).trans (by decide)

private def appendLeftCircuit (a b : ℕ) : def_circuit (a + b) a :=
  Circuit.wiring _ (Fin.castAdd b)

private def appendRightCircuit (a b : ℕ) : def_circuit (a + b) b :=
  Circuit.wiring _ (Fin.natAdd a)

private theorem eval_appendLeftCircuit {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    evalCircuit (appendLeftCircuit a b) (bitsAppend x y) = x :=
  funext (Fin.append_left x y)

private theorem eval_appendRightCircuit {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    evalCircuit (appendRightCircuit a b) (bitsAppend x y) = y :=
  funext (Fin.append_right x y)

private def rowTag {w : ℕ} (j : Fin 3) : Fin ((3 + (w + w)) + w) :=
  Fin.castAdd w (Fin.castAdd (w + w) j)

private def rowArg {w : ℕ} (second : Bool) (j : Fin w) : Fin ((3 + (w + w)) + w) :=
  Fin.castAdd w (Fin.natAdd 3 (if second then Fin.natAdd w j else Fin.castAdd w j))

private def rowValue {w : ℕ} (j : Fin w) : Fin ((3 + (w + w)) + w) :=
  Fin.natAdd (3 + (w + w)) j

private def readRowCircuit (w : ℕ) : def_circuit ((3 + (w + w)) + w) 1 :=
  gateFormula.toCircuit.comp
    ((Circuit.wiring _ rowTag).append
      ((selectAddress (rowArg false) rowValue).append (selectAddress (rowArg true) rowValue)))

private def addressValue {w : ℕ} (values : def_bits w) (index : Option ℕ) : Bool :=
  (index.map fun i => if h : i < w then values ⟨i, h⟩ else false).getD false

private theorem eval_readRowCircuit {w : ℕ} (gate : Boolean.Op × List ℕ) (values : def_bits w) :
    evalCircuit (readRowCircuit w) (bitsAppend (encodeTableGate w gate) values) 0 =
      Boolean.interpretation gate.1 (fun j => addressValue values gate.2[j.val]?) := by
  have tag : evalCircuit (Circuit.wiring _ rowTag) (bitsAppend (encodeTableGate w gate) values) =
      BitString.ofList 3 (circuitGateTag gate.1) := by
    funext i
    simp [evalCircuit, Circuit.eval_wiring, rowTag, encodeTableGate, bitsAppend]
  have arg (second : Bool) :
      evalCircuit (selectAddress (rowArg second) rowValue)
          (bitsAppend (encodeTableGate w gate) values) =
        fun _ => addressValue values gate.2[(if second then 1 else 0)]? := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    rw [eval_selectAddress (a := gate.2[(if second then 1 else 0)]?) _ _ _ (fun i => by
      cases second
      · exact (Fin.append_left _ _ _).trans ((Fin.append_right _ _ _).trans (Fin.append_left _ _ _))
      · exact (Fin.append_left _ _ _).trans ((Fin.append_right _ _ _).trans (Fin.append_right _ _ _)))]
    simp only [addressValue, rowValue, bitsAppend, Fin.append_right]
  simp only [readRowCircuit, eval_comp, eval_append, tag, arg, Bool.false_eq_true, ite_false,
    ite_true, evalCircuit, Formula.eval_toCircuit, eval_gateFormula]
  congr 1
  funext j
  have arity (op : Boolean.Op) : Boolean.signature.Arity op ≤ 2 := by cases op <;> simp
  have hj : j.val < 2 := j.isLt.trans_le (arity gate.1)
  by_cases hz : j.val = 0
  · simp [hz]
  · rw [ite_eq_right hz, show j.val = 1 by omega]

private theorem gateCost_readRowCircuit_le (w : ℕ) :
    circuitGateCost (readRowCircuit w) ≤ 12 * w + 66 := by
  simp only [readRowCircuit, circuitGateCost_comp, circuitGateCost_append, circuitGateCost_wiring,
    Nat.zero_add]
  have ha := gateCost_selectAddress_le (width := w) (rowArg false) rowValue
  have hb := gateCost_selectAddress_le (width := w) (rowArg true) rowValue
  have hg := gateCost_gateFormula_le
  omega

private def readGateRow (n s o : ℕ) (j : Fin s) :
    def_circuit (circuitTableWidth n s o + (n + s)) (3 + ((n + s) + (n + s))) :=
  Circuit.wiring _ fun i =>
    Fin.castAdd (n + s) (Fin.castAdd (o * (n + s)) (finProdFinEquiv (j, i)))

private theorem eval_readGateRow {n s o : ℕ} (j : Fin s)
    (code : List (Boolean.Op × List ℕ) × List ℕ) (values : def_bits (n + s)) :
    evalCircuit (readGateRow n s o j) (bitsAppend (encodeCircuitTable n s o code) values) =
      encodeTableGate (n + s) (code.1.getD j.val (.const false, [])) := by
  change evalCircuit (readGateRow n s o j) (bitsAppend (bitsAppend _ _) values) = _
  funext i
  simp only [readGateRow, evalCircuit, Circuit.eval_wiring, Function.comp_apply, bitsAppend,
    Fin.append_left]
  exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) j) i

private def computeGate (n s o : ℕ) (j : Fin s) :
    def_circuit (circuitTableWidth n s o + (n + s)) 1 :=
  (readRowCircuit (n + s)).comp
    ((readGateRow n s o j).append (appendRightCircuit (circuitTableWidth n s o) (n + s)))

private theorem eval_computeGate {n s o : ℕ} (j : Fin s)
    (code : List (Boolean.Op × List ℕ) × List ℕ) (values : def_bits (n + s)) :
    evalCircuit (computeGate n s o j) (bitsAppend (encodeCircuitTable n s o code) values) 0 =
      let gate := code.1.getD j.val (.const false, [])
      Boolean.interpretation gate.1 (fun i => addressValue values gate.2[i.val]?) := by
  simp only [computeGate, eval_comp, eval_append, eval_readGateRow, eval_appendRightCircuit,
    eval_readRowCircuit]

private def storeGate (n s o : ℕ) (j : Fin s) :
    def_circuit (circuitTableWidth n s o + (n + s)) (circuitTableWidth n s o + (n + s)) :=
  let dim := circuitTableWidth n s o + (n + s)
  let position : Fin dim := Fin.natAdd (circuitTableWidth n s o) (Fin.natAdd n j)
  ((Circuit.id _ dim).append (computeGate n s o j)).comapOutputs fun i =>
    if i = position then Fin.last dim else Fin.castAdd 1 i

private theorem eval_storeGate {n s o : ℕ} (j : Fin s)
    (code : List (Boolean.Op × List ℕ) × List ℕ) (values : def_bits (n + s)) :
    evalCircuit (storeGate n s o j) (bitsAppend (encodeCircuitTable n s o code) values) =
      bitsAppend (encodeCircuitTable n s o code)
        (Function.update values (Fin.natAdd n j)
          (let gate := code.1.getD j.val (.const false, [])
           Boolean.interpretation gate.1 (fun i => addressValue values gate.2[i.val]?))) := by
  simp only [storeGate, eval_comapOutputs, eval_append, eval_id]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · have h : Fin.castAdd (n + s) a ≠
        Fin.natAdd (circuitTableWidth n s o) (Fin.natAdd n j) := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := a.isLt
      omega
    simp only [Function.comp_apply, ite_eq_right h, bitsAppend, Fin.append_left]
  · by_cases h : a = Fin.natAdd n j
    · subst a
      simp only [Function.comp_apply, ite_true, bitsAppend, Fin.append_right, Function.update_self]
      rw [show Fin.last (circuitTableWidth n s o + (n + s)) =
        Fin.natAdd (circuitTableWidth n s o + (n + s)) (0 : Fin 1) by rfl,
        Fin.append_right]
      exact eval_computeGate (o := o) j code values
    · have hi : Fin.natAdd (circuitTableWidth n s o) a ≠
          Fin.natAdd (circuitTableWidth n s o) (Fin.natAdd n j) := by
        intro he
        apply h
        apply Fin.ext
        have he' := congrArg Fin.val he
        change circuitTableWidth n s o + a.val =
          circuitTableWidth n s o + (Fin.natAdd n j).val at he'
        exact Nat.add_left_cancel he'
      simp only [Function.comp_apply, ite_eq_right hi, bitsAppend, Fin.append_left,
        Fin.append_right, Function.update_of_ne h]

private theorem gateCost_storeGate_le {n s o : ℕ} (j : Fin s) :
    circuitGateCost (storeGate n s o j) ≤ 12 * (n + s) + 66 := by
  simp only [storeGate, circuitGateCost_comapOutputs, circuitGateCost_append, computeGate,
    circuitGateCost_comp, readGateRow, appendRightCircuit, circuitGateCost_wiring, Nat.zero_add]
  exact gateCost_readRowCircuit_le (n + s)

private def evaluatorInit (n s o : ℕ) :
    def_circuit (circuitTableWidth n s o + n) (circuitTableWidth n s o + (n + s)) :=
  (appendLeftCircuit (circuitTableWidth n s o) n).append
    ((resizeCircuit n (n + s)).comp (appendRightCircuit (circuitTableWidth n s o) n))

private def evaluateGates (n s o : ℕ) :
    (count : ℕ) → count ≤ s →
      def_circuit (circuitTableWidth n s o + n) (circuitTableWidth n s o + (n + s))
  | 0, _ => evaluatorInit n s o
  | count + 1, fit =>
    (storeGate n s o ⟨count, fit⟩).comp (evaluateGates n s o count (by omega))

private theorem gateCost_evaluateGates_le (n s o count : ℕ) (fit : count ≤ s) :
    circuitGateCost (evaluateGates n s o count fit) ≤ 1 + count * (12 * (n + s) + 66) := by
  induction count with
  | zero =>
    simpa only [evaluateGates, evaluatorInit, circuitGateCost_append, circuitGateCost_comp,
      appendLeftCircuit, appendRightCircuit, circuitGateCost_wiring, Nat.zero_add, Nat.zero_mul,
      Nat.add_zero] using gateCost_resizeCircuit_le n (n + s)
  | succ count ih =>
    rw [evaluateGates, circuitGateCost_comp, Nat.succ_mul count (12 * (n + s) + 66)]
    have h₁ := ih (by omega)
    have h₂ := gateCost_storeGate_le (n := n) (o := o) (⟨count, fit⟩ : Fin s)
    omega

private def outputAddress {n s o : ℕ} (j : Fin o) (i : Fin (n + s)) :
    Fin (circuitTableWidth n s o + (n + s)) :=
  Fin.castAdd (n + s) (Fin.natAdd (s * (3 + ((n + s) + (n + s)))) (finProdFinEquiv (j, i)))

private def evaluatorOutputs (n s o : ℕ) :
    def_circuit (circuitTableWidth n s o + (n + s)) o :=
  Circuit.pi fun j => selectAddress (outputAddress (n := n) (s := s) j)
    (Fin.natAdd (circuitTableWidth n s o))

private theorem eval_evaluatorOutputs {n s o : ℕ}
    (code : List (Boolean.Op × List ℕ) × List ℕ) (values : def_bits (n + s)) :
    evalCircuit (evaluatorOutputs n s o) (bitsAppend (encodeCircuitTable n s o code) values) =
      fun j => addressValue values code.2[j.val]? := by
  funext j
  simp only [evaluatorOutputs, evalCircuit, Circuit.eval_pi]
  change evalCircuit (selectAddress _ _) _ 0 = _
  rw [eval_selectAddress (a := code.2[j.val]?) _ _ _ (fun i => by
    simp only [outputAddress, encodeCircuitTable, bitsAppend, Fin.append_left, Fin.append_right]
    exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) j) i)]
  simp only [addressValue, bitsAppend, Fin.append_right]

private theorem gateCost_evaluatorOutputs_le (n s o : ℕ) :
    circuitGateCost (evaluatorOutputs n s o) ≤ o * (6 * (n + s) + 3) := by
  simp only [evaluatorOutputs, circuitGateCost_pi]
  have bound (j : Fin o) := gateCost_selectAddress_le (outputAddress (n := n) (s := s) j)
    (Fin.natAdd (circuitTableWidth n s o))
  exact (Finset.sum_le_sum (fun j _ => bound j)).trans_eq (by simp)

/-- Evaluate a gate table by scanning the two indicated addresses for each gate in order. -/
def tableEvaluator (n s o : ℕ) : def_circuit (circuitTableWidth n s o + n) o :=
  (evaluatorOutputs n s o).comp (evaluateGates n s o s le_rfl)

theorem gateCost_tableEvaluator_le (n s o : ℕ) :
    circuitGateCost (tableEvaluator n s o) ≤
      1 + s * (12 * (n + s) + 66) + o * (6 * (n + s) + 3) := by
  simpa only [tableEvaluator, circuitGateCost_comp] using Nat.add_le_add
    (gateCost_evaluateGates_le n s o s le_rfl) (gateCost_evaluatorOutputs_le n s o)

private def knownWireValues {w : ℕ} (count : ℕ) (trace : List Bool) : def_bits w :=
  fun j => if j.val < count then trace.getD j.val false else false

private theorem gateValue_eq_trace {n s : ℕ} (j : Fin s)
    (gates : List (Boolean.Op × List ℕ)) (valid : Program.IsCodeFrom Boolean.signature n 0 gates)
    (x : def_bits n) :
    let trace := evalCode Boolean.interpretation false (List.ofFn x) gates
    let gate := gates.getD j.val (.const false, [])
    Boolean.interpretation gate.1
      (fun i => addressValue (knownWireValues (w := n + s) (n + j.val) trace) gate.2[i.val]?) =
        trace.getD (n + j.val) false := by
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases h : gates[j.val]? with
  | none =>
    simp only [Option.getD_none]
    change false = _
    have beyond : gates.length ≤ j.val := List.getElem?_eq_none_iff.mp h
    symm
    exact getD_evalCode_of_le _ _ _ _ (by simpa using Nat.add_le_add_left beyond n)
  | some gate =>
    simp only [Option.getD_some]
    have valid' : Program.IsCodeFrom Boolean.signature (List.ofFn x).length 0 gates := by
      simpa using valid
    have trace_eq := getD_evalCode Boolean.interpretation false _ valid' h
    rw [List.length_ofFn] at trace_eq
    rw [trace_eq]
    congr 1
    funext i
    cases hi : gate.2[i.val]? with
    | none => rfl
    | some wire =>
      have indexed := List.getElem?_eq_some_iff.mp h
      obtain ⟨indexBound, eq⟩ := indexed
      have readBound := (valid.getElem j.val indexBound).2 wire
      rw [eq] at readBound
      have readBound := readBound (List.mem_of_getElem? hi)
      have previous : wire < n + j.val := by omega
      have inRange : wire < n + s := by have := j.isLt; omega
      simp only [addressValue, Option.map_some, dite_eq_left inRange, Option.getD_some,
        knownWireValues, ite_eq_left previous, Option.elim_some]

private theorem eval_evaluateGates {n s o : ℕ}
    (code : List (Boolean.Op × List ℕ) × List ℕ)
    (valid : Program.IsCodeFrom Boolean.signature n 0 code.1) (x : def_bits n)
    (count : ℕ) (fit : count ≤ s) :
    let trace := evalCode Boolean.interpretation false (List.ofFn x) code.1
    evalCircuit (evaluateGates n s o count fit) (bitsAppend (encodeCircuitTable n s o code) x) =
      bitsAppend (encodeCircuitTable n s o code) (knownWireValues (n + count) trace) := by
  dsimp only
  induction count with
  | zero =>
    simp only [evaluateGates, evaluatorInit, eval_append, eval_comp, eval_appendLeftCircuit,
      eval_appendRightCircuit, eval_resizeCircuit, Nat.add_zero]
    congr 1
    funext j
    by_cases hj : j.val < n
    · have h : j.val < (List.ofFn x).length := by simpa using hj
      simp only [resize, knownWireValues, ite_eq_left hj,
        getD_evalCode_of_lt _ _ _ _ h, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj,
        Option.getD_some]
    · simp only [resize, dite_eq_right hj, knownWireValues, ite_eq_right hj]
  | succ count ih =>
    rw [evaluateGates, eval_comp, ih (by omega), eval_storeGate]
    congr 1
    funext i
    by_cases h : i = Fin.natAdd n (⟨count, fit⟩ : Fin s)
    · subst i
      simp only [Function.update_self, knownWireValues, Fin.val_natAdd]
      have value_eq := gateValue_eq_trace (⟨count, fit⟩ : Fin s) code.1 valid x
      dsimp only at value_eq
      rw [value_eq, ite_eq_left (show n + count < n + (count + 1) by omega)]
    · have he : i.val ≠ n + count := fun he => h (Fin.ext he)
      have agree : (i.val < n + count) = (i.val < n + (count + 1)) := by
        apply propext
        omega
      simp only [Function.update_of_ne h, knownWireValues]
      split <;> split <;> simp_all

/-- The evaluator agrees with the code semantics on every topologically ordered gate list
within the cap. A missing output or a wire number past the state contributes zero. -/
theorem eval_tableEvaluator_code {n s o : ℕ}
    (code : List (Boolean.Op × List ℕ) × List ℕ)
    (valid : Program.IsCodeFrom Boolean.signature n 0 code.1)
    (fits : code.1.length ≤ s) (x : def_bits n) :
    evalCircuit (tableEvaluator n s o) (bitsAppend (encodeCircuitTable n s o code) x) =
      fun j => code.2[j.val]?.elim false
        (fun i => (evalCode Boolean.interpretation false (List.ofFn x) code.1).getD i false) := by
  simp only [tableEvaluator, eval_comp, eval_evaluateGates _ valid, eval_evaluatorOutputs]
  funext j
  cases h : code.2[j.val]? with
  | none => rfl
  | some i =>
    by_cases hi : i < n + s
    · simp [addressValue, hi, knownWireValues]
    · have hp : (List.ofFn x).length + code.1.length ≤ i := by simp; omega
      rw [addressValue, Option.map_some, dite_eq_right hi, Option.getD_some, Option.elim_some,
        getD_evalCode_of_le Boolean.interpretation false (List.ofFn x) code.1 hp]

/-- With the table of a bounded circuit, evaluation is exactly that circuit's evaluation. -/
theorem eval_tableEvaluator {n s o : ℕ} (c : BoundedCircuit s n o) (x : def_bits n) :
    evalCircuit (tableEvaluator n s o) (bitsAppend (encodeCircuitTable n s o c.val.code) x) =
      evalCircuit c.val x := by
  have valid := ((Circuit.isSome_ofCode_iff (n := n) (m := o) (code := c.val.code)).mp (by simp)).1
  have fits : c.val.code.1.length ≤ s := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize c.val).trans c.property
  rw [eval_tableEvaluator_code _ valid fits]
  funext j
  simpa only [evalCircuit, Circuit.code, List.getElem?_ofFn, dite_eq_left j.isLt, Option.elim_some]
    using (Circuit.eval_eq_getD c.val Boolean.interpretation false x j).symm

theorem circuitSize_tableEvaluator_le (n s o : ℕ) :
    circuitSize (tableEvaluator n s o) ≤ circuitTableWidth n s o + n + 2 * o +
      (1 + s * (12 * (n + s) + 66) + o * (6 * (n + s) + 3)) := by
  rw [circuitSize_eq_ports_add_gateCost]
  exact Nat.add_le_add_left (gateCost_tableEvaluator_le n s o) _

end Obfuscation.Compiler

end
