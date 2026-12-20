module

public import Obfuscation.Defs.OpenPower.Formula

/-! Exact small checks for the masked sum and its carry bit, the grid orientation,
share eligibility, the compiled gate-row formula and the formula printer's encodings. -/

namespace Obfuscation.OpenPower

open Cslib.Circuits ExpGarbling LocalVariables Routing

/-- Two maximal masks force a carry beyond `L_ω + 1` when the scalar is at the stated cap. -/
example :
    let maxMasks : Fin 2 → def_bits (maskWidth 1 0) := fun _ _ => true
    let result := maskedValue (ellP := 1) (W := 0) 63 maxMasks
    result = 2109 ∧ ¬ result < 2 ^ (maskWidth 1 0 + 1) ∧
      unsigned (maskedBits (ellP := 1) (W := 0) 63 maxMasks) = result := by decide

abbrev TestCapacity := wireCoinCount 1 1 + maskTypeCount 1 1 0

def testCell : Site 1 := gridSite 1 0

def testRawType : Fin (maskTypeCount 1 1 0) := maskType (0 : Scalar 1 1) 0

def testMatrix : OutputMatrix 2 TestCapacity 2 := fun _ typ column row =>
  (typ == 0 && column == 1 && row == 1) ||
    (typ == maskSlot (q := 1) (ellP := 1) (W := 0) le_rfl testRawType && column == 0 && row == 1)

/-- The first address bit flips the column, and the same bit is read at the destination
at identity offset. Use one share's bit explicitly to retain the address check under XOR. -/
example :
    localShareBit (q := 1) (ellP := 1) (W := 0) le_rfl testMatrix testCell 0 (.inl (some 0, 0)) = true ∧
    localShareBit (q := 1) (ellP := 1) (W := 0) le_rfl testMatrix testCell 0 (.inl (none, 0)) = false ∧
    localShareBit (q := 1) (ellP := 1) (W := 0) le_rfl testMatrix (gridSite 1 1) 0
      (.inl (none, 0)) = true := by decide

/-- Mask variables with different owners share a middle position, with the indicated raw
bit read in exactly one share for each variable. -/
example :
    let left : Variable 1 1 0 2 0 := .inr (.inr (0, testRawType))
    let right : Variable 1 1 0 2 0 := .inr (.inr (1, testRawType))
    middlePosition left = middlePosition right ∧
    localShareBit (q := 1) (ellP := 1) (W := 0) le_rfl testMatrix testCell 0
      (.inr (1, testRawType)) = false ∧
    localShareBit (q := 1) (ellP := 1) (W := 0) le_rfl testMatrix testCell 1
      (.inr (1, testRawType)) = true := by decide

private theorem eval_toAndNot {n : ℕ} (p : Formula Boolean.signature n) (x : def_bits n) :
    (toAndNot p).eval (fun i => if x i then 1 else 0) =
      if p.eval Boolean.interpretation x then 1 else 0 := by
  induction p with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => rfl
    | not =>
      simp only [toAndNot, def_formula.eval, Formula.eval_gate, Boolean.interpretation, ih]
      exact (show ∀ b : Bool, (1 + (if b then 1 else 0) : ZMod 2) =
        (if !b then 1 else 0) from by decide) _
    | and =>
      simp only [toAndNot, def_formula.eval, Formula.eval_gate, Boolean.interpretation, ih]
      exact (show ∀ a b : Bool, ((if a then 1 else 0) * (if b then 1 else 0) : ZMod 2) =
        (if a && b then 1 else 0) from by decide) _ _
    | or =>
      simp only [toAndNot, def_formula.eval, Formula.eval_gate, Boolean.interpretation, ih]
      exact (show ∀ a b : Bool,
        (1 + (1 + (if a then 1 else 0)) * (1 + (if b then 1 else 0)) : ZMod 2) =
        (if a || b then 1 else 0) from by decide) _ _

def carryScalar : Scalar 1 0 := scalarIndex .computation (.source 0)

def carryDescription : ScalarDescription 1 0 1 := .source (.inr 0) .computation 0

private def carryInputBits : def_bits (FormulaArity 1 0 0 1 1) :=
  let index := (variableEquiv 1 0 0 1 (1 + NB 0)).symm
  let maskBit := index (.inr (.inr (0, maskType carryScalar (0 : Fin (maskWidth 0 0)))))
  fun j => decide (j.val = 0) || j == maskBit

def carryAssignment : Fin (FormulaArity 1 0 0 1 1) → ZMod 2 :=
  fun j => if carryInputBits j then 1 else 0

private def carryCircuit :
    def_circuit (FormulaArity 1 0 0 1 1) (openedWidth 0 0 1) :=
  maskedCircuit (W := 0) (hS := 1) carryScalar carryDescription

private theorem carryEvalBit (k : Fin (openedWidth 0 0 1)) :
    (cellFormula carryScalar carryDescription k).eval carryAssignment =
      if carryCircuit.eval Boolean.interpretation carryInputBits k then 1 else 0 := by
  change (toAndNot (carryCircuit.toFormula k)).eval (fun i => if carryInputBits i then 1 else 0) = _
  rw [eval_toAndNot, Circuit.eval_toFormula]

set_option maxRecDepth 4096 in
/-- A source colour of one and a mask word of one give the printed low bits `0, 1`.
The zero-length vector case has only the colour bit and still requires an integer carry. -/
example : (cellFormula carryScalar carryDescription (0 : Fin (openedWidth 0 0 1))).eval carryAssignment = 0 ∧
    (cellFormula carryScalar carryDescription (1 : Fin (openedWidth 0 0 1))).eval carryAssignment = 1 := by
  rw [carryEvalBit, carryEvalBit]
  decide +kernel

private def turnDestination : Position 1 := ⟨.incoming 0 0, gridSite 1 1⟩

private def turnGate : Gate turnDestination where
  arity := 1
  arity_le := by decide
  inputs := fun _ => ⟨0, by
    unfold predecessors incidentOrder
    rw [List.length_insertionSort]
    decide⟩
  inOrder := by intro i j lt; omega
  table := fun args => args 0

private def turnLayout : Layout 1 0 0 where
  cell v := if h : v = turnDestination then h ▸ .gate turnGate else .zero
  output := Fin.elim0

private def turnScalar : Scalar 1 1 := scalarIndex turnDestination.track (.gate 0 2)

private def turnMatrix : OutputMatrix 1 TestCapacity (M 1) := fun _ typ column row =>
  let wire k := (wireCoinSlot (.outgoing 0 0 : Track 1) k).castLE
    (Nat.le_add_right (wireCoinCount 1 1) (maskTypeCount 1 1 0))
  let mask k := maskSlot (q := 1) (ellP := 1) (W := 0) le_rfl (maskType turnScalar k)
  row == 1 && ((column == 0 && (typ == wire (labelCoinIndex true 0 0) ||
    typ == wire (labelCoinIndex true 1 0) || typ == wire (maskCoinIndex 1))) ||
    (column == 1 && (typ == mask 0 || typ == mask 1)))

-- The selected use and label coordinate give column 386 in both rows of B.
private def turnB : def_bits (NB 1) := fun i =>
  i.val == 386 || i.val == wB 1 + 386

private def turnFormula (k : Fin (openedWidth 1 0 1)) : def_formula (FormulaArity 1 1 0 1 0) :=
  cellFormula turnScalar (scalarDescription turnLayout turnDestination.site turnScalar) k

private def turnValues (B : def_bits (NB 1)) : Fin (FormulaArity 1 1 0 1 0) → ZMod 2 :=
  fieldAssignment (q := 1) (ellP := 1) (W := 0) le_rfl turnMatrix turnDestination.site
    (globalMessage (Fin.elim0 : def_bits 0) B)

private def turnInput : RowInput 1 1 := ⟨some 0, .outgoing 0 0, false, padColumn 4 0 2⟩

private def turnRow : ScalarDescription 1 1 0 :=
  .gate ⟨1, by decide, fun _ => turnInput, fun x => x 0⟩ turnDestination.track 2

private theorem turnTrack : scalarTrack turnScalar = turnDestination.track := by decide +kernel

private theorem turnBand : scalarBand turnScalar = (.gate 0 2 : ScalarBand 1) := by decide +kernel

private theorem turnCell : turnLayout.cell turnDestination = .gate turnGate := by simp [turnLayout]

private theorem turnRead : turnGate.input (0 : Fin 1) = ⟨⟨.outgoing 0 0, gridSite 1 0⟩, 4⟩ := by
  have raw : predecessorTable turnDestination =
      [⟨⟨.incoming 1 0, 2⟩, 2⟩, ⟨⟨.incoming 1 1, 2⟩, 2⟩,
        ⟨⟨.incoming 1 0, 3⟩, 2⟩, ⟨⟨.incoming 1 1, 3⟩, 2⟩,
        ⟨⟨.outgoing 0 0, 2⟩, 4⟩, ⟨⟨.outgoing 0 1, 2⟩, 4⟩] := by decide +kernel
  have read : (predecessors turnDestination)[0]? = some ⟨⟨.outgoing 0 0, gridSite 1 0⟩, 4⟩ := by
    rw [predecessors, incidentOrder, raw]
    simp [Position.number, Track.number, D, siteCount, gridSite, M]
    rfl
  have bound : 0 < (predecessors turnDestination).length := (turnGate.inputs (0 : Fin 1)).isLt
  exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans read)

private theorem turnDescription :
    scalarDescription turnLayout turnDestination.site turnScalar = turnRow := by
  unfold scalarDescription
  dsimp only
  rw [turnTrack, turnBand, turnCell]
  simp only [turnGate, Nat.reducePow, Fin.val_zero, Nat.zero_lt_succ, ite_true, turnRow]
  congr 1
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change RowInput.mk (predecessorOffset _ (turnGate.input (0 : Fin 1)).position.site)
    (turnGate.input (0 : Fin 1)).position.track _
    (padColumn (turnGate.input (0 : Fin 1)).useIndex _ _) = turnInput
  rw [turnRead]
  rfl

private def turnAssignment (B : def_bits (NB 1)) : def_bits (FormulaArity 1 1 0 1 0) :=
  assignment (q := 1) (ellP := 1) (W := 0) le_rfl turnMatrix turnDestination.site
    (globalMessage (Fin.elim0 : def_bits 0) B)

private def turnWord (B : def_bits (NB 1)) : def_bits (openedWidth 1 0 1) :=
  (maskedCircuit (W := 0) (hS := 1) turnScalar turnRow).eval Boolean.interpretation (turnAssignment B)

private theorem turnEvalBit (B : def_bits (NB 1)) (k : Fin (openedWidth 1 0 1)) :
    (turnFormula k).eval (turnValues B) = if turnWord B k then 1 else 0 := by
  unfold turnFormula turnWord
  rewrite [turnDescription]
  change (cellFormula turnScalar turnRow k).eval (fun i => if turnAssignment B i then 1 else 0) = _
  rw [cellFormula, eval_toAndNot, Circuit.eval_toFormula]

private theorem turnWordValues : unsigned (turnWord turnB) = 6 ∧
    unsigned (turnWord (fun _ => false)) = 4 := by
  constructor <;>
    simp only [turnWord, maskedCircuit, scalarTerms, turnRow, unsigned, Boolean.val_eval_sumPairs] <;>
    simp only [List.map_map, Function.comp_def, Boolean.pairVal_eval_pairWithZero,
      padWords, productWords, maskWords, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append,
      wordCircuit, Circuit.eval_pi, Formula.eval_toCircuit, Cslib.BitString.val_equivFin_eq_sum] <;>
    decide +kernel

private theorem turnEvalBitValue {B : def_bits (NB 1)} {y : ℕ} (h : unsigned (turnWord B) = y)
    (k : Fin (openedWidth 1 0 1)) :
    (turnFormula k).eval (turnValues B) = if y.testBit k.val then 1 else 0 := by
  have bit : (unsigned (turnWord B)).testBit k.val = turnWord B k := by
    rw [unsigned, ← Cslib.BitString.toNat_equivBitVec_eq_equivFin]
    exact Cslib.BitString.getLsbD_equivBitVec _ _
  rw [turnEvalBit, ← bit, h]

/-- At M = 2, the extracted turn row selects both unit label words from the
predecessor at column zero. Its output colour contributes one, its two pad
products contribute two, and its local mask contributes three. Clearing B
removes the pad products and changes bit one from one to zero. -/
private theorem turnFormulaRegression : (turnFormula 0).eval (turnValues turnB) = 0 ∧
    (turnFormula 1).eval (turnValues turnB) = 1 ∧
    (turnFormula 2).eval (turnValues turnB) = 1 ∧
    (turnFormula 1).eval (turnValues (fun _ => false)) = 0 := by
  simp only [turnEvalBitValue turnWordValues.1, turnEvalBitValue turnWordValues.2]
  decide +kernel

private def identityTurnRow : ScalarDescription 1 1 0 :=
  .gate ⟨1, by decide, fun _ => { turnInput with offset := none }, fun x => x 0⟩
    turnDestination.track 2

private def falseTurnRow : ScalarDescription 1 1 0 :=
  .gate ⟨1, by decide, fun _ => turnInput, fun _ => false⟩ turnDestination.track 2

-- Changing the input offset changes its ordinal in the public operand record.
example : turnRow.code = [3, 3, 2, 1, 1, 1, 0, 386, 0, 1] ∧
    identityTurnRow.code = [3, 3, 2, 1, 0, 1, 0, 386, 0, 1] ∧
    turnRow.code ≠ identityTurnRow.code := by decide

-- Changing one truth-table entry changes the last entry of that record.
example : falseTurnRow.code = [3, 3, 2, 1, 1, 1, 0, 386, 0, 0] ∧
    turnRow.code ≠ falseTurnRow.code := by decide

example : formulaRequest (W := 0) (hS := 1) turnScalar turnRow 0 ≠
    formulaRequest (W := 0) (hS := 1) turnScalar turnRow 1 := by decide

example : formulaRequest (W := 0) (hS := 1) turnScalar turnRow 0 ≠
    formulaRequest (W := 0) (hS := 1) turnScalar identityTurnRow 0 := by decide

private def variableFormula (i : Fin 2) : def_formula 2 := .leaf (.variable i)

private def constantAnd (b : ZMod 2) : def_formula 2 :=
  .and (variableFormula 0) (.leaf (.constant b))

example : formulaSyntax (variableFormula 0) = .input 0 ∧
    formulaSyntax (variableFormula 1) = .input 1 ∧
    formulaSyntax (variableFormula 0) ≠ formulaSyntax (variableFormula 1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro same
  have values := congrArg (fun p => p.eval Boolean.interpretation (fun i => i == 0)) same
  change true = false at values
  nomatch values

example : formulaSyntax (constantAnd 0) = (Formula.input 0).and (Formula.const false) ∧
    formulaSyntax (constantAnd 1) = (Formula.input 0).and (Formula.const true) ∧
    formulaSyntax (constantAnd 0) ≠ formulaSyntax (constantAnd 1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro same
  have values := congrArg (fun p => p.eval Boolean.interpretation (fun _ => true)) same
  change false = true at values
  nomatch values

example : formulaWord (variableFormula 0) ≠ formulaWord (variableFormula 1) := by decide

example : formulaWord (constantAnd 0) ≠ formulaWord (constantAnd 1) := by decide

-- Evaluate the depth and node count on the circuit's wires. In the AND/NOT
-- translation an OR adds three layers and four nodes.
private def shapeInterpretation : Interpretation Boolean.signature (ℕ × ℕ)
  | .const _ => fun _ => (0, 1)
  | .not => fun args => ((args 0).1 + 1, (args 0).2 + 1)
  | .and => fun args => (max (args 0).1 (args 1).1 + 1, (args 0).2 + (args 1).2 + 1)
  | .or => fun args => (max (args 0).1 (args 1).1 + 3, (args 0).2 + (args 1).2 + 4)

private theorem toAndNot_shape {n : ℕ} (p : Formula Boolean.signature n) :
    ((toAndNot p).depth, (toAndNot p).size) = p.eval shapeInterpretation (fun _ => (0, 1)) := by
  induction p with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => rfl
    | not =>
      simp only [Formula.eval_gate, toAndNot, shapeInterpretation, ← ih, def_formula.depth,
        def_formula.size]
    | and =>
      simp only [Formula.eval_gate, toAndNot, shapeInterpretation, ← ih, def_formula.depth,
        def_formula.size]
    | or =>
      simp only [Formula.eval_gate, toAndNot, shapeInterpretation, ← ih, def_formula.depth,
        def_formula.size, Prod.mk.injEq]
      omega

-- An opened colour from a zero-width raw label, with no mask words.
private def smallFormula : def_formula (FormulaArity 1 0 0 0 1) :=
  cellFormula (scalarIndex .computation (.source 0)) (.source (.inr 0) .computation 0) 0

set_option maxRecDepth 32768 in
/-- Evaluate the bounds from `lem:formula` on a low-bit formula that exceeds a 512-node cap. -/
private theorem smallFormulaShape : smallFormula.depth = 24 ∧ smallFormula.size = 516 ∧
    formulaAuxLength 0 0 0 = 589824 ∧ formulaDepthBound 0 0 0 = 2944 ∧
    formulaSizeBound 0 0 0 = 2 ^ 2945 ∧
    smallFormula.depth ≤ formulaDepthBound 0 0 0 ∧
    smallFormula.size ≤ formulaSizeBound 0 0 0 ∧ ¬ smallFormula.size ≤ 512 := by
  have counts : (smallFormula.depth, smallFormula.size) = (24, 516) := by
    unfold smallFormula cellFormula
    rw [toAndNot_shape, Circuit.eval_toFormula]
    decide +kernel
  have depth : smallFormula.depth = 24 := congrArg Prod.fst counts
  have size : smallFormula.size = 516 := congrArg Prod.snd counts
  refine ⟨depth, size, ?_⟩
  rw [depth, size]
  decide +kernel

end Obfuscation.OpenPower
