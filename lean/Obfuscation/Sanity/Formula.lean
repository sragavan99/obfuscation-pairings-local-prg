module

public import Obfuscation.Defs.Formula

namespace Obfuscation.Sanity

private def formulaInput : def_formula 1 := .leaf (.variable 0)
private def formulaNot : def_formula 1 := .not formulaInput
private def formulaAnd : def_formula 1 := .and formulaNot (.leaf (.constant 1))

example : formulaAnd.depth = 2 ∧ formulaAnd.size = 4 ∧ formulaAnd.vertexCount = 6 := by decide

-- The middle edge is specific to the series construction, and the shortcut to NOT.
example : (def_formula_graph formulaAnd).edges.map FormulaEdge.endpoints =
    [(0, 1), (1, 2), (2, 3), (0, 3), (3, 4), (4, 5)] := by decide

-- The two NOT paths cancel when the variable is one, including after joining the next graph.
example : (def_formula_graph formulaAnd).pathSum (fun _ => 1) 0 = 0 := by decide
example : (def_formula_graph formulaAnd).pathSum (fun _ => 0) 0 = 1 := by decide

private def paddedNot : FormulaGraph 1 := (def_formula_graph formulaNot).pad 6 (by decide)

-- Padding keeps the old interior numbers and moves the sink, leaving vertices 3 and 4 isolated.
example : paddedNot.edges.map FormulaEdge.endpoints = [(0, 1), (1, 2), (2, 5), (0, 5)] := by decide
example : paddedNot.topologicalOrder = [0, 1, 2, 3, 4, 5] := by decide
example : paddedNot.pathSum (fun _ => 0) 4 = 0 := by decide

-- The common cap four pads both formula graphs to eight vertices.
example :
    (paddedFormulaGraph formulaAnd 4 (by decide)).vertexCount = 8 ∧
    (paddedFormulaGraph formulaInput 4 (by decide)).edges.map FormulaEdge.endpoints =
      [(0, 7)] := by decide

example : formulaSystemDesc formulaNot 4 (by decide) 1 2 = .variable 0 := by decide
example : formulaSystemDesc formulaNot 4 (by decide) 0 3 = .constant 0 := by decide

-- At minimum width the leaf has one unknown and a zero-length shift tape.
example : formulaSolve (def_formula_system formulaInput 0 (by decide) (fun _ => 1)) 0 = 1 :=
  by decide
example : triangularMaskShift (n := 0) (fun i => Fin.elim0 i) 0 = 0 := by decide

private def paddedLeaf : FormulaSystem 1 :=
  def_formula_system formulaInput 1 (by decide) (fun _ => 1)
private def maskU : FormulaSquare 1 := triangularMaskU (fun _ => 1)
private def maskShift : FormulaVector 1 := triangularMaskShift (fun _ => 1)
private def maskedLeaf : FormulaSystem 1 := triangularMask paddedLeaf maskU maskShift

-- Both masks act nontrivially. In particular the last column changes at row zero even though
-- the first solution coordinate does not change.
example : paddedLeaf 0 2 = 1 ∧ maskedLeaf 0 2 = 0 ∧ maskedLeaf 1 2 = 1 := by decide
example : formulaSolve maskedLeaf 0 = 1 ∧ formulaSolve maskedLeaf 1 = 1 := by decide

-- The simulator fixes the first solution bit and multiplies by the drawn block.
example :
    let u : FormulaUpperTape 1 := fun _ => 1
    let z : FormulaShiftTape 1 := fun _ => 1
    let simulated := triangularMaskSim 1 u z
    formulaSolve simulated 0 = 1 ∧
      ∀ i : Fin 2, formulaSystemRight simulated i =
        Matrix.mulVec (triangularMaskU u) (Fin.cons 1 z) i := by
  decide

-- At n = 1 there is one free upper entry and one free shift entry.
example (u : FormulaUpperTape 1) (z : FormulaShiftTape 1) :
    triangularMaskTapeLaw 1 (u, z) = 1 / 4 := by
  have tapeCount : Fintype.card (FormulaUpperTape 1 × FormulaShiftTape 1) = 4 := by decide
  rw [triangularMaskTapeLaw, Cslib.Probability.PMF.uniformOfFintype_apply, tapeCount,
    Nat.cast_ofNat, one_div]

end Obfuscation.Sanity
