module

public import Obfuscation.Statements.lem_formula
import Obfuscation.Lib.OpenPower.FormulaEvaluation
import Obfuscation.Lib.OpenPower.FormulaBounds
import Obfuscation.Lib.OpenPower.FormulaPrinter

/-!
Proof of `lem_formula`, the cell formula printer, depth, size and evaluation.
Outside Lean: none. The imported helpers give the circuit and
multi-tape machine declarations used in each clause.
-/

@[expose] public section

namespace Obfuscation

open OpenPower

theorem lem_formula : Statements.lem_formula := by
  refine ⟨FormulaPrinter.formulaPrinter, FormulaPrinter.formulaPrinter_polyTime, ?_⟩
  intro q ellP W hS n o layout site s k
  dsimp only
  refine ⟨FormulaPrinter.formulaPrinter_eq s (scalarDescription layout site s) k,
    cellFormula_depth_le s (scalarDescription layout site s) k,
    cellFormula_size_le s (scalarDescription layout site s) k, ?_⟩
  intro P0 fits matrix x rawB
  exact cellFormula_eval fits matrix site x rawB layout s k

end Obfuscation

end
