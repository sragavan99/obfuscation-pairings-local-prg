module

public import Obfuscation.Lib.OpenPower.FormulaPrinterRequest
public import Obfuscation.Lib.OpenPower.FormulaPrinterUnfold
import Obfuscation.Lib.OpenPower.FormulaBounds
import CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Assembly, unfolding and output size for the polynomial-time printer in `lem_formula`.
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce.PolyTime`
(`pairWithZeroCode_eq_code`, `sumPairsCode_eq_code`,
`computableInPolyTime_pairWithZeroCode`, `computableInPolyTime_sumPairsCode`),
and the MultiTape polynomial-time composition and list map laws
(`ComputableInPolyTime.comp`, `mapWith`, `unary_to_binary`).
-/

public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean ExpGarbling
open Turing.MultiTapeTM ComputableInPolyTime

/-- Generate the carry-save reduction and carry-lookahead finish from the supplied word codes. -/
def renderWordSum (p : Request) (words : List Code) : Code :=
  sumPairsCode (numArity p) (wordWidth p)
    (words.map (pairWithZeroCode (numArity p) (wordWidth p)))

theorem renderWordSum_polyTime {words : Request → List Code}
    (hwords : ComputableInPolyTime words encRequest (encList encCode)) :
    ComputableInPolyTime (fun p => renderWordSum p (words p)) encRequest encCode := by
  have hn := unary_to_binary.comp numArity_polyTime
  have hw := wordWidth_polyTime
  have hp := fst encRequest encCode
  exact computableInPolyTime_sumPairsCode hn hw
    (mapWith (computableInPolyTime_pairWithZeroCode (hn.comp hp) (hw.comp hp) (snd _ _))
      id' hwords)

theorem renderWordSum_eq {q ellP W hS n : ℕ} (ops : List ℕ)
    (words : List (def_circuit (FormulaArity q ellP W hS n) (openedWidth ellP W hS))) :
    renderWordSum ([q, ellP, W, hS, n], ops) (words.map Circuit.code) =
      (sumPairs _ _ (words.map pairWithZero)).code := by
  change sumPairsCode (FormulaArity q ellP W hS n) (openedWidth ellP W hS)
    ((words.map Circuit.code).map (pairWithZeroCode _ _)) = _
  rw [List.map_map, ← sumPairsCode_eq_code, List.map_map]
  apply congrArg (sumPairsCode (FormulaArity q ellP W hS n) (openedWidth ellP W hS))
  apply List.map_congr_left
  intro c _
  exact pairWithZeroCode_eq_code c

/-- Decode the request, generate its circuit and emit the requested output in formula syntax. -/
def emitFormulaWord (render : Request → Code) (input : List Bool) : List Bool :=
  let p := requestData input
  unfoldCode (numArity p) (storageCap p) (render p) (operand p 1)

theorem emitFormulaWord_polyTime {render : Request → Code}
    (h : ComputableInPolyTime render encRequest encCode) :
    ComputableInPolyTime (emitFormulaWord render) encBits encBits :=
  (unfoldCode_polyTime numArity_polyTime storageCap_binary_polyTime storageCap_unary_polyTime
    (fun _ => le_rfl) h (operand_polyTime 1)).comp requestData_polyTime

/-- The storage cap never truncates the requested formula when the circuit renderer is exact. -/
theorem emitFormulaWord_eq {q ellP W hS n : ℕ} (render : Request → Code)
    (s : Scalar q ellP) (description : ScalarDescription q ellP n)
    (k : Fin (openedWidth ellP W hS))
    (hrender : render ([q, ellP, W, hS, n], s.val :: k.val :: description.code) =
      (maskedCircuit (W := W) (hS := hS) s description).code) :
    emitFormulaWord render (formulaRequest s description k) = formulaWord (cellFormula s description k) := by
  unfold emitFormulaWord
  rw [requestData_formulaRequest]
  dsimp only
  rw [hrender]
  let p : Request := ([q, ellP, W, hS, n], s.val :: k.val :: description.code)
  change unfoldCode (FormulaArity q ellP W hS n) (storageCap p)
    (maskedCircuit (W := W) (hS := hS) s description).code k.val = _
  rw [unfoldCode_eq_take]
  change (formulaWord (cellFormula s description k)).take (storageCap p) = _
  apply List.take_of_length_le
  exact (formulaWord_length_le _).trans (Nat.mul_le_mul_right _
    (cellFormula_size_le s description k))

end Obfuscation.OpenPower.FormulaPrinter

end
