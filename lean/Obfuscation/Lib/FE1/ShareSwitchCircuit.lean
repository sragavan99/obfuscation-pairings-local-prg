module

public import Obfuscation.Defs.FE1.ShareSwitch
import Obfuscation.Lib.CircuitSize
import CslibFrontier.Computability.Circuit.Pi

/-!
Outside Lean: `Cslib.Computability.Circuit.Basic` (`Circuit.wiring`, `Circuit.eval_wiring`),
`Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`, `Circuit.eval_append`),
`CslibFrontier.Computability.Circuit.Pi` (`Circuit.eval_pi`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv_symm_apply`),
and Mathlib's `Finset.sum_le_sum` and `Function.update_of_ne`.

Checks the size and evaluation of the fixed-advice terminal test in lem:share-switch.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits

private def insertBlock {n shares width : ℕ} (v : Fin shares)
    (advice : Fin shares → def_bits width) (wire : Fin width → Fin n) :
    def_circuit n (shares * width) :=
  Circuit.pi fun j =>
    let (u, b) := finProdFinEquiv.symm j
    if u = v then Circuit.wiring Boolean.signature (fun _ => wire b)
    else constBitCircuit n (advice u b)

private theorem eval_insertBlock {n shares width : ℕ} (v : Fin shares)
    (advice : Fin shares → def_bits width) (wire : Fin width → Fin n) (input : def_bits n) :
    evalCircuit (insertBlock v advice wire) input =
      BitString.blocksEquiv.symm (Function.update advice v (input ∘ wire)) := by
  funext j
  simp only [evalCircuit, insertBlock, Circuit.eval_pi, BitString.blocksEquiv_symm_apply]
  split
  · rename_i hv
    have hread : Function.update advice v (input ∘ wire) (finProdFinEquiv.symm j).1 =
        input ∘ wire := by rw [hv, Function.update_self]
    rw [Circuit.eval_wiring, hread]
    rfl
  · rename_i hv
    exact (eval_constBitCircuit _ _ 0).trans (congrFun (Function.update_of_ne hv _ _).symm _)

private theorem gateCost_insertBlock {n shares width : ℕ} (v : Fin shares)
    (advice : Fin shares → def_bits width) (wire : Fin width → Fin n) :
    circuitGateCost (insertBlock v advice wire) ≤ shares * width := by
  rw [insertBlock, circuitGateCost_pi]
  calc
    _ ≤ ∑ _ : Fin (shares * width), 1 :=
      Finset.sum_le_sum fun j _ => by dsimp; split <;> simp
    _ = _ := by simp

/-- Plug the preparing circuit into a terminal test with one live share. -/
def preparedShareTest {w out shares types grid : ℕ}
    (terminal : def_circuit (shareTerminalInputWidth w shares types grid) 1)
    (prepare : def_circuit (w + out) (types * (grid * grid))) (v : Fin shares)
    (indices : MatrixIndices shares w) (slots : MatrixSlots shares types grid) :
    def_circuit (w + out) 1 :=
  let columns := types * (grid * grid)
  let selectIndex := Circuit.wiring Boolean.signature (Fin.castAdd out : Fin w → Fin (w + out))
  let insertIndices := insertBlock v indices (Fin.castAdd columns)
  let insertColumns := insertBlock v (fun u => encodeSlotColumns (slots u)) (Fin.natAdd w)
  terminal.comp ((insertIndices.append insertColumns).comp (selectIndex.append prepare))

/-- Circuit size counts all challenge inputs and the constants of the fixed blocks. -/
theorem preparedShareTest_size {w out shares types grid seedSize : ℕ}
    (terminal : def_circuit (shareTerminalInputWidth w shares types grid) 1)
    (prepare : def_circuit (w + out) (types * (grid * grid))) (v : Fin shares)
    (indices : MatrixIndices shares w) (slots : MatrixSlots shares types grid)
    (hprepare : circuitSize prepare ≤ sharePreparationSize seedSize 1 w types grid out) :
    circuitSize (preparedShareTest terminal prepare v indices slots) ≤
      circuitSize terminal + sharePreparationSize seedSize 1 w types grid out := by
  rw [circuitSize_eq_ports_add_gateCost] at hprepare
  have hi := gateCost_insertBlock v indices (Fin.castAdd (types * (grid * grid)))
  have hs := gateCost_insertBlock v (fun u => encodeSlotColumns (slots u)) (Fin.natAdd w)
  simp only [preparedShareTest, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp,
    circuitGateCost_append, circuitGateCost_wiring]
  unfold shareTerminalInputWidth at *
  omega

/-- The prepared test reads the supplied index and the prepared columns at the chosen share. -/
theorem eval_preparedShareTest {w out shares types grid : ℕ}
    (terminal : def_circuit (shareTerminalInputWidth w shares types grid) 1)
    (prepare : def_circuit (w + out) (types * (grid * grid))) (v : Fin shares)
    (indices : MatrixIndices shares w) (slots : MatrixSlots shares types grid)
    (index : def_bits w) (challenge : def_bits out) (columns : SlotColumns types grid)
    (hprepare : evalCircuit prepare (bitsAppend index challenge) = encodeSlotColumns columns) :
    evalCircuit (preparedShareTest terminal prepare v indices slots) (bitsAppend index challenge) =
      evalCircuit terminal (encodeShareTerminalInput (Function.update indices v index)
        (Function.update slots v columns)) := by
  simp only [preparedShareTest, evalCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
  change evalCircuit terminal (bitsAppend
    (evalCircuit (insertBlock v indices (Fin.castAdd _))
      (bitsAppend (fun j => bitsAppend index challenge (Fin.castAdd out j))
        (evalCircuit prepare (bitsAppend index challenge))))
    (evalCircuit (insertBlock v (fun u => encodeSlotColumns (slots u)) (Fin.natAdd w))
      (bitsAppend (fun j => bitsAppend index challenge (Fin.castAdd out j))
        (evalCircuit prepare (bitsAppend index challenge))))) = _
  simp only [hprepare, eval_insertBlock]
  have hleft : (fun j => bitsAppend index challenge (Fin.castAdd out j)) = index := by
    funext j
    exact Fin.append_left index challenge j
  rw [hleft]
  have hindex : bitsAppend index (encodeSlotColumns columns) ∘ Fin.castAdd (types * (grid * grid)) =
      index := funext (Fin.append_left index (encodeSlotColumns columns))
  have hcolumns : bitsAppend index (encodeSlotColumns columns) ∘ Fin.natAdd w =
      encodeSlotColumns columns := funext (Fin.append_right index (encodeSlotColumns columns))
  rw [hindex, hcolumns]
  congr 3
  funext u
  by_cases hu : u = v
  · subst u; simp
  · simp [Function.update_of_ne hu]

end Obfuscation.FE1

end
