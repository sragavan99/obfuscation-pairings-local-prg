module

public import Obfuscation.Lib.FE1.TerminalLiveSweep
public import Obfuscation.Lib.FE1.TerminalPackedReadoutReserve
import CslibFrontier.Foundations.Data.BitString.Block

/-!
Checks the final readout circuit for the completed live level sweep. On
success it emits the serialized native view, and on failure it emits zeros.
Outside Lean: cslib-frontier's `BitString.ofFn_blocksEquiv_symm` and
`BitString.ofFn_ofList_eq_take`; Mathlib's `List.ofFn_congr` and Lean's
finite append and list prefix equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling PublicWorkNetwork

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem list_take_padded {L : List Bool} {w : ℕ} (fits : L.length ≤ w) :
    (List.ofFn (BitString.ofList w L)).take L.length = L := by
  rw [BitString.ofFn_ofList_eq_take, List.take_take, Nat.min_eq_left fits]
  exact List.take_left

theorem terminalPadWord_eq_ofList {w m : ℕ} (word : def_bits w) :
    terminalPadWord (m := m) word = BitString.ofList m (List.ofFn word) := by
  funext i
  by_cases h : i.val < w <;>
    simp [terminalPadWord, BitString.ofList, List.getD_eq_getElem?_getD, h]

private theorem list_take_terminalPadWord {w m : ℕ} (fits : w ≤ m) (word : def_bits w) :
    (List.ofFn (terminalPadWord (m := m) word)).take w = List.ofFn word := by
  simpa only [terminalPadWord_eq_ofList, List.length_ofFn] using
    (list_take_padded (L := List.ofFn word) (w := m) (by simpa only [List.length_ofFn] using fits))

private theorem terminalWordList_flag {n : ℕ} (ok : Bool) (xs : def_bits n) :
    List.ofFn (bitsAppend (fun _ : Fin 1 => ok) xs) = ok :: List.ofFn xs := by
  rw [bitsAppend, List.ofFn_fin_append, List.ofFn_succ, List.ofFn_zero]
  rfl

namespace TerminalSweepComputes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Connect the sweep and the circuit for the exact packed view. -/
theorem readout {α : Type} {n w iw v stateCost insCost matCost wireCost readCost : ℕ}
    {S : α → SetupPlan C I o} {src : α → def_bits n} {state : (x : α) → (S x).suffixState}
    (sweep : TerminalSweepComputes (w := w) S src state stateCost)
    (correct : ∀ x, (S x).plan.InstructionsCorrect)
    (insFits : ∀ x, (S x).plan.instructions.word.length ≤ iw)
    (wordFits : ∀ x t, quadViewLength C.pairing (C.groupIndex I)
      ((S x).plan.firstWidth t) ((S x).plan.secondWidth t) ((S x).plan.columns t) ≤ w)
    (mat : α → MatrixBWord C I)
    (instructions : QuadComputes src (fun x => BitString.ofList iw (S x).plan.instructions.word) insCost)
    (wirings : QuadComputes src (fun x => BitString.blocksEquiv.symm (S x).wirings) wireCost)
    (matrix : QuadComputes src mat matCost)
    (advice : TerminalReadoutAdvice) (hAdvice : ∀ x, terminalReadoutAdviceFor (S x) iw w = advice)
    (D : def_circuit (terminalReadoutInputWidth C I iw w) v) (hD : D.size ≤ readCost)
    (hEval : ∀ raw, evalCircuit D raw =
      BitString.ofList v (terminalPackedReadout C (advice, List.ofFn raw))) :
    QuadComputes src (fun x => (S x).packOrderView (n := v) (mat x) (state x))
      (stateCost + (insCost + (wireCost + (matCost + C.levels * stateCost))) + readCost) := by
  let packedLevels x := BitString.blocksEquiv.symm fun t => sweep.word t x
  have packLevels : QuadComputes src packedLevels (C.levels * stateCost) := by
    have h := QuadComputes.family_uniform sweep.word finProdFinEquiv.symm sweep.word_computes
    have hh := h.eq_output (f' := packedLevels) (fun x => by
      funext j
      simp only [packedLevels, BitString.blocksEquiv_symm_apply])
    simpa only [Fintype.card_fin] using hh
  let raw x := bitsAppend (fun _ : Fin 1 => sweep.success x)
    (bitsAppend (BitString.ofList iw (S x).plan.instructions.word)
      (bitsAppend (BitString.blocksEquiv.symm (S x).wirings) (bitsAppend (mat x) (packedLevels x))))
  have hRaw := sweep.success_computes.append
    (instructions.append (wirings.append (matrix.append packLevels)))
  have hWidth : terminalReadoutInputWidth C I iw w =
      1 + (iw + (C.shares I * C.wiringWidth I +
        (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) + C.levels * w))) := by
    simp only [terminalReadoutInputWidth, Nat.add_assoc]
  refine (hRaw.select (Fin.cast hWidth)).via_bounded D hD ?_
  intro x
  rw [hEval]
  have hList : List.ofFn (fun i : Fin (terminalReadoutInputWidth C I iw w) => raw x (Fin.cast hWidth i)) =
      List.ofFn (raw x) := (List.ofFn_congr hWidth.symm _).symm
  change BitString.ofList v (terminalPackedReadout C (advice,
    List.ofFn (fun i => raw x (Fin.cast hWidth i)))) = _
  rw [hList, show List.ofFn (raw x) = sweep.success x ::
      (List.ofFn (BitString.ofList iw (S x).plan.instructions.word) ++
        ((List.ofFn (List.ofFn ∘ (S x).wirings)).flatten ++
          (List.ofFn (mat x) ++ (List.ofFn fun j => List.ofFn (sweep.word j x)).flatten))) by
    unfold raw
    rw [terminalWordList_flag]
    simp only [bitsAppend, List.ofFn_fin_append, packedLevels, BitString.ofFn_blocksEquiv_symm]
    rfl]
  cases hs : state x with
  | none =>
    have flag : sweep.success x = false := by rw [sweep.success_eq, hs]; rfl
    rw [flag]
    rfl
  | some native =>
    let ins := (S x).plan.instructions.word
    let pad := (List.ofFn (BitString.ofList iw ins)).drop ins.length
    have hPrefix : ins ++ pad = List.ofFn (BitString.ofList iw ins) := by
      calc
        _ = (List.ofFn (BitString.ofList iw ins)).take ins.length ++ pad :=
          congrArg (· ++ pad) (list_take_padded (insFits x)).symm
        _ = _ := List.take_append_drop _ _
    have hIns : ins.length + pad.length = iw := by
      rw [← List.length_append, hPrefix, List.length_ofFn]
    have hTakes (t : Fin C.levels) :
        (List.ofFn (sweep.word t x)).take (List.ofFn (native t)).length = List.ofFn (native t) := by
      rw [sweep.word_eq x native hs t, List.length_ofFn]
      exact list_take_terminalPadWord (wordFits x t) (native t)
    have flag : sweep.success x = true := by rw [sweep.success_eq, hs]; rfl
    rw [flag, ← hPrefix, ← hAdvice x, ← hIns]
    rw [terminalPackedReadout_eq (S x) (correct x) (mat x) native pad w
      (fun j => List.ofFn (sweep.word j x)) (fun _ => List.length_ofFn) hTakes]
    rfl

end TerminalSweepComputes

end Obfuscation.FE1

end
