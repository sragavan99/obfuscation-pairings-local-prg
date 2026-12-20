module

public import Obfuscation.Lib.FE1.TerminalWeightedCoefficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time unary arithmetic, list
length and conditional composition; Mathlib's `finProdFinEquiv_apply_val`
and finite ordinal arithmetic.
Checks the live root basis width and exact root coefficients in both
the direct and recursive regimes, including extensions by zero.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalRootBasisData := TerminalLevelInput × Bool × ℕ × ℕ
abbrev TerminalRootBasisDataEncoding := encProd TerminalLevelInputEncoding
  (encProd encBool (encProd encUnary encUnary))

abbrev TerminalRootCell := ℕ × ℕ × ℕ
abbrev TerminalRootCellEncoding := encProd encUnary (encProd encUnary encUnary)

abbrev TerminalRootBasisInput := TerminalRootBasisData × TerminalRootCell × ℕ × ℕ
abbrev TerminalRootBasisInputEncoding := encProd TerminalRootBasisDataEncoding
  (encProd TerminalRootCellEncoding (encProd encUnary encUnary))

def terminalRootBasisWidth (data : TerminalRootBasisData) : ℕ :=
  max 3 (if data.2.1 then 1 else (terminalLevelFirstKeys data.1).length)

theorem terminalRootBasisWidth_polyTime :
    ComputableInPolyTime terminalRootBasisWidth TerminalRootBasisDataEncoding encUnary := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRootBasisDataEncoding)
  have raw := (ComputableInPolyTime.length_list TerminalKeyEncoding).comp (terminalLevelFirstKeys_polyTime.comp h.fst')
  exact ComputableInPolyTime.unary_max.comp
    ((ComputableInPolyTime.const 3).prod (h.snd'.fst'.ite' (ComputableInPolyTime.const 1) raw))

/-- The direct root uses its ordinal entry. The recursive root uses its named descent cell. -/
def terminalRootBasis (k : ℕ) (p : TerminalRootBasisInput) : ℤ :=
  let M := p.1.2.2.1
  let B := p.1.2.2.2
  let (root, row, col) := p.2.1
  let (i, j) := p.2.2
  if p.1.2.1 then
    if i = 0 ∧ j = root * M ^ 2 + row * M + col then 1 else 0
  else terminalLevelCoefficient k (p.1.1, (root, []), [0, col / B, row, col % B], i, j)

set_option maxHeartbeats 900000 in
theorem terminalRootBasis_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalRootBasis k) TerminalRootBasisInputEncoding encIntBin := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRootBasisInputEncoding)
  let size := h.fst'.snd'.snd'.fst'
  let width := h.fst'.snd'.snd'.snd'
  let root := h.snd'.fst'.fst'
  let row := h.snd'.fst'.snd'.fst'
  let col := h.snd'.fst'.snd'.snd'
  have square := ComputableInPolyTime.unary_mul' size size
  have rootOffset := ComputableInPolyTime.unary_mul' root square
  have rowOffset := ComputableInPolyTime.unary_mul' row size
  have ord := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' rootOffset rowOffset) col
  have isFirst := ComputableInPolyTime.decide_eq' h.snd'.snd'.fst' (ComputableInPolyTime.const (encOut := encUnary) 0)
  have isSecond := ComputableInPolyTime.decide_eq' h.snd'.snd'.snd' ord
  have direct := (ComputableInPolyTime.decide_and isFirst isSecond).ite'
    (ComputableInPolyTime.const (encOut := encIntBin) 1) (ComputableInPolyTime.const (encOut := encIntBin) 0)
  have code := ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_div' col width)
      (ComputableInPolyTime.cons' row (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_mod' col width)
        (ComputableInPolyTime.const []))))
  have address := root.prod (ComputableInPolyTime.const (encOut := encList (encList encUnary)) [])
  have recursive := (terminalLevelCoefficient_polyTime k).comp
    (h.fst'.fst'.prod (address.prod (code.prod h.snd'.snd')))
  refine (h.fst'.snd'.fst'.ite' direct recursive).of_enc_eq fun _ => ?_
  simp only [terminalRootBasis, Function.comp_apply, decide_eq_true_eq, pow_two]

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

def terminalRootBasisData : TerminalRootBasisData :=
  (terminalLevelInput D.schedule D.addresses D.forestShapes 0, D.direct, M, D.schedule.B M (firstRound D.roundsPos))

theorem terminalRootBasisWidth_eq :
    terminalRootBasisWidth D.terminalRootBasisData = max 3 (D.rawFirstCount 0) := by
  unfold terminalRootBasisWidth terminalRootBasisData DescentPlan.rawFirstCount
  cases hd : D.direct
  · simp only [Bool.false_eq_true, ite_false, terminalLevelFirstKeys_eq, List.length_map, levelLayout,
      RealisationLayout.firstCount]
  · simp only [ite_true]

private theorem terminalRootOrdinal_lt (root : Fin roots) (cell : Fin M × Fin M) :
    root.val * M ^ 2 + cell.1.val * M + cell.2.val < roots * M ^ 2 := by
  let nested : Fin (roots * (M * M)) := finProdFinEquiv (root, finProdFinEquiv cell)
  have h : nested.val = root.val * M ^ 2 + cell.1.val * M + cell.2.val := by
    simp only [nested, finProdFinEquiv_apply_val, pow_two]
    ac_rfl
  simpa only [h, pow_two] using nested.isLt

set_option maxHeartbeats 900000 in
theorem terminalRootBasis_eq {u v : ℕ} (root : Fin roots) (cell : Fin M × Fin M)
    (i : Fin u) (j : Fin v) :
    terminalRootBasis k (D.terminalRootBasisData, (root.val, cell.1.val, cell.2.val), i.val, j.val) =
      selectorExtendCoefficient (D.rootCoefficients root cell) i j := by
  let B := D.schedule.B M (firstRound D.roundsPos)
  let code := [0, cell.2.val / B, cell.1.val, cell.2.val % B]
  let address : ForestAddress roots pBits := ⟨root, []⟩
  cases hd : D.direct with
  | false =>
    obtain ⟨hWell, hClosed⟩ := D.terminalLayoutFacts hd 0
    have hFirst : D.rawFirstCount 0 = (D.levelLayout 0).firstCount m := by simp [rawFirstCount, hd]
    have hSecond : D.rawSecondCount 0 = (D.levelLayout 0).secondCount D.schedule (D.levelAddresses 0) := by
      simp [rawSecondCount, hd]
    let mat := descentLevelCoefficient D.schedule D.addresses D.forestShapes 0 address code
    have hNative : D.rootCoefficients root cell = (fun l r => mat (Fin.cast hFirst l) (Fin.cast hSecond r)) := by
      unfold DescentPlan.rootCoefficients
      exact dite_eq_right (show ¬D.direct = true by simp [hd])
    rw [hNative]
    simp only [terminalRootBasis, terminalRootBasisData, hd, Bool.false_eq_true, ite_false]
    change terminalLevelCoefficient k
      (terminalLevelInput D.schedule D.addresses D.forestShapes 0, terminalRawAddress address, code, i.val, j.val) = _
    rw [terminalLevelCoefficient_eq D.schedule D.addresses D.forestShapes 0 hWell hClosed address code i j]
    unfold selectorExtendCoefficient
    split
    · rename_i h
      have hh : i.val < D.rawFirstCount 0 ∧ j.val < D.rawSecondCount 0 := by
        rw [hFirst, hSecond]
        exact h
      rw [dite_eq_left hh]
      rfl
    · rename_i h
      have hh : ¬(i.val < D.rawFirstCount 0 ∧ j.val < D.rawSecondCount 0) := by
        rw [hFirst, hSecond]
        exact h
      rw [dite_eq_right hh]
  | true =>
    let ordinal := root.val * M ^ 2 + cell.1.val * M + cell.2.val
    have hNative : D.rootCoefficients root cell = (fun l r => if l.val = 0 ∧ r.val = ordinal then 1 else 0) := by
      unfold DescentPlan.rootCoefficients
      exact dite_eq_left hd
    have hFirst : D.rawFirstCount 0 = 1 := by simp [rawFirstCount, hd]
    have hSecond : D.rawSecondCount 0 = roots * M ^ 2 := by simp [rawSecondCount, hd]
    rw [hNative]
    simp only [terminalRootBasis, terminalRootBasisData, hd, ite_true]
    unfold selectorExtendCoefficient
    by_cases inside : i.val < D.rawFirstCount 0 ∧ j.val < D.rawSecondCount 0
    · rw [dite_eq_left inside]
    · rw [dite_eq_right inside]
      have noMatch : ¬(i.val = 0 ∧ j.val = ordinal) := by
        rintro ⟨hi, hj⟩
        apply inside
        rw [hFirst, hSecond, hi, hj]
        exact ⟨by omega, terminalRootOrdinal_lt root cell⟩
      exact ite_eq_right noMatch

end DescentPlan

end Obfuscation.FE1

end
