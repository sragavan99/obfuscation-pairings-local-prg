module

public import Obfuscation.Lib.FE1.TerminalSelectorFormSlots
public import Obfuscation.Lib.FE1.TerminalWeightedCoefficient
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time unary arithmetic and list
lookup, and Mathlib's finite product ordinal laws. Checks the inherited
signed coefficient terms at the live selector's parent, grid and matching.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalFormWeightedInput := (TerminalLevelInput × TerminalMemberInput) ×
  TerminalFormDimensions × TerminalFormSlot × ℕ × ℕ × ℕ
abbrev TerminalFormWeightedInputEncoding := encProd (encProd TerminalLevelInputEncoding TerminalMemberInputEncoding)
  (encProd TerminalFormDimensionsEncoding (encProd TerminalFormSlotEncoding (encProd encUnary (encProd encUnary encUnary))))

def terminalFormInvocation (digit payload : ℕ) (slot : TerminalFormSlot) (inner : ℕ) : ℕ :=
  (slot.getD 2 0 * digit + slot.getD 3 0) * (payload * 4) + slot.getD 4 0 * 4 + slot.getD 5 0 * 2 + inner

abbrev TerminalFormInvocationInput := (ℕ × ℕ) × TerminalFormSlot × ℕ
abbrev TerminalFormInvocationInputEncoding := encProd (encProd encUnary encUnary) (encProd TerminalFormSlotEncoding encUnary)

theorem terminalFormInvocation_polyTime :
    ComputableInPolyTime (fun x : TerminalFormInvocationInput => terminalFormInvocation x.1.1 x.1.2 x.2.1 x.2.2)
      TerminalFormInvocationInputEncoding encUnary := by
  let h := id' (encIn := TerminalFormInvocationInputEncoding)
  let q (n : ℕ) := listGetDWithInput h.snd'.fst' (const n) 0
  let digits := unary_add' (unary_mul' (q 2) h.fst'.fst') (q 3)
  let payload := unary_mul' h.fst'.snd' (const 4)
  exact unary_add' (unary_add' (unary_add' (unary_mul' digits payload) (unary_mul' (q 4) (const 4)))
    (unary_mul' (q 5) (const 2))) h.snd'.snd'

private theorem terminalFormInvocation_eq {F : def_pairing} {κ r g c : ℕ}
    (s : SelectorOutputSlot F κ r (Fin g) (Fin c)) (inner : Fin 2) :
    terminalFormInvocation (digitBase r) (SelectorPayloadLength F κ) (terminalOutputSlotRaw s) inner.val =
      (selectorInvocationEquiv F κ r (s.2.1, s.2.2.1, s.2.2.2, inner)).val := by
  rcases s with ⟨pair, guess, bit, out⟩
  change (guess.1.val * digitBase r + guess.2.val) * (SelectorPayloadLength F κ * 4) +
      bit.val * 4 + out.val * 2 + inner.val = _
  simp only [selectorInvocationEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_fst, Prod.map_snd, finProdFinEquiv_apply_val]
  rw [show (finProdFinEquiv (m := 2) (n := 2) (out, inner)).val = inner.val + 2 * out.val from finProdFinEquiv_apply_val _]
  ring

def terminalFormWeightedTargets (p : TerminalMemberInput × TerminalFormSlot) : List TileCellCode :=
  let parent := terminalLiveSecondKeyInput p.1
  let B := parent.1.2.2.2.1
  let next := (p.1.1.2.1.1.getD (p.1.2.1.2.1 + 1) (0, 0)).1
  let pairs := terminalSelectorPairs p.1
  let grid := pairs.1.getD (p.2.getD 0 0) ((0, 0), (0, 0, []))
  let matching := pairs.2.getD (p.2.getD 1 0) []
  terminalWeightedTargets ((B, next), parent.2, grid, matching)

abbrev TerminalFormWeightedTargetsInputEncoding := encProd TerminalMemberInputEncoding TerminalFormSlotEncoding

theorem terminalFormWeightedTargets_polyTime :
    ComputableInPolyTime terminalFormWeightedTargets TerminalFormWeightedTargetsInputEncoding
      (encList TileCellCodeEncoding) := by
  let h := id' (encIn := TerminalFormWeightedTargetsInputEncoding)
  let parent := terminalLiveSecondKeyInput_polyTime.comp h.fst'
  let next := (listGetDWithInput h.fst'.fst'.snd'.fst'.fst'
    (unary_add' h.fst'.snd'.fst'.snd'.fst' (const 1)) (0, 0)).fst'
  let pairs := terminalSelectorPairs_polyTime.comp h.fst'
  let grid := listGetDWithInput pairs.fst' (listGetDWithInput h.snd' (const 0) 0) ((0, 0), (0, 0, []))
  let matching := listGetDWithInput pairs.snd' (listGetDWithInput h.snd' (const 1) 0) []
  exact terminalWeightedTargets_polyTime.comp
    ((parent.fst'.snd'.snd'.snd'.fst'.prod next).prod (parent.snd'.prod (grid.prod matching)))

def terminalFormWeighted (k inner : ℕ) (p : TerminalFormWeightedInput) : ℤ :=
  terminalWeightedSum k (terminalWeightedTerms ((p.1.1, p.1.2.2.1.1),
    (terminalFormInvocation p.2.1.2.1 p.2.1.2.2.1 p.2.2.1 inner, p.2.2.2.1),
    terminalFormWeightedTargets (p.1.2, p.2.2.1), p.2.2.2.2))

theorem terminalFormWeighted_polyTime (k inner : ℕ) :
    ComputableInPolyTime (terminalFormWeighted k inner) TerminalFormWeightedInputEncoding encIntBin := by
  let h := id' (encIn := TerminalFormWeightedInputEncoding)
  let out := h.snd'.snd'.fst'
  let dims := h.snd'.fst'.snd'
  let invocation := terminalFormInvocation_polyTime.comp
    ((dims.fst'.prod dims.snd'.fst').prod (out.prod (const inner)))
  let targets := terminalFormWeightedTargets_polyTime.comp (h.fst'.snd'.prod out)
  exact (terminalWeightedCoefficient_polyTime k).comp
    ((h.fst'.fst'.prod h.fst'.snd'.snd'.fst'.fst').prod
      ((invocation.prod h.snd'.snd'.snd'.fst').prod (targets.prod h.snd'.snd'.snd'.snd')))

namespace DescentPlan

variable {k M m roots n : ℕ} (D : DescentPlan k M m roots n)

private theorem terminalFormWeightedTargets_eq (F : def_pairing) (κ old : ℕ)
    (sel : D.SelectionNode) (hSel : sel ∈ D.selectionNodes old)
    (slot : SelectorOutputSlot F κ (D.schedule.r M sel.2) (Fin (D.grids sel).length) (Fin (D.matchings sel).length)) :
    let sh := D.nodeAt sel
    let slot' := selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot
    terminalFormWeightedTargets ((terminalLevelInput D.schedule D.addresses D.forestShapes old, terminalRawNode sh, sel.1.val),
      terminalOutputSlotRaw slot) =
      terminalWeightedTargets ((D.schedule.B M sel.2.round, D.schedule.B M sel.2.next),
        publicHistories sh.shape (D.nodeAddresses sel sel.2.round), publicGrid slot'.1.1, describeGridCells slot'.1.2.val) := by
  intro sh slot'
  let oldData := terminalLevelInput D.schedule D.addresses D.forestShapes old
  let node := terminalRawNode sh
  have hRound := (D.selectionNode_data hSel).2.1
  have hStep : sh.round.val + 1 < k := by rw [hRound]; exact sel.2.next.isLt
  have hAs : RealisationLayout.asStep sh.round hStep = sel.2 := by
    apply Fin.ext
    exact congrArg (fun q : Fin k => q.val) hRound
  have hPairs := terminalSelectorPairs_eq D old sh sel.1.val hStep
  dsimp only at hPairs
  rw [hAs] at hPairs
  have hParam : terminalMemberParameters (oldData, node, sel.1.val) = (D.schedule.B M sel.2.round, D.schedule.r M sel.2) := by
    change (terminalRecipeRoundTable (M := M) D.schedule).getD sh.round.val (0, 0) = _
    unfold terminalRecipeRoundTable
    rw [List.getD_ofFn _ sh.round _, dite_eq_left hStep, hAs, hRound]
  have hNext : ((terminalRecipeRoundTable (M := M) D.schedule).getD (sh.round.val + 1) (0, 0)).1 =
      D.schedule.B M sel.2.next := by
    rw [hRound]
    change ((terminalRecipeRoundTable (M := M) D.schedule).getD sel.2.next.val (0, 0)).1 = _
    unfold terminalRecipeRoundTable
    rw [List.getD_ofFn _ sel.2.next _]
  have hAddr : terminalNodeAddresses (terminalAddressTable D.addresses, node) =
      terminalAddressList (D.nodeAddresses sel sel.2.round) := by
    change ((terminalAddressTable D.addresses).getD sh.address.root.val []).getD sh.round.val [] = _
    rw [show (terminalAddressTable D.addresses).getD sh.address.root.val [] =
      List.ofFn (fun q => terminalAddressList (D.addresses sh.address.root q)) from List.getD_ofFn _ sh.address.root _,
      List.getD_ofFn, hRound]
    rfl
  unfold terminalFormWeightedTargets
  change terminalWeightedTargets (((terminalMemberParameters (oldData, node, sel.1.val)).1,
    ((terminalRecipeRoundTable (M := M) D.schedule).getD (sh.round.val + 1) (0, 0)).1),
    terminalRawHistories (terminalNodeAddresses (terminalAddressTable D.addresses, node)) sh.shape.code,
    (terminalSelectorPairs (oldData, node, sel.1.val)).1.getD slot.1.1.val ((0, 0), (0, 0, [])),
    (terminalSelectorPairs (oldData, node, sel.1.val)).2.getD slot.1.2.val []) = _
  rw [hParam, hNext, hAddr, terminalRawHistories_eq]
  change terminalWeightedTargets ((D.schedule.B M sel.2.round, D.schedule.B M sel.2.next),
    publicHistories sh.shape (D.nodeAddresses sel sel.2.round),
    (terminalSelectorPairs (terminalLevelInput D.schedule D.addresses D.forestShapes old, terminalRawNode sh, sel.1.val)).1.getD
      slot.1.1.val ((0, 0), (0, 0, [])),
    (terminalSelectorPairs (terminalLevelInput D.schedule D.addresses D.forestShapes old, terminalRawNode sh, sel.1.val)).2.getD
      slot.1.2.val []) = _
  rw [hPairs]
  have hg : ((D.grids sel).map publicGrid).getD slot.1.1.val ((0, 0), (0, 0, [])) = publicGrid slot'.1.1 := by
    have hi : slot.1.1.val < ((D.grids sel).map publicGrid).length := by rw [List.length_map]; exact slot.1.1.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
    rfl
  have hm : ((D.matchings sel).map (fun c => describeGridCells c.val)).getD slot.1.2.val [] =
      describeGridCells slot'.1.2.val := by
    have hi : slot.1.2.val < ((D.matchings sel).map (fun c => describeGridCells c.val)).length := by
      rw [List.length_map]; exact slot.1.2.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
    rfl
  exact congrArg₂ (fun g m => terminalWeightedTargets ((D.schedule.B M sel.2.round, D.schedule.B M sel.2.next),
    publicHistories sh.shape (D.nodeAddresses sel sel.2.round), g, m)) hg hm

set_option maxHeartbeats 950000 in
theorem terminalFormWeighted_eq (F : def_pairing) (κ old : ℕ) {u v : ℕ}
    (sel : D.SelectionNode) (hSel : sel ∈ D.selectionNodes old) (offsets : Offsets)
    (slot : SelectorOutputSlot F κ (D.schedule.r M sel.2) (Fin (D.grids sel).length) (Fin (D.matchings sel).length))
    (inner : Fin 2) (i : Fin u) (j : Fin v) :
    let node := D.nodeInstructions old sel offsets
    let sh := D.nodeAt sel
    let slot' := selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot
    terminalFormWeighted k inner.val ((terminalLevelInput D.schedule D.addresses D.forestShapes (old + 1),
      terminalLevelInput D.schedule D.addresses D.forestShapes old, terminalRawNode sh, sel.1.val),
      terminalFormDimensions F κ node, terminalOutputSlotRaw slot, n, i.val, j.val) =
      selectorWeightedCoefficient F κ D.schedule sel.2 (D.nodeAddresses sel) sh.shape sh.address
        (D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible sel.2)
        (fun address code => selectorExtendCoefficient (descentLevelCoefficient D.schedule D.addresses D.forestShapes
          (old + 1) address code)) slot' inner i j := by
  intro node sh slot'
  have hLevel : sh.address.level = old := (D.selectionNode_data hSel).1
  have hd := Bool.eq_false_iff.mpr (D.selectionNode_direct_false hSel)
  obtain ⟨well, closed⟩ := D.terminalLayoutFacts hd (sh.address.level + 1)
  have hCoeff := terminalWeightedCoefficient_eq D.schedule D.addresses D.forestShapes sel.2 sh.address sh.shape
    (D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible sel.2) well closed slot' inner i j
  unfold terminalFormWeighted
  dsimp only
  rw [D.terminalFormWeightedTargets_eq F κ old sel hSel slot]
  change terminalWeightedSum k (terminalWeightedTerms ((terminalLevelInput D.schedule D.addresses D.forestShapes
    (old + 1), terminalRawAddress sh.address), (terminalFormInvocation (digitBase (D.schedule.r M sel.2))
    (SelectorPayloadLength F κ) (terminalOutputSlotRaw slot) inner.val, n), _, i.val, j.val)) = _
  rw [terminalFormInvocation_eq]
  dsimp only at hCoeff
  rw [hLevel] at hCoeff
  exact hCoeff

end DescentPlan

end Obfuscation.FE1

end
