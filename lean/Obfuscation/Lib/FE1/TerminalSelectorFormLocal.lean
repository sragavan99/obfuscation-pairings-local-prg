module

public import Obfuscation.Lib.FE1.TerminalSelectorFormCorrection
public import Obfuscation.Lib.FE1.TerminalSelectorFormWeighted
public import Obfuscation.Lib.FE1.OrderSelectorColumn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time branching and lookup,
and Mathlib's `Fin.sum_univ_two`. Checks one live selector form against
the corresponding frozen node, including both appended basis lists.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalLocalSelector := TerminalMemberInput × TerminalFormDimensions × ℕ × ℕ × ℕ
abbrev TerminalLocalSelectorEncoding := encProd TerminalMemberInputEncoding
  (encProd TerminalFormDimensionsEncoding (encProd encUnary (encProd encUnary encUnary)))

abbrev TerminalLocalFormInput := TerminalLevelInput × TerminalLocalSelector × ℕ × ℕ × ℕ × ℕ
abbrev TerminalLocalFormInputEncoding := encProd TerminalLevelInputEncoding
  (encProd TerminalLocalSelectorEncoding (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))

def terminalFormReadSlot (slots : List TerminalFormSlot) (start i : ℕ) : TerminalFormSlot :=
  if i < start then [] else slots.getD (i - start) []

theorem terminalFormReadSlot_polyTime {A : Type} {enc : A ↪ List Bool}
    {slots : A → List TerminalFormSlot} {start i : A → ℕ}
    (hSlots : ComputableInPolyTime slots enc TerminalFormSlotsEncoding)
    (hStart : ComputableInPolyTime start enc encUnary) (hIndex : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun p => terminalFormReadSlot (slots p) (start p) (i p)) enc TerminalFormSlotEncoding :=
  ite_decide (unary_lt' hIndex hStart) (const []) (listGetDWithInput hSlots (unary_sub' hIndex hStart) [])

def terminalLocalForm (k : ℕ) (p : TerminalLocalFormInput) : ℤ :=
  let node := p.2.1
  let dims := node.2.1
  let (q, n, i, j) := p.2.2
  let slot := (terminalFormOutputSlots dims).getD (q - node.2.2.2.2) []
  let left := terminalFormReadSlot (terminalFormSlots true dims) node.2.2.1 i
  let right := terminalFormReadSlot (terminalFormSlots false dims) node.2.2.2.1 j
  let query : TerminalFormWeightedInput := ((p.1, node.1), dims, slot, n, i, j)
  terminalFormWeighted k 0 query + terminalFormWeighted k 1 query +
    terminalFormCorrection ((dims.2.1, dims.2.2.2), slot, left, right)

theorem terminalLocalForm_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLocalForm k) TerminalLocalFormInputEncoding encIntBin := by
  let h := id' (encIn := TerminalLocalFormInputEncoding)
  let node := h.snd'.fst'
  let dims := node.snd'.fst'
  let coord := h.snd'.snd'
  let i := coord.snd'.snd'.fst'
  let j := coord.snd'.snd'.snd'
  let left := terminalFormReadSlot_polyTime ((terminalFormSlots_polyTime true).comp dims) node.snd'.snd'.fst' i
  let right := terminalFormReadSlot_polyTime ((terminalFormSlots_polyTime false).comp dims) node.snd'.snd'.snd'.fst' j
  let slot := listGetDWithInput (terminalFormOutputSlots_polyTime.comp dims)
    (unary_sub' coord.fst' node.snd'.snd'.snd'.snd') []
  let query := (h.fst'.prod node.fst').prod (dims.prod (slot.prod coord.snd'))
  let corr := terminalFormCorrection_polyTime.comp
    ((dims.snd'.fst'.prod dims.snd'.snd'.snd').prod (slot.prod (left.prod right)))
  exact intBin_add' (intBin_add' ((terminalFormWeighted_polyTime k 0).comp query)
    ((terminalFormWeighted_polyTime k 1).comp query)) corr

private theorem terminalFormReadSlot_eq {A : Type} {u : ℕ} (f : A → TerminalFormSlot) (slots : List A)
    (start : ℕ) (i : Fin u) :
    terminalFormReadSlot (slots.map f) start i.val = ((selectorSegmentSlots start slots i).map f).getD [] := by
  unfold terminalFormReadSlot selectorSegmentSlots
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem selectorSegmentSlots_map {A B : Type} {u : ℕ} (f : A → B) (slots : List A)
    (start : ℕ) (i : Fin u) :
    selectorSegmentSlots start (slots.map f) i = (selectorSegmentSlots start slots i).map f := by
  unfold selectorSegmentSlots
  split
  · rfl
  · rw [List.getElem?_map]

private theorem selectorCorrection_map {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    [DecidableEq G] [DecidableEq M] [DecidableEq G'] [DecidableEq M'] (g : G ≃ G') (m : M ≃ M')
    (slot : SelectorOutputSlot F κ r G M) (x : SelectorLeftSlot F κ r G M)
    (y : SelectorRightSlot F κ r G M) :
    selectorCorrection (selectorMapOutput g m slot) (selectorMapLeft g m x) (selectorMapRight g m y) =
      selectorCorrection slot x y := by
  rcases slot with ⟨pair, guess, bit, out⟩
  cases x <;> cases y <;>
    simp [selectorCorrection, selectorMapLeft, selectorMapRight, selectorMapOutput, Prod.ext_iff]

set_option maxHeartbeats 1200000 in
theorem DescentPlan.terminalLocalForm_eq {k M m roots n u v : ℕ} (D : DescentPlan k M m roots n)
    (F : def_pairing) (κ old q : ℕ) (sel : D.SelectionNode) (hSel : sel ∈ D.selectionNodes old)
    (offsets : Offsets)
    (slot : SelectorOutputSlot F κ (D.schedule.r M sel.2) (Fin (D.grids sel).length) (Fin (D.matchings sel).length))
    (hSlot : let node := D.nodeInstructions old sel offsets
      (node.outputOrder F κ)[q - node.columnStart]? = some slot)
    (i : Fin u) (j : Fin v) :
    let node := D.nodeInstructions old sel offsets
    let sh := D.nodeAt sel
    let slot' := selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot
    terminalLocalForm k (terminalLevelInput D.schedule D.addresses D.forestShapes (old + 1),
      ((terminalLevelInput D.schedule D.addresses D.forestShapes old, terminalRawNode sh, sel.1.val),
       terminalFormDimensions F κ node, node.firstStart, node.secondStart, node.columnStart), q, n, i.val, j.val) =
      D.selectionNodeForm F κ (old + 1) node.firstStart node.secondStart sel slot' (i, j) := by
  intro node sh slot'
  let left := selectorSegmentSlots node.firstStart (node.leftOrder F κ) i
  let right := selectorSegmentSlots node.secondStart (node.rightOrder F κ) j
  let geomLeft := selectorSegmentSlots node.firstStart
    (selectorLeftOrder F κ (D.schedule.r M sel.2) (D.grids sel) (D.matchings sel)) i
  let geomRight := selectorSegmentSlots node.secondStart
    (selectorRightOrder F κ (D.schedule.r M sel.2) (D.grids sel) (D.matchings sel)) j
  have hRawSlot : (terminalFormOutputSlots (terminalFormDimensions F κ node)).getD (q - node.columnStart) [] =
      terminalOutputSlotRaw slot := by
    rw [terminalFormOutputSlots_eq, List.getD_eq_getElem?_getD, List.getElem?_map, hSlot]
    rfl
  have hLeft : geomLeft = left.map (selectorMapLeft (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)) := by
    let castSlot := selectorMapLeft (F := F) (κ := κ) (r := D.schedule.r M sel.2)
      (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)
    exact (congrArg (fun xs => selectorSegmentSlots node.firstStart xs i)
      (D.selectorLeftOrder_map_node F κ old sel offsets)).symm.trans
      (selectorSegmentSlots_map castSlot (node.leftOrder F κ) node.firstStart i)
  have hRight : geomRight = right.map (selectorMapRight (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)) := by
    let castSlot := selectorMapRight (F := F) (κ := κ) (r := D.schedule.r M sel.2)
      (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)
    exact (congrArg (fun xs => selectorSegmentSlots node.secondStart xs j)
      (D.selectorRightOrder_map_node F κ old sel offsets)).symm.trans
      (selectorSegmentSlots_map castSlot (node.rightOrder F κ) node.secondStart j)
  unfold terminalLocalForm
  dsimp only
  rw [hRawSlot, terminalFormLeftSlots_eq, terminalFormRightSlots_eq, terminalFormReadSlot_eq, terminalFormReadSlot_eq]
  let p : TerminalFormWeightedInput := ((terminalLevelInput D.schedule D.addresses D.forestShapes (old + 1),
    terminalLevelInput D.schedule D.addresses D.forestShapes old, terminalRawNode sh, sel.1.val),
    terminalFormDimensions F κ node, terminalOutputSlotRaw slot, n, i.val, j.val)
  let child := fun s : Fin 2 => selectorWeightedCoefficient F κ D.schedule sel.2 (D.nodeAddresses sel) sh.shape
    sh.address (D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible sel.2)
    (fun address code => selectorExtendCoefficient (descentLevelCoefficient D.schedule D.addresses D.forestShapes
      (old + 1) address code)) slot' s i j
  change terminalFormWeighted k (0 : Fin 2).val p + terminalFormWeighted k (1 : Fin 2).val p +
      terminalFormCorrection ((digitBase (D.schedule.r M sel.2), SelectorPayWidth F κ), terminalOutputSlotRaw slot,
        (left.map terminalLeftSlotRaw).getD [], (right.map terminalRightSlotRaw).getD []) =
      (∑ s : Fin 2, child s) + (geomLeft.bind (fun x => geomRight.map (selectorCorrection slot' x))).getD 0
  have hWeighted (s : Fin 2) : terminalFormWeighted k s.val p = child s :=
    D.terminalFormWeighted_eq F κ old sel hSel offsets slot s i j
  have hCorrection := terminalFormCorrection_eq slot left right
  rw [hWeighted, hWeighted, Fin.sum_univ_two]
  erw [hCorrection, hLeft, hRight]
  congr 1
  cases left with
  | none => rfl
  | some l =>
    cases right with
    | none => rfl
    | some r => exact (selectorCorrection_map (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot l r).symm

end Obfuscation.FE1

end
