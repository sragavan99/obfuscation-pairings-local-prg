module

public import Obfuscation.Lib.FE1.OrderSelectionLayout
public import Obfuscation.Statements.def_instruction_list

/-!
Outside Lean: Lean's `List.map_flatMap`, `List.flatMap_map`,
`List.map_get_finRange`, and the list and option lookup laws.

Checks the common selector-slot order of the native lists and the public
coefficient columns used in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

@[expose] def selectorMapLeft {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    (g : G → G') (m : M → M') : SelectorLeftSlot F κ r G M → SelectorLeftSlot F κ r G' M'
  | .one => .one
  | .matrix pair guess bit out inner sh => .matrix (g pair.1, m pair.2) guess bit out inner sh
  | .payload pair guess bit => .payload (g pair.1, m pair.2) guess bit

@[expose] def selectorMapRight {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    (g : G → G') (m : M → M') : SelectorRightSlot F κ r G M → SelectorRightSlot F κ r G' M'
  | .one => .one
  | .column pair guess bit inner sh => .column (g pair.1, m pair.2) guess bit inner sh
  | .payload pair guess bit => .payload (g pair.1, m pair.2) guess bit

@[expose] def selectorMapOutput {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    (g : G → G') (m : M → M') : SelectorOutputSlot F κ r G M → SelectorOutputSlot F κ r G' M'
  | (pair, tail) => ((g pair.1, m pair.2), tail)

private theorem selectorTripleOrder_map {G M G' M' : Type}
    (g : G → G') (m : M → M') (gs : List G) (ms : List M) :
    (selectorTripleOrder gs ms).map (fun pair => (g pair.1, m pair.2)) =
      selectorTripleOrder (gs.map g) (ms.map m) := by
  simp only [selectorTripleOrder, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

theorem selectorLeftOrder_map {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    (g : G → G') (m : M → M') (gs : List G) (ms : List M) :
    (selectorLeftOrder F κ r gs ms).map (selectorMapLeft g m) =
      selectorLeftOrder F κ r (gs.map g) (ms.map m) := by
  simp only [selectorLeftOrder, ← selectorTripleOrder_map, List.map_cons, List.map_flatMap,
    List.flatMap_map, List.map_append, List.map_map, Function.comp_def, selectorMapLeft, List.map_nil]

theorem selectorRightOrder_map {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    (g : G → G') (m : M → M') (gs : List G) (ms : List M) :
    (selectorRightOrder F κ r gs ms).map (selectorMapRight g m) =
      selectorRightOrder F κ r (gs.map g) (ms.map m) := by
  simp only [selectorRightOrder, ← selectorTripleOrder_map, List.map_cons, List.map_flatMap,
    List.flatMap_map, List.map_append, List.map_map, Function.comp_def, selectorMapRight, List.map_nil]

theorem selectorOutputOrder_map {F : def_pairing} {κ r : ℕ} {G M G' M' : Type}
    (g : G → G') (m : M → M') (gs : List G) (ms : List M) :
    (selectorOutputOrder F κ r gs ms).map (selectorMapOutput g m) =
      selectorOutputOrder F κ r (gs.map g) (ms.map m) := by
  simp only [selectorOutputOrder, ← selectorTripleOrder_map, List.map_flatMap,
    List.flatMap_map, List.map_map, Function.comp_def, selectorMapOutput]

namespace SelectionInstructions

theorem order_lengths (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    (node.leftOrder F κ).length = node.leftCount F κ ∧
      (node.rightOrder F κ).length = node.rightCount F κ ∧
      (node.outputOrder F κ).length = node.outputCount F κ := by
  simpa only [leftOrder, rightOrder, outputOrder, leftCount, rightCount, outputCount,
    triples, List.length_finRange] using selectorOrder_lengths F κ node.matchingCap
      (List.finRange node.grids) (List.finRange node.matchings)

end SelectionInstructions

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

private theorem map_grid_finRange (node : D.SelectionNode) :
    (List.finRange (D.grids node).length).map (D.selectionGridEquiv node) = D.grids node := by
  rw [show (⇑(D.selectionGridEquiv node)) = (D.grids node).get from funext (D.selectionGridEquiv_val node)]
  exact List.map_get_finRange _

private theorem map_matching_finRange (node : D.SelectionNode) :
    (List.finRange (D.matchings node).length).map (D.selectionMatchingEquiv node) = D.matchings node := by
  rw [show (⇑(D.selectionMatchingEquiv node)) = (D.matchings node).get from funext (D.selectionMatchingEquiv_val node)]
  exact List.map_get_finRange _

theorem selectorLeftOrder_map_node (F : def_pairing) (κ t : ℕ) (sel : D.SelectionNode) (offsets : Offsets) :
    let node := D.nodeInstructions t sel offsets
    (node.leftOrder F κ).map (selectorMapLeft (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)) =
      selectorLeftOrder F κ node.matchingCap (D.grids sel) (D.matchings sel) := by
  simpa only [SelectionInstructions.leftOrder, nodeInstructions, D.map_grid_finRange, D.map_matching_finRange] using
    selectorLeftOrder_map (F := F) (κ := κ) (r := D.schedule.r M sel.2)
      (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) (List.finRange _) (List.finRange _)

theorem selectorRightOrder_map_node (F : def_pairing) (κ t : ℕ) (sel : D.SelectionNode) (offsets : Offsets) :
    let node := D.nodeInstructions t sel offsets
    (node.rightOrder F κ).map (selectorMapRight (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)) =
      selectorRightOrder F κ node.matchingCap (D.grids sel) (D.matchings sel) := by
  simpa only [SelectionInstructions.rightOrder, nodeInstructions, D.map_grid_finRange, D.map_matching_finRange] using
    selectorRightOrder_map (F := F) (κ := κ) (r := D.schedule.r M sel.2)
      (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) (List.finRange _) (List.finRange _)

theorem selectorOutputOrder_map_node (F : def_pairing) (κ t : ℕ) (sel : D.SelectionNode) (offsets : Offsets) :
    let node := D.nodeInstructions t sel offsets
    (node.outputOrder F κ).map (selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)) =
      selectorOutputOrder F κ node.matchingCap (D.grids sel) (D.matchings sel) := by
  simpa only [SelectionInstructions.outputOrder, nodeInstructions, D.map_grid_finRange, D.map_matching_finRange] using
    selectorOutputOrder_map (F := F) (κ := κ) (r := D.schedule.r M sel.2)
      (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) (List.finRange _) (List.finRange _)

end DescentPlan

namespace PublicPlan

variable {C : Configuration} {I : Instance} {P : PublicPlan C I}

theorem incoming_eq_of_prev {old t : Fin C.levels} (hp : InstructionList.previousLevel t = some old) :
    P.instructions.incoming t = (P.instructions.levels old).selectors := by
  unfold InstructionList.incoming
  rw [hp]
  rfl

theorem incoming_offsets (hInstructions : P.InstructionsCorrect) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old) (i : Fin (P.instructions.incoming t).length) :
    let nodes := P.instructions.incoming t
    let node := nodes.get i
    let before := nodes.take i.val
    node.firstStart = P.descent.rawFirstCount t.val + (before.map fun p => p.leftCount C.pairing (C.groupIndex I)).sum ∧
      node.secondStart = P.descent.rawSecondCount t.val + (before.map fun p => p.rightCount C.pairing (C.groupIndex I)).sum ∧
      node.columnStart = (before.map fun p => p.outputCount C.pairing (C.groupIndex I)).sum := by
  revert i
  rw [incoming_eq_of_prev hp]
  intro i
  simpa only [previousLevel_some hp] using ((hInstructions.2.1 old).2.2.2.2.2.2.2.1 i).2

theorem incoming_column_find (hInstructions : P.InstructionsCorrect) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old) (col : Fin (P.columns t)) :
    let nodes := P.instructions.incoming t
    ∃ i : Fin nodes.length,
      let node := nodes.get i
      node.columnStart ≤ col.val ∧ col.val < node.columnStart +
        (node.outputOrder C.pairing (C.groupIndex I)).length ∧
      (nodes.find? fun p => p.columnStart ≤ col.val &&
        col.val < p.columnStart + (p.outputOrder C.pairing (C.groupIndex I)).length) = some node := by
  let F := C.pairing
  let κ := C.groupIndex I
  let nodes := P.instructions.incoming t
  let len := fun node : SelectionInstructions => node.outputCount F κ
  let f := fun node => List.replicate (len node) ()
  have ht : t.val ≠ 0 := by have := previousLevel_some hp; omega
  have hLen : P.columns t = (nodes.flatMap f).length := by
    simp only [PublicPlan.columns, InstructionList.columns, InstructionList.keyColumnCount, ht,
      ite_false, List.length_flatMap, f, List.length_replicate]
    rfl
  obtain ⟨i, iLo, iHi⟩ := selectorBlock_exists nodes f col.val (hLen ▸ col.isLt)
  have hPos := (incoming_offsets hInstructions hp i).2.2
  have hSuffix (n : SelectionInstructions) : (n.outputOrder F κ).length = len n :=
    (n.order_lengths F κ).2.2
  simp only [f, List.length_replicate] at iLo iHi
  have lo : (nodes.get i).columnStart ≤ col.val := hPos.symm ▸ iLo
  have hi : col.val < (nodes.get i).columnStart + ((nodes.get i).outputOrder F κ).length := by
    rw [hSuffix, hPos]
    exact iHi
  refine ⟨i, lo, hi, List.find?_eq_some_iff_getElem.mpr ⟨?_, i.val, i.isLt, rfl, ?_⟩⟩
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using And.intro lo hi
  · intro j hj
    let j' : Fin nodes.length := ⟨j, hj.trans i.isLt⟩
    have hEarlier := selectorBlock_before nodes len i j' hj
    have hPrior := (incoming_offsets hInstructions hp j').2.2
    have hNot : ¬col.val < (nodes.get j').columnStart + ((nodes.get j').outputOrder F κ).length := by
      rw [hPrior, hSuffix]
      exact (hEarlier.trans iLo).not_gt
    change !(_ && decide (col.val < (nodes.get j').columnStart + ((nodes.get j').outputOrder F κ).length)) = true
    rw [decide_eq_false hNot, Bool.and_false]
    rfl

end PublicPlan

end Obfuscation.FE1

end
