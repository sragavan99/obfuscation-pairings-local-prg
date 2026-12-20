module

public import Obfuscation.Lib.FE1.OrderSelectorTransport
public import Obfuscation.Lib.FE1.OrderSelectorInherited

/-!
Outside Lean: Lean's `List.getElem?_map`, `List.getElem?_eq_getElem`,
and `Option.map_some`.

Checks that a public quadratic coefficient at a positive level selects the
compiled node and output slot of its column in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits u v : ℕ} (D : DescentPlan k M m roots pBits)

@[expose] def selectionNodeForm (F : def_pairing) (κ t start₁ start₂ : ℕ) (sel : D.SelectionNode)
    (slot : SelectorOutputSlot F κ (D.schedule.r M sel.2)
      (SelectorNodeGrid D.schedule sel.2 (D.nodeAddresses sel) (D.nodeAt sel).shape)
      (SelectorNodeMatching M D.schedule sel.2)) : QuadForm ℤ u v :=
  let sh := D.nodeAt sel
  let hdiv := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible sel.2
  let read := fun addr code => selectorExtendCoefficient (descentLevelCoefficient D.schedule D.addresses D.forestShapes t addr code)
  let left := selectorSegmentSlots start₁
    (selectorLeftOrder F κ (D.schedule.r M sel.2) (D.grids sel) (D.matchings sel))
  let right := selectorSegmentSlots start₂
    (selectorRightOrder F κ (D.schedule.r M sel.2) (D.grids sel) (D.matchings sel))
  selectorColumn (selectorWeightedCoefficient F κ D.schedule sel.2 (D.nodeAddresses sel) sh.shape sh.address
    hdiv read slot) left right slot

end DescentPlan

namespace PublicPlan

variable {C : Configuration} {I : Instance} (P : PublicPlan C I)

theorem selectionCoefficient_eq_node {old t : Fin C.levels} (hp : InstructionList.previousLevel t = some old)
    (sel : P.descent.SelectionNode) (hSel : sel ∈ P.descent.selectionNodes old.val)
    (offsets : DescentPlan.Offsets) (col : Fin (P.columns t))
    (hFind : ((P.instructions.incoming t).find? fun p => p.columnStart ≤ col.val &&
      col.val < p.columnStart + (p.outputOrder C.pairing (C.groupIndex I)).length) =
        some (P.descent.nodeInstructions old.val sel offsets))
    (slot : SelectorOutputSlot C.pairing (C.groupIndex I) (P.descent.schedule.r (C.matrixSide I) sel.2)
      (Fin (P.descent.grids sel).length) (Fin (P.descent.matchings sel).length))
    (hSlot : let node := P.descent.nodeInstructions old.val sel offsets
      (node.outputOrder C.pairing (C.groupIndex I))[col.val - node.columnStart]? = some slot) :
    let node := P.descent.nodeInstructions old.val sel offsets
    P.selectionCoefficient t col =
      P.descent.selectionNodeForm C.pairing (C.groupIndex I) t.val node.firstStart node.secondStart sel
        (selectorMapOutput (P.descent.selectionGridEquiv sel) (P.descent.selectionMatchingEquiv sel) slot) := by
  let D := P.descent
  let κ := C.groupIndex I
  let F := C.pairing
  let node := D.nodeInstructions old.val sel offsets
  have hOld : t.val - 1 = old.val := by have := previousLevel_some hp; omega
  have hNode : ((D.selectionNodes old.val).find? fun p => p.1.val == node.node) = some sel :=
    D.selectionNode_find hSel
  have hActual : (selectorOutputOrder F κ node.matchingCap (D.grids sel) (D.matchings sel))[
      col.val - node.columnStart]? =
      some (selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot) := by
    have hm := D.selectorOutputOrder_map_node F κ old.val sel offsets
    have hget := congrArg (fun xs => xs[col.val - node.columnStart]?) hm
    let castSlot := selectorMapOutput (F := F) (κ := κ) (r := D.schedule.r (C.matrixSide I) sel.2)
      (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel)
    have hMap := List.getElem?_map (f := castSlot) (l := node.outputOrder F κ)
      (i := col.val - node.columnStart)
    exact hget.symm.trans (hMap.trans (congrArg (Option.map castSlot) hSlot))
  unfold selectionCoefficient
  dsimp only
  rw [hFind, hOld]
  dsimp only [Option.elim]
  rw [hNode]
  change ((selectorOutputOrder F κ node.matchingCap (D.grids sel) (D.matchings sel))[
    col.val - node.columnStart]?).elim 0
    (D.selectionNodeForm F κ t.val node.firstStart node.secondStart sel) = _
  rw [hActual]
  rfl

end PublicPlan

theorem selectorBlock_end_le {A : Type} (l : List A) (len : A → ℕ) (i : Fin l.length) :
    ((l.take i.val).map len).sum + len (l.get i) ≤ (l.map len).sum := by
  have hs : l.take i.val ++ l.get i :: l.drop (i.val + 1) = l := by
    rw [List.get_eq_getElem, List.getElem_cons_drop i.isLt, List.take_append_drop]
  conv_rhs => rw [← congrArg (List.map len) hs]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem mappedSelectorSlot_read {A B R : Type} [Zero R] (xs : List A) (ys : List B)
    (f : A → B) (src : A → R) (dst : B → R) (h : xs.map f = ys)
    (hValues : ∀ a, dst (f a) = src a) (i : Fin ys.length) :
    (xs.map src)[i.val]?.getD 0 = dst (ys.get i) := by
  have hEq : dst ∘ f = src := funext hValues
  rw [← hEq, ← List.map_map, h, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

end Obfuscation.FE1

end
