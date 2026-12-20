module

public import Obfuscation.Lib.FE1.OrderSelectorSums
import Obfuscation.Lib.FE1.DescentLayoutLaw
import Obfuscation.Lib.Bilinear.ForestStructure
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
Outside Lean: `CslibFrontier.Foundations.Data.List.RowMajor`
(`List.getElem?_flatMap_mul_add`), Lean's `Sigma.mk.inj_iff` and
`List.Nodup.idxOf_getElem`.

Checks that each native omission at a selector node reads the private
sum at the very same forest grid and matching used by its selector column.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

private theorem alignForestNode {s : Schedule k} (node : ForestNode s M m roots pBits)
    (round : Fin k) (h : node.round = round) (addr : ForestAddress roots pBits)
    (ha : node.address = addr) :
    (⟨round, addr, cast (congrArg (fun r => State M m r (s.B M r)) h) node.state⟩ :
      ForestNode s M m roots pBits) = node := by
  cases node
  dsimp only at h ha
  subst round addr
  rfl

theorem nodeAt_numericalParent (t : ℕ) {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t)
    (weights : D.Weights) (arrays : Fin roots → Arrays k M m) :
    ∃ A : State M m node.2.round (D.schedule.B M node.2.round), A.shape = (D.nodeAt node).shape ∧
      (⟨node.2.round, (D.nodeAt node).address, A⟩ : ForestNode D.schedule M m roots pBits) ∈
        D.numericalForest weights arrays := by
  let forest := D.numericalForest weights arrays
  have hd := Bool.eq_false_iff.mpr (D.selectionNode_direct_false hn)
  have same : forestPublicShape forest = D.forestShapes := D.numericalForest_shape_eq hd
  obtain ⟨i, hi⟩ := D.selectionNode_member hn
  let member := descentLevelNode same t i
  have hMem : member ∈ forest := (List.mem_filter.mp (descentLevelNode_mem same t i)).1
  have hNode : member.publicShape = D.nodeAt node := (descentLevelNode_shape same t i).trans hi
  have hRound : member.round = node.2.round :=
    (congrArg ForestNodeShape.round hNode).trans (D.selectionNode_data hn).2.1
  have hAddr : member.address = (D.nodeAt node).address := congrArg ForestNodeShape.address hNode
  let A := cast (congrArg (fun r => State M m r (D.schedule.B M r)) hRound) member.state
  have hf := alignForestNode member node.2.round hRound (D.nodeAt node).address hAddr
  have hShape : A.shape = (D.nodeAt node).shape :=
    (congrArg (fun x : ForestNode D.schedule M m roots pBits => x.state.shape) hf).trans
      (congrArg ForestNodeShape.shape hNode)
  exact ⟨A, hShape, hf.symm ▸ hMem⟩

private theorem alignRound_pack {round round' : Fin k} {w : ℕ}
    (A : State M m round w) (h : round = round') :
    RealisationLayout.packState (RealisationLayout.alignRound A h) = RealisationLayout.packState A := by
  subst round'
  cases A
  rfl

private theorem packed_heq {round round' : Fin k} {w w' : ℕ}
    {A : State M m round w} {B : State M m round' w'}
    (h : RealisationLayout.packState A = RealisationLayout.packState B) : HEq A B := by
  have hr : round = round' := congrArg Sigma.fst h
  subst round'
  have hi : (⟨w, A⟩ : Σ w : ℕ, State M m round w) = ⟨w', B⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (Sigma.mk.inj_iff.mp hi).2

private def privateKeyCode (i : ℕ) {w : ℕ} (code : List ℕ) (matchSet : Finset (GridCell w)) :
    List ℕ :=
  [i, 2] ++ code ++ ((gridCellOrder w).filter fun p => decide (p ∈ matchSet)).flatMap
    (fun (x, y) => [x.val, y.val])

private theorem privateKeyCode_congr (i : ℕ) {w w' : ℕ} {sh sh' : Shape M}
    {a a' : Fin M → Fin m} {g : Grid sh a w} {g' : Grid sh' a' w'}
    {p : Finset (GridCell w)} {p' : Finset (GridCell w')}
    (hw : w = w') (hs : sh = sh') (ha : a = a') (hg : HEq g g') (hp : HEq p p') :
    privateKeyCode i g.code p = privateKeyCode i g'.code p' := by
  subst w' sh' a'
  cases hg
  cases hp
  rfl

private theorem partitionCast_val {w w' r r' : ℕ} (hw : w = w') (hr : r = r')
    (h : ↥(partition w r).matchings = ↥(partition w' r').matchings)
    (c : ↥(partition w' r').matchings) :
    HEq (cast h.symm c).val c.val := by
  subst w' r'
  rfl

private theorem matchingSum_congr {v v' : Step k} {w w' : ℕ} {A : State M m v.round w}
    {B : State M m v'.round w'} {a a' : Addresses k M m}
    {g : Grid A.shape (a v.round) w} {g' : Grid B.shape (a' v'.round) w'}
    {p : Finset (GridCell w)} {p' : Finset (GridCell w')}
    (hv : v = v') (hw : w = w') (hState : HEq A B) (ha : a = a') (hg : HEq g g') (hp : HEq p p') :
    privateSum A a g p = privateSum B a' g' p' := by
  subst v' w' a'
  cases hState
  cases hg
  cases hp
  rfl

private theorem nodePosition_key (t : ℕ) (node : D.SelectionNode) (offsets : DescentPlan.Offsets)
    (i : Fin (D.levelLayout t).count) (hi : (D.Members t).get i = D.nodeAt node)
    (pair : (D.nodeInstructions t node offsets).Omission) :
    let g := D.selectionGridEquiv node pair.1
    let m := D.selectionMatchingEquiv node pair.2
    (D.nodeInstructions t node offsets).position pair.1 pair.2 =
      (D.Keys t).idxOf (privateKeyCode i.val g.code m.val) := by
  let keys := D.nodeOmissionKeys t node i
  let gs := D.grids node
  let ms := D.matchings node
  let index := pair.1.val * ms.length + pair.2.val
  let values (g : SelectorNodeGrid D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape) :=
    ms.map (fun c => privateKeyCode i.val g.code c.val)
  have hLen (g) : (values g).length = ms.length := List.length_map _
  have hRead := List.getElem?_flatMap_mul_add gs values ms.length (fun g _ => hLen g)
    (i := pair.1.val) (j := pair.2.val) pair.1.isLt pair.2.isLt
  change keys[index]? = (values (gs.get pair.1))[pair.2.val]? at hRead
  have hGrid : gs.get pair.1 = D.selectionGridEquiv node pair.1 :=
    (D.selectionGridEquiv_val node pair.1).symm
  rw [hGrid] at hRead
  change keys[index]? = (ms.map _)[pair.2.val]? at hRead
  rw [List.getElem?_map, List.getElem?_eq_getElem pair.2.isLt, Option.map_some] at hRead
  change keys[index]? = some (privateKeyCode i.val (D.selectionGridEquiv node pair.1).code
    (ms.get pair.2).val) at hRead
  have hMatching : ms.get pair.2 = D.selectionMatchingEquiv node pair.2 :=
    (D.selectionMatchingEquiv_val node pair.2).symm
  rw [hMatching] at hRead
  change ((D.nodeOmissions t node)[index]?).getD 0 = _
  rw [← Array.getElem?_toList, D.nodeOmissions_eq_map hi, List.getElem?_map, hRead]
  rfl

private theorem numericalSecond_of_recipe (t : ℕ) (hd : D.direct ≠ true)
    (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (recipe : (D.levelLayout t).Recipe m)
    (hRecipe : recipe ∈ (D.levelLayout t).secondRecipes D.schedule (D.levelAddresses t))
    (j : Fin (D.rawSecondCount t)) (hKey : j.val = (D.Keys t).idxOf recipe.1) :
    D.numericalSecond arrays (D.numericalForest weights arrays) t true j =
      recipe.2 (D.statesAt t (D.numericalForest weights arrays)) := by
  let L := D.levelLayout t
  let recipes := L.secondRecipes D.schedule (D.levelAddresses t)
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp hRecipe
  have hc : (recipes.map Prod.fst)[p.val]'(by simp [recipes, L]) = recipe.1 := by
    simpa only [List.getElem_map, ← List.get_eq_getElem] using congrArg Prod.fst hp
  have hpj : j.val = p.val := by
    rw [hKey, ← hc]
    exact (D.keys_nodup t).idxOf_getElem p.val (by simpa only [DescentPlan.Keys, List.length_map] using p.isLt)
  unfold DescentPlan.numericalSecond
  simp only [dite_eq_right hd, Bool.true_or, ite_true]
  change (recipes.get (Fin.cast _ j)).2 _ = _
  rw [show Fin.cast (by simp [DescentPlan.rawSecondCount, hd, RealisationLayout.secondCount]) j = p from Fin.ext hpj, hp]

theorem nodePosition_value (t : ℕ) {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t)
    (offsets : DescentPlan.Offsets) (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (A : State M m node.2.round (D.schedule.B M node.2.round)) (hShape : A.shape = (D.nodeAt node).shape)
    (hMember : (⟨node.2.round, (D.nodeAt node).address, A⟩ : ForestNode D.schedule M m roots pBits) ∈
      D.numericalForest weights arrays)
    (pair : (D.nodeInstructions t node offsets).Omission)
    (j : Fin (D.rawSecondCount t)) (hj : (D.nodeInstructions t node offsets).position pair.1 pair.2 = j.val) :
    D.numericalSecond arrays (D.numericalForest weights arrays) t true j =
      selectorNodePrivateSum D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape A hShape
        (D.selectionGridEquiv node pair.1, D.selectionMatchingEquiv node pair.2) := by
  let s := D.schedule
  let L := D.levelLayout t
  let a := D.levelAddresses t
  let sh := D.nodeAt node
  let forest := D.numericalForest weights arrays
  let E := D.statesAt t forest
  let parent : ForestNode s M m roots pBits := ⟨node.2.round, sh.address, A⟩
  have hd := D.selectionNode_direct_false hn
  have same : forestPublicShape forest = D.forestShapes :=
    D.numericalForest_shape_eq (Bool.eq_false_iff.mpr hd)
  obtain ⟨i, hi⟩ := D.selectionNode_member hn
  let realized := descentLevelNode same t i
  have hRealized : realized.publicShape = sh := (descentLevelNode_shape same t i).trans hi
  have hNode : realized = parent := by
    have hNodup := descentForest_address_nodup D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays
    exact List.inj_on_of_nodup_map hNodup
      (List.mem_filter.mp (descentLevelNode_mem same t i)).1 hMember
      (congrArg ForestNodeShape.address hRealized)
  have hr : L.round i = node.2.round :=
    (congrArg ForestNodeShape.round hi).trans (D.selectionNode_data hn).2.1
  have hStep : (L.round i).val + 1 < k := by
    have := node.2.isLt
    rw [hr]
    change node.2.val + 1 < k
    omega
  let v := RealisationLayout.asStep (L.round i) hStep
  have hv : v = node.2 := Fin.ext (congrArg (fun r : Fin k => r.val) hr)
  have hWidth : L.width i = s.B M node.2.round := congrArg (s.B M) hr
  have hs : L.shape i = sh.shape := congrArg ForestNodeShape.shape hi
  have ha : a i = D.nodeAddresses node := congrArg (fun x : ForestNodeShape k M roots pBits => D.addresses x.address.root) hi
  let grid := D.selectionGridEquiv node pair.1
  let matching := D.selectionMatchingEquiv node pair.2
  have hGridType : Grid (L.shape i) (a i v.round) (L.width i) =
      Grid sh.shape (D.nodeAddresses node node.2.round) (s.B M node.2.round) := by
    rw [hs, ha, hWidth, hv]
  have hMatchingType : ↥(partition (L.width i) (s.r M v)).matchings =
      SelectorNodeMatching M s node.2 := by
    rw [hWidth, hv]
  let g := cast hGridType.symm grid
  let c := cast hMatchingType.symm matching
  have hc : HEq c.val matching.val :=
    partitionCast_val hWidth (congrArg (s.r M) hv) hMatchingType matching
  have key : L.sumKey i g c.val = privateKeyCode i.val grid.code matching.val :=
    privateKeyCode_congr i.val hWidth hs (by rw [ha, hv]) (cast_heq _ _) hc
  let recipe : L.Recipe m :=
    (L.sumKey i g c.val, fun state =>
      privateSum (RealisationLayout.alignRound (L.state state i)
        (RealisationLayout.asStep_round (L.round i) hStep).symm) (a i) g c.val)
  have hRecipe : recipe ∈ L.secondRecipes s a := by
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange _, ?_⟩
    simp only [List.mem_cons, dite_eq_left hStep]
    apply Or.inr
    apply List.mem_append.mpr
    apply Or.inr
    exact List.mem_flatMap.mpr ⟨g, grid_mem_gridOrder _, List.mem_map.mpr ⟨c.val,
      List.mem_toFinset.mp c.property, rfl⟩⟩
  have hRead : j.val = (D.Keys t).idxOf recipe.1 := by
    change j.val = (D.Keys t).idxOf (L.sumKey i g c.val)
    rw [key, ← D.nodePosition_key t node offsets i hi pair]
    exact hj.symm
  rw [D.numericalSecond_of_recipe t hd weights arrays recipe hRecipe j hRead]
  let member := RealisationLayout.alignRound (L.state E i) (RealisationLayout.asStep_round (L.round i) hStep).symm
  have hState : HEq member A := by
    apply packed_heq
    rw [alignRound_pack]
    have hPacked := descentLevelState_pack same t i
    have hE : E = descentLevelStates forest D.forestShapes same t := by
      unfold E statesAt levelLayout
      dsimp only
      rw [dite_eq_left same]
    rw [hE]
    exact hPacked.trans (congrArg (fun x : ForestNode s M m roots pBits => RealisationLayout.packState x.state) hNode)
  let g' := cast (congrArg (fun shape => SelectorNodeGrid s node.2 (D.nodeAddresses node) shape) hShape.symm) grid
  change privateSum member (a i) g c.val = privateSum A (D.nodeAddresses node) g' matching.val
  exact matchingSum_congr hv hWidth hState ha ((cast_heq _ grid).trans (cast_heq _ grid).symm) hc

end DescentPlan

end Obfuscation.FE1

end
