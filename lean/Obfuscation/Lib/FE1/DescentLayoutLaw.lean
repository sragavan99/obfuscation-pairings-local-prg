module

public import Obfuscation.Lib.FE1.DescentCoefficientLaw
public import Obfuscation.Lib.Bilinear.ForestStateLaw
public import Obfuscation.Lib.Bilinear.ChildShapeFacts
public import Obfuscation.Statements.lem_descent_terminates

/-!
Outside Lean: Mathlib.Data.List.Nodup (List.Nodup.injective_get), and Lean's list
filter, map and finite index lemmas.

Checks the alignment between public level layouts and the numerical nodes, including
the same-level subtraction links.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ} {s : Schedule k}
    {forest : List (ForestNode s M m roots pBits)}
    {shapes : List (ForestNodeShape k M roots pBits)}

theorem descentLevelShapes_map (same : forestPublicShape forest = shapes) (t : ℕ) :
    (levelNodes forest t).map ForestNode.publicShape = descentLevelShapes shapes t := by
  rw [← same]
  simp only [levelNodes, descentLevelShapes, forestPublicShape, List.filter_map,
    Function.comp_def, ForestNode.publicShape, ForestNode.level]
  rfl

theorem descentLevelLength (same : forestPublicShape forest = shapes) (t : ℕ) :
    (levelNodes forest t).length = (descentLevelLayout s shapes t).count := by
  simpa only [List.length_map, descentLevelLayout] using congrArg List.length (descentLevelShapes_map same t)

/-- The numerical node at a public level-member ordinal. -/
def descentLevelNode (same : forestPublicShape forest = shapes) (t : ℕ)
    (i : Fin (descentLevelLayout s shapes t).count) : ForestNode s M m roots pBits :=
  (levelNodes forest t).get (Fin.cast (descentLevelLength same t).symm i)

theorem descentLevelNode_shape (same : forestPublicShape forest = shapes) (t : ℕ)
    (i : Fin (descentLevelLayout s shapes t).count) :
    (descentLevelNode same t i).publicShape = (descentLevelShapes shapes t).get i := by
  let i' : Fin (levelNodes forest t).length := Fin.cast (descentLevelLength same t).symm i
  have h := congrArg (fun l : List (ForestNodeShape k M roots pBits) => l[i.val]?)
    (descentLevelShapes_map same t)
  have hn : i.val < (levelNodes forest t).length := i'.isLt
  have hs : i.val < (descentLevelShapes shapes t).length := i.isLt
  change (descentLevelNode same t i).publicShape = (descentLevelShapes shapes t)[i.val]'hs
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hs,
    Option.map_some, Option.some.injEq, List.get_eq_getElem, descentLevelNode, Fin.val_cast] using h

theorem descentLevelNode_mem (same : forestPublicShape forest = shapes) (t : ℕ)
    (i : Fin (descentLevelLayout s shapes t).count) :
    descentLevelNode same t i ∈ levelNodes forest t := List.get_mem ..

theorem descentLevelNode_exists (same : forestPublicShape forest = shapes) {t : ℕ}
    {node : ForestNode s M m roots pBits} (hn : node ∈ levelNodes forest t) :
    ∃ i, descentLevelNode same t i = node := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hn
  let j : Fin (descentLevelLayout s shapes t).count := Fin.cast (descentLevelLength same t) i
  exact ⟨j, hi⟩

private theorem alignShape_state_eq {r : Fin k} {w : ℕ} {shape : Shape M}
    (S : State M m r w) (h : S.shape = shape) :
    { shape := shape, width_pos := S.width_pos,
      multiplier := by rw [← h]; exact S.multiplier,
      table := by rw [← h]; exact S.table } = S := by
  subst shape
  cases S
  rfl

private theorem layoutState_eq_val {L : RealisationLayout k M} (E : L.States m) (i : Fin L.count) :
    L.state E i = (E i).val :=
  alignShape_state_eq (E i).val (E i).property

private theorem packState_rec_eq {r r' : Fin k} (S : State M m r (s.B M r)) (h : r = r') :
    RealisationLayout.packState (Eq.rec (motive := fun i _ => State M m i (s.B M i)) S h) =
      RealisationLayout.packState S := by
  cases h
  rfl

theorem descentLevelState_pack (same : forestPublicShape forest = shapes) (t : ℕ)
    (i : Fin (descentLevelLayout s shapes t).count) :
    RealisationLayout.packState ((descentLevelLayout s shapes t).state (descentLevelStates forest shapes same t) i) =
      RealisationLayout.packState (descentLevelNode same t i).state := by
  rw [layoutState_eq_val]
  exact packState_rec_eq (descentLevelNode same t i).state
    (congrArg ForestNodeShape.round (descentLevelNode_shape same t i))

theorem descentLevelAddress_injective (same : forestPublicShape forest = shapes)
    (hnodup : (forest.map ForestNode.address).Nodup) (t : ℕ) :
    Function.Injective (fun i : Fin (descentLevelLayout s shapes t).count =>
      ((descentLevelShapes shapes t).get i).address) := by
  intro i j he
  have hlev : ((levelNodes forest t).map ForestNode.address).Nodup :=
    hnodup.sublist (List.Sublist.map _ (List.filter_sublist ..))
  have ha (i : Fin (descentLevelLayout s shapes t).count) :
      (descentLevelNode same t i).address = ((descentLevelShapes shapes t).get i).address :=
    congrArg ForestNodeShape.address (descentLevelNode_shape same t i)
  have he' := (ha i).trans (he.trans (ha j).symm)
  let castToMap : Fin (descentLevelLayout s shapes t).count →
      Fin ((levelNodes forest t).map ForestNode.address).length :=
    Fin.cast (by rw [List.length_map, descentLevelLength same t])
  have hget : ((levelNodes forest t).map ForestNode.address).get (castToMap i) =
      ((levelNodes forest t).map ForestNode.address).get (castToMap j) := by
    simpa only [List.get_eq_getElem, List.getElem_map, descentLevelNode, castToMap, Fin.val_cast] using he'
  exact Fin.ext (congrArg (fun x : Fin ((levelNodes forest t).map ForestNode.address).length => x.val)
    (hlev.injective_get hget))

theorem descentLevel_wellShaped (same : forestPublicShape forest = shapes) (t : ℕ)
    (hred : ∀ node ∈ forest, node.state.Reduced) :
    (descentLevelLayout s shapes t).WellShaped s := by
  intro i
  let node := descentLevelNode same t i
  have hn : node ∈ forest := (List.mem_filter.mp (descentLevelNode_mem same t i)).1
  have hs : node.state.shape = (descentLevelLayout s shapes t).shape i :=
    congrArg ForestNodeShape.shape (descentLevelNode_shape same t i)
  refine ⟨hs ▸ hred node hn, s.B_pos _ _, fun ν h => ?_⟩
  exact congrArg (s.B M) h

private theorem crossPack_eq {r r' : Fin k} {S : State M m r (s.B M r)}
    {S' : State M m r' (s.B M r')}
    (hp : RealisationLayout.packState S = RealisationLayout.packState S')
    (ν : Step k) (h : r = ν.round) (h' : r' = ν.round) (a : Addresses k M m) :
    RealisationLayout.packState
        (crossChildUsing ν a (RealisationLayout.alignRound S h) (partition (s.B M r) (s.r M ν)) (s.B_pos M ν.next)) =
      RealisationLayout.packState
        (crossChild s ν a (Eq.rec (motive := fun i _ => State M m i (s.B M i)) S' h')) := by
  subst r r'
  have hp' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have heq : HEq S S' := (Sigma.mk.inj_iff.mp hp').2
  cases heq
  rfl

theorem descentLevel_closed (same : forestPublicShape forest = shapes) (t : ℕ)
    (a : Fin roots → Addresses k M m) (hsub : LevelClosedUnderSubtraction a forest t)
    (hnodup : (forest.map ForestNode.address).Nodup) :
    (descentLevelLayout s shapes t).Closed s (descentLevelAddresses s a shapes t)
      (descentLevelStates forest shapes same t) := by
  let L := descentLevelLayout s shapes t
  let E := descentLevelStates forest shapes same t
  let maps := descentLevelAddresses s a shapes t
  intro i ν hi
  dsimp only
  intro hC
  let node := descentLevelNode same t i
  have hn := descentLevelNode_mem same t i
  have hnshape := descentLevelNode_shape same t i
  have hround : node.round = ν.round := (congrArg ForestNodeShape.round hnshape).trans hi
  have hmap : a node.address.root = maps i := congrArg (fun u => a u.address.root) hnshape
  let actual := ForestNode.subtraction s ν (a node.address.root) node.address
    (Eq.rec (motive := fun i _ => State M m i (s.B M i)) node.state hround)
  let expected := crossChildUsing ν (maps i) (RealisationLayout.alignRound (L.state E i) hi)
    (partition (L.width i) (s.r M ν)) (s.B_pos M ν.next)
  have hp : RealisationLayout.packState expected = RealisationLayout.packState actual.state := by
    unfold actual expected ForestNode.subtraction
    rw [← hmap]
    exact crossPack_eq (descentLevelState_pack same t i) ν hi hround _
  have hcnt : expected.cellCount = actual.state.cellCount :=
    congrArg (fun z : RealisationLayout.PackedState k M m => z.2.2.cellCount) hp
  have ha : actual ∈ levelNodes forest t := hsub node hn ν hround (hcnt ▸ hC)
  obtain ⟨j, hj⟩ := descentLevelNode_exists same ha
  have hjshape := (congrArg ForestNode.publicShape hj).symm.trans (descentLevelNode_shape same t j)
  have hjaddress : actual.address = ((descentLevelShapes shapes t).get j).address :=
    congrArg ForestNodeShape.address hjshape
  have hiaddress : node.address = ((descentLevelShapes shapes t).get i).address :=
    congrArg ForestNodeShape.address hnshape
  refine ⟨j, ?_, ?_, ?_⟩
  · let address (i : Fin L.count) := ((descentLevelShapes shapes t).get i).address
    change (List.finRange L.count).find? (fun q => decide (address q = (address i).child .subtraction)) = _
    have hchild : (address i).child .subtraction = address j := by
      change (((descentLevelShapes shapes t).get i).address).child .subtraction = ((descentLevelShapes shapes t).get j).address
      rw [← hiaddress, ← hjaddress]
      rfl
    rw [hchild]
    apply list_find_unique _ _ _ (List.mem_finRange j)
    intro q
    rw [decide_eq_true_eq]
    exact ⟨fun e => descentLevelAddress_injective same hnodup t e, fun e => congrArg address e⟩
  · change maps j = maps i
    unfold maps descentLevelAddresses
    rw [← hjaddress, ← hiaddress]
    rfl
  · exact (descentLevelState_pack same t j).trans
      ((congrArg (fun u : ForestNode s M m roots pBits => RealisationLayout.packState u.state) hj).trans hp.symm)

theorem descentLevel_publicClosed (same : forestPublicShape forest = shapes) (t : ℕ)
    (a : Fin roots → Addresses k M m)
    (hclosed : (descentLevelLayout s shapes t).Closed s (descentLevelAddresses s a shapes t)
      (descentLevelStates forest shapes same t)) :
    (descentLevelLayout s shapes t).PublicClosed s (descentLevelAddresses s a shapes t) := by
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  let E := descentLevelStates forest shapes same t
  intro i ν hi
  dsimp only
  intro hpos
  obtain ⟨j, hsub, ha, hp⟩ := hclosed i ν hi hpos
  exact ⟨j, hsub, ha, congrArg Sigma.fst hp,
    congrArg (fun z : RealisationLayout.PackedState k M m => z.2.1) hp,
    congrArg (fun z : RealisationLayout.PackedState k M m => z.2.2.shape) hp⟩

private theorem cell_of_packedState {r r' : Fin k} {w w' : ℕ}
    {S : State M m r w} {S' : State M m r' w'}
    (hp : RealisationLayout.packState S = RealisationLayout.packState S')
    (a : Addresses k M m) (c : S'.Cell) :
    ∃ c' : S.Cell, c'.code = c.code ∧ S.value a c' = S'.value a c := by
  have hround : r = r' := congrArg Sigma.fst hp
  subst r'
  have hp' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have hwidth : w = w' := congrArg Sigma.fst hp'
  subst w'
  have he := eq_of_heq (Sigma.mk.inj_iff.mp hp').2
  subst S'
  exact ⟨c, rfl, rfl⟩

theorem descentLevelCoefficient_eval (same : forestPublicShape forest = shapes) (t : ℕ)
    (a : Fin roots → Addresses k M m) (hnodup : (forest.map ForestNode.address).Nodup)
    (P : RealisationPlan (descentLevelLayout s shapes t) s (descentLevelAddresses s a shapes t))
    (hP : P.Valid) (hE : P.Realises (descentLevelStates forest shapes same t))
    (node : ForestNode s M m roots pBits) (hn : node ∈ levelNodes forest t) (c : node.state.Cell) :
    let L := descentLevelLayout s shapes t
    let E := descentLevelStates forest shapes same t
    let maps := descentLevelAddresses s a shapes t
    quadValue (L.firstValue E) (L.secondValue s maps E)
        (fun ij => descentLevelCoefficient s a shapes t node.address c.code ij.1 ij.2) =
      node.state.value (a node.address.root) c := by
  let L := descentLevelLayout s shapes t
  let E := descentLevelStates forest shapes same t
  let maps := descentLevelAddresses s a shapes t
  obtain ⟨i, hi⟩ := descentLevelNode_exists same hn
  have hp := descentLevelState_pack same t i
  rw [hi] at hp
  have haddr : node.address = ((descentLevelShapes shapes t).get i).address :=
    congrArg ForestNodeShape.address ((congrArg ForestNode.publicShape hi).symm.trans (descentLevelNode_shape same t i))
  have hmaps : a node.address.root = maps i := congrArg (fun addr => a addr.root) haddr
  obtain ⟨d, hd, heval⟩ := cell_of_packedState hp (maps i) c
  have hc : d ∈ (L.shape i).cells (L.width i) := Shape.mem_cells _ d
  dsimp only
  have hm := descentLevelCoefficient_at (a := a) shapes t (descentLevelAddress_injective same hnodup t) i d hc
  rw [haddr, ← hd]
  calc
    _ = _ := congrArg (fun mat : Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s maps)) ℤ =>
      quadValue (L.firstValue E) (L.secondValue s maps E) (fun ij => mat ij.1 ij.2)) hm
    _ = _ := (descentCellCoefficient_value P hP E hE i d).trans heval

end Obfuscation.FE1

end
