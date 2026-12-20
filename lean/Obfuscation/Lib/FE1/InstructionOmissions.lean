module

public import Obfuscation.Lib.FE1.InstructionOffsets
public import Obfuscation.Lib.FE1.InstructionCandidates
public import Obfuscation.Lib.FE1.SelectorOrderLaw
public import Obfuscation.Lib.FE1.DescentCoefficientLaw
public import Obfuscation.Lib.Bilinear.ForestStructure
public import Obfuscation.Lib.Bilinear.ForestStateLaw

/-!
Outside Lean: Mathlib.Data.List.Nodup (`List.Nodup.injective_get`,
`List.Nodup.map_on`, `List.nodup_flatMap`).

Checks that each omitted second-list entry occurs in exactly one selector
and that the selectors enumerate their grid and matching slots without repeats.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

namespace DescentPlan

abbrev Members (t : ℕ) := descentLevelShapes D.forestShapes t

abbrev Keys (t : ℕ) :=
  ((D.levelLayout t).secondRecipes D.schedule (D.levelAddresses t)).map Prod.fst

theorem keys_nodup (t : ℕ) : (D.Keys t).Nodup :=
  secondRecipeKeys_nodup _ _ _ (fun _ _ => partition_matchingOrder_nodup _ _)

private theorem forestShapes_address_nodup :
    (D.forestShapes.map ForestNodeShape.address).Nodup := by
  by_cases hD : D.direct = true
  · simp [forestShapes, hD]
  · let X : Fin roots → Arrays k M m := fun _ _ _ _ => 0
    let W : D.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
    have same : forestPublicShape (D.numericalForest W X) = D.forestShapes := by
      unfold forestShapes
      rw [ite_eq_right hD]
      exact descentForest_shape_eq D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X
    rw [← same]
    change (((D.numericalForest W X).map ForestNode.publicShape).map ForestNodeShape.address).Nodup
    rw [List.map_map]
    exact descentForest_address_nodup D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X

private theorem members_address_injective (t : ℕ) :
    Function.Injective (fun i : Fin (D.levelLayout t).count => ((D.Members t).get i).address) := by
  let xs := D.Members t
  have hh : (xs.map ForestNodeShape.address).Nodup :=
    D.forestShapes_address_nodup.sublist ((List.filter_sublist ..).map _)
  intro i j he
  let fi : Fin (xs.map ForestNodeShape.address).length := ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
  let fj : Fin (xs.map ForestNodeShape.address).length := ⟨j.val, by rw [List.length_map]; exact j.isLt⟩
  have hget : (xs.map ForestNodeShape.address).get fi = (xs.map ForestNodeShape.address).get fj := by
    simp only [List.get_eq_getElem, List.getElem_map, fi, fj]
    exact he
  exact Fin.ext (congrArg (fun x : Fin (xs.map ForestNodeShape.address).length => x.val) (hh.injective_get hget))

private theorem selectionNode_of_data (t : ℕ) (node : D.SelectionNode) :
    ((D.nodeAt node).address.level = t ∧ (D.nodeAt node).round = node.2.round ∧
      0 < privateSumCount D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape) →
      node ∈ D.selectionNodes t := by
  rintro ⟨ht, hr, hpos⟩
  apply List.mem_filterMap.mpr
  refine ⟨node.1, List.mem_finRange _, ?_⟩
  have hnon : (D.forestShapes.get node.1).round.val < k - 1 := hr ▸ node.2.isLt
  rw [dite_eq_left hnon]
  have hν : (⟨(D.forestShapes.get node.1).round.val, hnon⟩ : Step k) = node.2 :=
    Fin.ext (congrArg (fun r : Fin k => r.val) hr)
  simp only [hν]
  have he : ((D.forestShapes.get node.1).address.level == t &&
      privateSumCount D.schedule node.2 (D.addresses (D.forestShapes.get node.1).address.root)
        (D.forestShapes.get node.1).shape != 0) = true :=
    by
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨ht, hpos.ne'⟩
  rw [ite_eq_left he]

theorem selectionNode_member {t : ℕ} {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t) :
    ∃ i : Fin (D.levelLayout t).count, (D.Members t).get i = D.nodeAt node := by
  have hh : D.nodeAt node ∈ D.Members t := by
    apply List.mem_filter.mpr
    exact ⟨List.get_mem D.forestShapes node.1, decide_eq_true (D.selectionNode_data hn).1⟩
  exact List.mem_iff_get.mp hh

private theorem omission_member_find {t : ℕ} {node : D.SelectionNode} {i : Fin (D.levelLayout t).count}
    (hi : (D.Members t).get i = D.nodeAt node) :
    ((List.finRange (D.levelLayout t).count).find? fun j =>
      ((D.Members t).get j).address == (D.nodeAt node).address) = some i := by
  rw [← hi]
  apply list_find_unique _ _ _ (List.mem_finRange i)
  intro j
  rw [beq_iff_eq]
  exact ⟨fun he => D.members_address_injective t he, fun he => congrArg
    (fun z : Fin (D.levelLayout t).count => ((D.Members t).get z).address) he⟩

def nodeOmissionKeys (t : ℕ) (node : D.SelectionNode) (i : Fin (D.levelLayout t).count) :
    List (List ℕ) :=
  (D.grids node).flatMap fun g => (D.matchings node).map fun matching =>
    [i.val, 2] ++ g.code ++
      ((gridCellOrder (D.schedule.B M node.2.round)).filter
        fun p => decide (p ∈ matching.val)).flatMap (fun (x, y) => [x.val, y.val])

theorem nodeOmissions_eq_map {t : ℕ} {node : D.SelectionNode} {i : Fin (D.levelLayout t).count}
    (hi : (D.Members t).get i = D.nodeAt node) :
    (D.nodeOmissions t node).toList = (D.nodeOmissionKeys t node i).map (D.Keys t).idxOf := by
  unfold nodeOmissions
  dsimp only
  erw [D.omission_member_find hi]
  simp only [Option.elim, List.toList_toArray, nodeOmissionKeys, List.map_flatMap, List.map_map, Function.comp_def]

private theorem nodeOmissionKeys_tag {t : ℕ} {node : D.SelectionNode} {i : Fin (D.levelLayout t).count}
    {key : List ℕ} (hk : key ∈ D.nodeOmissionKeys t node i) :
    key[0]? = some i.val ∧ omissionKey key = true := by
  obtain ⟨g, _, h⟩ := List.mem_flatMap.mp hk
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp h
  simp [omissionKey]

theorem nodeOmissions_size {t : ℕ} {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t) :
    (D.nodeOmissions t node).size = (D.grids node).length * (D.matchings node).length := by
  obtain ⟨i, hi⟩ := D.selectionNode_member hn
  rw [← Array.length_toList, D.nodeOmissions_eq_map hi, List.length_map, nodeOmissionKeys, List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]


private def privateKeys (i : ℕ) (node : ForestNodeShape k M roots pBits) (v : Step k) :
    List (List ℕ) :=
  let B := D.schedule.B M v.round
  let addr := D.addresses node.address.root v.round
  let P := roundPartition (M := M) D.schedule v
  (gridOrder node.shape addr B).flatMap fun g => P.matchingOrder.map fun C =>
    [i, 2] ++ g.code ++ ((gridCellOrder B).filter fun p => decide (p ∈ C)).flatMap
      (fun (x, y) => [x.val, y.val])

def memberPrivateKeys (t : ℕ) (i : Fin (D.levelLayout t).count)
    (h : ((D.levelLayout t).round i).val + 1 < k) : List (List ℕ) :=
  let L := D.levelLayout t
  let v := RealisationLayout.asStep (L.round i) h
  ((gridOrder (L.shape i) (D.levelAddresses t i v.round) (L.width i)).flatMap fun g =>
    (partition (L.width i) (D.schedule.r M v)).matchingOrder.map (L.sumKey i g))

private theorem memberPrivateKeys_eq (t : ℕ) (i : Fin (D.levelLayout t).count)
    (h : ((D.levelLayout t).round i).val + 1 < k) :
    D.memberPrivateKeys t i h = D.privateKeys i.val ((D.Members t).get i)
      (RealisationLayout.asStep ((D.levelLayout t).round i) h) := rfl

theorem nodeOmissionKeys_eq_member {t : ℕ} {node : D.SelectionNode}
    (hn : node ∈ D.selectionNodes t) {i : Fin (D.levelLayout t).count}
    (hi : (D.Members t).get i = D.nodeAt node)
    (h : ((D.levelLayout t).round i).val + 1 < k) :
    D.nodeOmissionKeys t node i = D.memberPrivateKeys t i h := by
  have hr : ((D.Members t).get i).round = node.2.round :=
    (congrArg ForestNodeShape.round hi).trans (D.selectionNode_data hn).2.1
  have hv : RealisationLayout.asStep ((D.levelLayout t).round i) h = node.2 :=
    Fin.ext (congrArg (fun v : Fin k => v.val) hr)
  rw [D.memberPrivateKeys_eq, hv, hi]
  unfold nodeOmissionKeys grids matchings selectorNodeGridOrder selectorNodeMatchingOrder privateKeys nodeAddresses
  dsimp only
  apply List.flatMap_congr
  intro g hg
  rw [List.map_map]
  simp only [Function.comp_def]
  exact List.attach_map_val (f := fun C =>
    [i.val, 2] ++ g.code ++ ((gridCellOrder (D.schedule.B M node.2.round)).filter
      fun p => decide (p ∈ C)).flatMap (fun p => [p.1.val, p.2.val]))

private theorem memberPrivateKeys_nodup (t : ℕ) (i : Fin (D.levelLayout t).count)
    (h : ((D.levelLayout t).round i).val + 1 < k) : (D.memberPrivateKeys t i h).Nodup := by
  unfold memberPrivateKeys
  dsimp only
  refine List.nodup_flatMap.mpr ⟨?_, (gridOrder_nodup _ _ _).imp ?_⟩
  · intro g _
    exact (partition_matchingOrder_nodup _ _).map (fun C C' he => (sumKey_pair_eq he).2)
  · intro g g' hgg key hg hg'
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨C', _, he⟩ := List.mem_map.mp hg'
    exact hgg (sumKey_pair_eq he.symm).1

private theorem memberPrivateKeys_mem_iff {t : ℕ} {key : List ℕ} :
    key ∈ D.Keys t ∧ omissionKey key = true ↔
      ∃ i : Fin (D.levelLayout t).count, ∃ h : ((D.levelLayout t).round i).val + 1 < k,
        key ∈ D.memberPrivateKeys t i h := by
  let L := D.levelLayout t
  let a := D.levelAddresses t
  have htag {i : Fin L.count} {v : Step k} {g : Grid (L.shape i) (a i v.round) (L.width i)}
      {C : Finset (GridCell (L.width i))} : omissionKey (L.sumKey i g C) = true := rfl
  constructor
  · rintro ⟨hkey, ht⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hkey
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hi with he | he
    · rw [he] at ht
      contradiction
    · by_cases h : (L.round i).val + 1 < k
      · rw [dite_eq_left h] at he
        rcases List.mem_append.mp he with hd | hp
        · obtain ⟨cell, _, heq⟩ := List.mem_map.mp hd
          rw [← heq] at ht
          contradiction
        · obtain ⟨g, hg, hh⟩ := List.mem_flatMap.mp hp
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hh
          exact ⟨i, h, List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨C, hC, rfl⟩⟩⟩
      · rw [dite_eq_right h] at he
        obtain ⟨z, _, heq⟩ := List.mem_map.mp he
        rw [← heq] at ht
        contradiction
  · rintro ⟨i, h, hkey⟩
    obtain ⟨g, hg, hh⟩ := List.mem_flatMap.mp hkey
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hh
    refine ⟨?_, htag⟩
    let v := RealisationLayout.asStep (L.round i) h
    let r : L.Recipe m := (L.sumKey i g C, fun E =>
      privateSum (ν := v)
        (RealisationLayout.alignRound (L.state E i) (RealisationLayout.asStep_round (L.round i) h).symm)
        (a i) g C)
    apply List.mem_map.mpr
    refine ⟨r, List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩, rfl⟩
    rw [dite_eq_left h]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨g, hg, List.mem_map.mpr ⟨C, hC, rfl⟩⟩)

private theorem selectionNode_of_key {t : ℕ} {key : List ℕ}
    {i : Fin (D.levelLayout t).count} {h : ((D.levelLayout t).round i).val + 1 < k}
    (hk : key ∈ D.memberPrivateKeys t i h) :
    ∃ node ∈ D.selectionNodes t, (D.Members t).get i = D.nodeAt node ∧
      key ∈ D.nodeOmissionKeys t node i := by
  let y := (D.Members t).get i
  let v := RealisationLayout.asStep ((D.levelLayout t).round i) h
  have hy : y ∈ D.Members t := List.get_mem ..
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hy
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
  let node : D.SelectionNode := (j, v)
  have hy' : D.nodeAt node = y := hj
  have hz : 0 < privateSumCount D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape := by
    obtain ⟨g, hg, hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨C, hC, _⟩ := List.mem_map.mp hh
    change 0 < privateSumCount D.schedule v (D.addresses (D.nodeAt node).address.root) (D.nodeAt node).shape
    rw [hy']
    apply Nat.mul_pos
    · exact Finset.card_pos.mpr ⟨g, Finset.mem_univ _⟩
    · exact Finset.card_pos.mpr ⟨C, List.mem_toFinset.mpr hC⟩
  have hn : node ∈ D.selectionNodes t := by
    apply D.selectionNode_of_data t node
    exact ⟨by rw [hy']; exact of_decide_eq_true ht,
      (congrArg ForestNodeShape.round hy').trans (RealisationLayout.asStep_round _ h).symm, hz⟩
  exact ⟨node, hn, hy'.symm, (D.nodeOmissionKeys_eq_member hn hy'.symm h).symm ▸ hk⟩


private theorem nodeOmissionKeys_good {t : ℕ} {node : D.SelectionNode}
    (hn : node ∈ D.selectionNodes t) {i : Fin (D.levelLayout t).count}
    (hi : (D.Members t).get i = D.nodeAt node) :
    (D.nodeOmissionKeys t node i).Nodup ∧
      ∀ key ∈ D.nodeOmissionKeys t node i, key ∈ D.Keys t ∧ omissionKey key = true := by
  have hr : (D.levelLayout t).round i = node.2.round :=
    (congrArg ForestNodeShape.round hi).trans (D.selectionNode_data hn).2.1
  have h : ((D.levelLayout t).round i).val + 1 < k := by
    rw [hr]
    exact node.2.next.isLt
  rw [D.nodeOmissionKeys_eq_member hn hi h]
  exact ⟨D.memberPrivateKeys_nodup t i h, fun _ hk => D.memberPrivateKeys_mem_iff.mpr ⟨i, h, hk⟩⟩

private theorem nodeAt_injective {t : ℕ} {u v : D.SelectionNode}
    (hu : u ∈ D.selectionNodes t) (hv : v ∈ D.selectionNodes t)
    (he : D.nodeAt u = D.nodeAt v) : u = v := by
  have hup := D.selectionNode_data hu
  have hvp := D.selectionNode_data hv
  apply Prod.ext
  · let fs := D.forestShapes.map ForestNodeShape.address
    let i : Fin fs.length := ⟨u.1.val, by rw [List.length_map]; exact u.1.isLt⟩
    let j : Fin fs.length := ⟨v.1.val, by rw [List.length_map]; exact v.1.isLt⟩
    have hx : fs.get i = fs.get j := by
      simp only [fs, List.get_eq_getElem, List.getElem_map, i, j]
      exact congrArg ForestNodeShape.address he
    exact Fin.ext (congrArg (fun x : Fin fs.length => x.val)
      (D.forestShapes_address_nodup.injective_get hx))
  · apply Fin.ext
    exact congrArg (fun x : Fin k => x.val)
      (hup.2.1.symm.trans ((congrArg ForestNodeShape.round he).trans hvp.2.1))

private theorem omissionIndices_nodup (t : ℕ) :
    ((D.selectionNodes t).flatMap fun node => (D.nodeOmissions t node).toList).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, (D.selectionNodes_nodup t).imp_of_mem ?_⟩
  · intro node hn
    obtain ⟨i, hi⟩ := D.selectionNode_member hn
    have hg := D.nodeOmissionKeys_good hn hi
    rw [D.nodeOmissions_eq_map hi]
    exact hg.1.map_on fun a ha b _ hab => (List.idxOf_inj (hg.2 a ha).1).mp hab
  · intro u v hu hv hne j hj hj'
    dsimp only at hj hj'
    obtain ⟨i, hi⟩ := D.selectionNode_member hu
    obtain ⟨i', hi'⟩ := D.selectionNode_member hv
    rw [D.nodeOmissions_eq_map hi] at hj
    rw [D.nodeOmissions_eq_map hi'] at hj'
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hj
    obtain ⟨key', hk', he⟩ := List.mem_map.mp hj'
    have hh := (List.idxOf_inj ((D.nodeOmissionKeys_good hv hi').2 key' hk').1).mp he
    have hi_eq : i' = i := Fin.ext (Option.some.inj
      (((D.nodeOmissionKeys_tag hk').1).symm.trans
        ((congrArg (fun l : List ℕ => l[0]?) hh).trans (D.nodeOmissionKeys_tag hk).1)))
    subst i'
    exact hne (D.nodeAt_injective hu hv (hi.symm.trans hi'))

private theorem keys_length {t : ℕ} (hD : D.direct ≠ true) :
    (D.Keys t).length = D.rawSecondCount t := by
  simp only [Keys, rawSecondCount, ite_eq_right hD, RealisationLayout.secondCount, List.length_map]

private theorem secondKey_of_index {t : ℕ} (hD : D.direct ≠ true) (j : Fin (D.rawSecondCount t)) :
    D.secondKey t j = (D.Keys t).get (Fin.cast (D.keys_length hD).symm j) := by
  unfold secondKey
  rw [dite_eq_right hD]
  simp only [Keys, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

theorem selectionNode_direct_false {t : ℕ} {node : D.SelectionNode}
    (_hn : node ∈ D.selectionNodes t) : D.direct ≠ true := by
  intro hD
  have hh := node.1.isLt
  simp [forestShapes, hD] at hh

private theorem omitted_iff_nodeIndex (t j : ℕ) :
    (∃ node ∈ D.selectionNodes t, j ∈ (D.nodeOmissions t node).toList) ↔
      ∃ hj : j < D.rawSecondCount t, omissionKey (D.secondKey t ⟨j, hj⟩) = true := by
  constructor
  · rintro ⟨node, hn, hj⟩
    obtain ⟨i, hi⟩ := D.selectionNode_member hn
    rw [D.nodeOmissions_eq_map hi] at hj
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hj
    have hD := D.selectionNode_direct_false hn
    have hkey := (D.nodeOmissionKeys_good hn hi).2 key hk
    have hidx := List.idxOf_lt_length_iff.mpr hkey.1
    refine ⟨(D.keys_length hD) ▸ hidx, ?_⟩
    rw [D.secondKey_of_index hD]
    exact (congrArg omissionKey (List.idxOf_get hidx)).trans hkey.2
  · rintro ⟨hj, hkey⟩
    have hD : D.direct ≠ true := by
      intro hh
      unfold secondKey at hkey
      rw [dite_eq_left hh] at hkey
      contradiction
    let j' : Fin (D.Keys t).length := Fin.cast (D.keys_length hD).symm ⟨j, hj⟩
    let key := (D.Keys t).get j'
    have htag : omissionKey key = true := (congrArg omissionKey (D.secondKey_of_index hD ⟨j, hj⟩)).symm.trans hkey
    obtain ⟨i, h, hki⟩ := D.memberPrivateKeys_mem_iff.mp ⟨List.get_mem .., htag⟩
    obtain ⟨node, hn, hi, hk⟩ := D.selectionNode_of_key hki
    refine ⟨node, hn, ?_⟩
    rw [D.nodeOmissions_eq_map hi]
    exact List.mem_map.mpr ⟨key, hk, (D.keys_nodup t).idxOf_getElem j j'.isLt⟩

private theorem emitSelectors_omissions (F : def_pairing) (κ ellP t : ℕ)
    (nodes : List D.SelectionNode) (offsets : Offsets) :
    (D.emitSelectors F κ ellP t nodes offsets).flatMap (fun S => S.omissions.toList) =
      nodes.flatMap (fun n => (D.nodeOmissions t n).toList) := by
  induction nodes generalizing offsets with
  | nil => rfl
  | cons n ns ih =>
    simp only [emitSelectors, List.flatMap_cons, nodeInstructions]
    rw [ih]

private theorem selectorInstructions_omissions (F : def_pairing) (κ ellP t start : ℕ) :
    ((D.selectorInstructions F κ ellP t start).1.flatMap fun S => S.omissions.toList) =
      (D.selectionNodes t).flatMap fun n => (D.nodeOmissions t n).toList := by
  rw [(D.selectorInstructions_emit F κ ellP t start).1]
  exact D.emitSelectors_omissions F κ ellP t _ _

private theorem instruction_isOmitted (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (lits : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) (j : ℕ) :
    (D.instructionList F κ ellP prefixWidth lits candidates).isOmitted t j = true ↔
      ∃ hj : j < D.rawSecondCount t.val, omissionKey (D.secondKey t.val ⟨j, hj⟩) = true := by
  unfold InstructionList.isOmitted instructionList secondProducts
  dsimp only
  rw [List.getElem?_toArray, List.getElem?_ofFn]
  by_cases hj : j < D.rawSecondCount t.val
  · rw [dite_eq_left hj]
    unfold listProducts
    dsimp only
    rw [List.getElem?_toArray, List.getElem?_ofFn, dite_eq_left hj]
    split <;> simp_all
  · rw [dite_eq_right hj]
    simp [hj]

theorem instructionOmissions (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (lits : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) :
    let ins := D.instructionList F κ ellP prefixWidth lits candidates
    let level := ins.levels t
    (∀ j : Fin (D.rawSecondCount t.val),
      ins.isOmitted t j.val = omissionKey (D.secondKey t.val j)) ∧
    (∀ j, ins.isOmitted t j = level.selectors.any (fun S => S.omissions.contains j)) ∧
    (∀ S ∈ level.selectors, S.omissions.size = S.triples) ∧
    (level.selectors.flatMap fun S => S.omissions.toList).Nodup := by
  let ins := D.instructionList F κ ellP prefixWidth lits candidates
  let level := ins.levels t
  have he : level.selectors = (D.selectorInstructions F κ ellP t.val (level.rowStart + 6 * ellP)).1 :=
    D.level_selectors F κ ellP prefixWidth lits candidates t
  have hf : (level.selectors.flatMap fun S => S.omissions.toList) =
      (D.selectionNodes t.val).flatMap (fun n => (D.nodeOmissions t.val n).toList) := by
    rw [he, D.selectorInstructions_omissions]
  refine ⟨?_, ?_, ?_, hf ▸ D.omissionIndices_nodup t.val⟩
  · intro j
    exact Bool.eq_iff_iff.mpr ((D.instruction_isOmitted F κ ellP prefixWidth lits candidates t j.val).trans
      ⟨fun h => h.choose_spec, fun h => ⟨j.isLt, h⟩⟩)
  · intro j
    apply Bool.eq_iff_iff.mpr
    rw [D.instruction_isOmitted, ← D.omitted_iff_nodeIndex, ← List.mem_flatMap, ← hf]
    simp only [List.mem_flatMap, List.any_eq_true, Array.contains_iff_mem, Array.mem_def]
    exact Iff.rfl
  · intro S hS
    have h : S ∈ (D.selectorInstructions F κ ellP t.val (level.rowStart + 6 * ellP)).1 := he ▸ hS
    obtain ⟨n, hn, offsets, rfl⟩ := D.selectorInstructions_mem F κ ellP t.val _ S h
    exact D.nodeOmissions_size hn

end DescentPlan

end Obfuscation.FE1

end
