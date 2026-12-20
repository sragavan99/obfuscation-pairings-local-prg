module

public import Obfuscation.Lib.FE1.OrderSelectorSums
public import Obfuscation.Lib.FE1.OrderSelectorEntries
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Lib.Bilinear.ForestStructure

/-!
Outside Lean: Lean's list search and lookup laws (`List.findIdx_eq`,
`List.findSome?_eq_none_iff`) and Mathlib's `ZMod.val_natCast_of_lt`.

Checks that each weighted forest invocation in lem:order reads precisely the
repaired matrix and column scalars in its native selector tape.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

private theorem emitSelectors_map_node (F : def_pairing) (κ ellP t : ℕ)
    (nodes : List D.SelectionNode) (offsets : Offsets) :
    (D.emitSelectors F κ ellP t nodes offsets).map SelectionInstructions.node =
      nodes.map fun n => n.1.val := by
  induction nodes generalizing offsets with
  | nil => rfl
  | cons node nodes ih =>
    unfold emitSelectors
    rw [List.map_cons, ih, List.map_cons]
    rfl

theorem selectorInstructions_nodes_nodup (F : def_pairing) (κ ellP t start : ℕ) :
    ((D.selectorInstructions F κ ellP t start).1.map SelectionInstructions.node).Nodup := by
  rw [(D.selectorInstructions_emit F κ ellP t start).1, D.emitSelectors_map_node]
  change ((D.selectionNodes t).map (Fin.val ∘ Prod.fst)).Nodup
  rw [← List.map_map]
  exact (D.selectionNodes_nodup_indices t).map Fin.val_injective

@[expose] def nodeSelectorTape {F : def_pairing} {κ t : ℕ} {old next : F.Desc κ}
    (node : D.SelectionNode) (offsets : Offsets)
    (tape : SelectorCoins F κ old next (D.nodeInstructions t node offsets).matchingCap
      (Fin (D.grids node).length) (Fin (D.matchings node).length)) :
    SelectorCoins F κ old next (D.schedule.r M node.2)
      (SelectorNodeGrid D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape)
      (SelectorNodeMatching M D.schedule node.2) where
  shifts pair := tape.shifts ((D.selectionGridEquiv node).symm pair.1,
    (D.selectionMatchingEquiv node).symm pair.2)
  rawMatrix bit grid digit := tape.rawMatrix bit ((D.selectionGridEquiv node).symm grid) digit
  rawColumn bit matching digit := tape.rawColumn bit ((D.selectionMatchingEquiv node).symm matching) digit
  masks pair := tape.masks ((D.selectionGridEquiv node).symm pair.1,
    (D.selectionMatchingEquiv node).symm pair.2)

private theorem findIdx_get_eq {A B : Type} [DecidableEq B] {xs : List A} {p : A → B}
    (hn : (xs.map p).Nodup) (i : Fin xs.length) :
    xs.findIdx (fun x => decide (p x = p (xs.get i))) = i.val := by
  apply (List.findIdx_eq i.isLt).mpr
  refine ⟨decide_eq_true rfl, ?_⟩
  intro j hj
  apply decide_eq_false
  intro h
  have hj' := hj.trans i.isLt
  have he := (List.inj_on_of_nodup_map hn) (List.getElem_mem hj') (List.get_mem xs i) h
  exact (Nat.ne_of_lt hj) (hn.of_map p |>.getElem_inj.mp he)

theorem find_grid_code (node : D.SelectionNode)
    (grid : SelectorNodeGrid D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape) :
    (D.grids node).findIdx (fun g => g.code == grid.code) =
      ((D.selectionGridEquiv node).symm grid).val := by
  let i := (D.selectionGridEquiv node).symm grid
  have hg : (D.grids node).get i = grid :=
    (D.selectionGridEquiv_val node i).symm.trans ((D.selectionGridEquiv node).apply_symm_apply grid)
  have hn := (selectorNodeGridOrder_nodup D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape).map
    (grid_code_injective (D.nodeAt node).shape (D.nodeAddresses node node.2.round))
  have he := findIdx_get_eq (xs := D.grids node) (p := Grid.code) hn i
  rw [hg] at he
  simpa only [beq_eq_decide] using he

theorem find_matching (node : D.SelectionNode) (matching : SelectorNodeMatching M D.schedule node.2) :
    (D.matchings node).findIdx (fun c => decide (c = matching)) =
      ((D.selectionMatchingEquiv node).symm matching).val := by
  let i := (D.selectionMatchingEquiv node).symm matching
  have hm : (D.matchings node).get i = matching :=
    (D.selectionMatchingEquiv_val node i).symm.trans ((D.selectionMatchingEquiv node).apply_symm_apply matching)
  have hn := (selectorNodeMatchingOrder_nodup M D.schedule node.2).map (f := id) Function.injective_id
  have he := findIdx_get_eq (xs := D.matchings node) (p := id) hn i
  rw [hm] at he
  exact he

theorem find_shape_address (node : D.SelectionNode)
    (hn : (D.forestShapes.map ForestNodeShape.address).Nodup) :
    D.forestShapes.findIdx (fun x => decide (x.address = (D.nodeAt node).address)) = node.1.val :=
  findIdx_get_eq hn node.1

theorem forestShapes_address_nodup_of_selected {t : ℕ} {node : D.SelectionNode}
    (hn : node ∈ D.selectionNodes t) : (D.forestShapes.map ForestNodeShape.address).Nodup := by
  let arrays : Fin roots → Arrays k M m := fun _ _ _ _ => 0
  let weights : D.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
  have same := D.numericalForest_shape_eq (weights := weights) (arrays := arrays)
    (Bool.eq_false_iff.mpr (D.selectionNode_direct_false hn))
  rw [← same, forestPublicShape, List.map_map]
  exact descentForest_address_nodup D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays

end DescentPlan

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

theorem selectorAt_node (H : OrderHonestState S)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (old : Fin C.levels) (node : SelectionInstructions)
    (hn : node ∈ (S.plan.instructions.levels old).selectors) :
    H.encryption.selectorAt node.node = some (old, node) := by
  let D := S.plan.descent
  have hSame : H.encryption.pk.instructions = S.plan.instructions :=
    congrArg PublicKey.instructions H.publicKey_eq
  let selectors := fun t => (S.plan.instructions.levels t).selectors
  let f := fun t => ((selectors t).find? fun x => x.node == node.node).map (t, ·)
  have hNodup : ((selectors old).map SelectionInstructions.node).Nodup := by
    unfold selectors
    rw [hPlan]
    exact (publicPlan C I (C.rows I S.wirings) S.hk).descent.selectorInstructions_nodes_nodup
      C.pairing (C.groupIndex I) (C.scalarTapeWidth I) old.val _
  have hOld : (selectors old).find? (fun x => x.node == node.node) = some node := by
    apply list_find_unique_on _ _ _ hn
    intro x hx
    rw [beq_iff_eq]
    exact ⟨fun he => List.inj_on_of_nodup_map hNodup hx hn he, fun he => congrArg SelectionInstructions.node he⟩
  have hAt : f old = some (old, node) := by simp only [f, hOld, Option.map_some]
  obtain ⟨sel, hSel, offsets, hNode⟩ := planSelector_node hPlan hn
  unfold EncryptionState.selectorAt
  rw [hSame]
  change (List.finRange C.levels).findSome? f = _
  cases h : (List.finRange C.levels).findSome? f with
  | none =>
    have hNone := List.findSome?_eq_none_iff.mp h old (List.mem_finRange _)
    rw [hAt] at hNone
    cases hNone
  | some z =>
    obtain ⟨t, _, hEq⟩ := List.exists_of_findSome?_eq_some h
    unfold f at hEq
    cases hx : (selectors t).find? (fun x => x.node == node.node) with
    | none => simp [hx] at hEq
    | some found =>
      have hmem := List.mem_of_find?_eq_some hx
      have hval : found.node = node.node := beq_iff_eq.mp
        (List.find?_some (p := fun (x : SelectionInstructions) => x.node == node.node) hx)
      obtain ⟨sel', hSel', offsets', hNode'⟩ := planSelector_node hPlan hmem
      rw [hNode', hNode] at hval
      have hOrdinal : sel'.1 = sel.1 := Fin.ext hval
      have hLevelEq : t = old := Fin.ext ((D.selectionNode_data hSel').1.symm.trans
        ((congrArg (fun i => (D.forestShapes.get i).address.level) hOrdinal).trans (D.selectionNode_data hSel).1))
      subst t
      exact hEq.symm.trans hAt

end OrderHonestState

private theorem encodedScalar_val {F : def_pairing} {κ : ℕ} {d : F.Desc κ}
    (a : (EncodedGroup.ofDescription F κ d).Scalar) :
    (EncodedGroup.scalarEquiv F κ d a).val = a.val := by
  rw [← EncodedGroup.scalarEquiv_valCast]
  apply ZMod.val_natCast_of_lt
  change a.val < F.order κ d
  have hOrder := EncodedGroup.ofDescription_order F κ d
  rw [← hOrder]
  let : NeZero (EncodedGroup.ofDescription F κ d).order := ⟨by
    rw [hOrder]
    exact Nat.ne_of_gt ((by decide : 0 < 2).trans_le ((F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d)))⟩
  exact a.val_lt

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

private theorem weight_grid_of_hit (H : OrderHonestState S) (old next : Fin C.levels)
    (hNext : old.val + 1 = next.val) (node : SelectionInstructions)
    (hAt : H.encryption.selectorAt node.node = some (old, node))
    (slot : SelectorInvocation C.pairing (C.groupIndex I) node.matchingCap)
    (grid : Fin node.grids) (bit : ℕ) :
    H.encryption.weight node.node
      (selectorInvocationEquiv C.pairing (C.groupIndex I) node.matchingCap slot).val grid.val bit true =
      ((H.selectorTape old next node).matrix slot.2.1 grid slot.1.1 slot.2.2.1 slot.2.2.2).val.testBit bit := by
  let F := C.pairing
  let κ := C.groupIndex I
  let index := selectorInvocationEquiv F κ node.matchingCap
  let words := node.selectorDrawWords F κ (C.scalarTapeWidth I) H.encryption.tape
  have hLt : old.val + 1 < C.levels := hNext.symm ▸ next.isLt
  have he : (⟨old.val + 1, hLt⟩ : Fin C.levels) = next := Fin.ext hNext
  unfold EncryptionState.weight
  simp only [hAt, bind, Option.bind_some, pure, dite_eq_left hLt, ↓reduceIte, dite_eq_left grid.isLt]
  rw [dite_eq_left (index slot).isLt, Option.getD_some, he]
  change (words.encodedGridWeight (H.encryption.pk.quad next).group (index.symm (index slot)) grid).val.testBit bit = _
  rw [Equiv.symm_apply_apply]
  let op := fun group : EncodedGroup F κ => (words.encodedGridWeight group slot grid).val.testBit bit
  change op (H.encryption.pk.quad next).group = _
  rw [H.encodedGroup_eq next]
  unfold op SelectorDrawWords.encodedGridWeight
  rcases slot with ⟨guess, payload, out, inner⟩
  simp only
  have h := words.encodedMatrix_toCoins (old := S.groups old) (next := S.groups next)
    payload grid guess.1 out inner
  change _ = ((words.toCoins (S.groups old) (S.groups next)).matrix payload grid guess.1 out inner).val.testBit bit
  rw [← h, encodedScalar_val]

private theorem weight_matching_of_hit (H : OrderHonestState S) (old next : Fin C.levels)
    (hNext : old.val + 1 = next.val) (node : SelectionInstructions)
    (hAt : H.encryption.selectorAt node.node = some (old, node))
    (slot : SelectorInvocation C.pairing (C.groupIndex I) node.matchingCap)
    (matching : Fin node.matchings) (bit : ℕ) :
    H.encryption.weight node.node
      (selectorInvocationEquiv C.pairing (C.groupIndex I) node.matchingCap slot).val matching.val bit false =
      ((H.selectorTape old next node).column slot.2.1 matching slot.1.2 slot.2.2.2).val.testBit bit := by
  let F := C.pairing
  let κ := C.groupIndex I
  let index := selectorInvocationEquiv F κ node.matchingCap
  let words := node.selectorDrawWords F κ (C.scalarTapeWidth I) H.encryption.tape
  have hLt : old.val + 1 < C.levels := hNext.symm ▸ next.isLt
  have he : (⟨old.val + 1, hLt⟩ : Fin C.levels) = next := Fin.ext hNext
  unfold EncryptionState.weight
  simp only [hAt, bind, Option.bind_some, pure, dite_eq_left hLt,
    Bool.false_eq_true, ite_false, dite_eq_left matching.isLt]
  rw [dite_eq_left (index slot).isLt, Option.getD_some, he]
  change (words.encodedMatchingWeight (H.encryption.pk.quad next).group
    (index.symm (index slot)) matching).val.testBit bit = _
  rw [Equiv.symm_apply_apply]
  let op := fun group : EncodedGroup F κ => (words.encodedMatchingWeight group slot matching).val.testBit bit
  change op (H.encryption.pk.quad next).group = _
  rw [H.encodedGroup_eq next]
  unfold op SelectorDrawWords.encodedMatchingWeight
  rcases slot with ⟨guess, payload, out, inner⟩
  simp only
  have h := words.encodedColumn_toCoins (old := S.groups old) (next := S.groups next)
    payload matching guess.2 inner
  change _ = ((words.toCoins (S.groups old) (S.groups next)).column payload matching guess.2 inner).val.testBit bit
  rw [← h, encodedScalar_val]

private theorem weightInvocation_ext {k M m pBits : ℕ} {s : Schedule k} {ν : Step k}
    {a : Addresses k M m} {sh : Shape M} {x y : WeightInvocation s ν a sh pBits}
    (hg : x.grid = y.grid) (hc : x.matching = y.matching) : x = y := by
  cases x
  cases y
  cases hg
  cases hc
  rfl

theorem probeWeights_selectorTape (H : OrderHonestState S)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (old next : Fin C.levels) (hNext : old.val + 1 = next.val)
    (sel : S.plan.descent.SelectionNode) (hSel : sel ∈ S.plan.descent.selectionNodes old.val)
    (offsets : DescentPlan.Offsets)
    (hn : S.plan.descent.nodeInstructions old.val sel offsets ∈ (S.plan.instructions.levels old).selectors)
    (hP : C.pairing.order (C.groupIndex I) (S.groups next) < 2 ^ C.orderBits I)
    (index : Fin (invocationCount S.plan.descent.schedule (S.plan.descent.nodeAddresses sel)
      S.plan.descent.rule sel.2 (S.plan.descent.nodeAt sel).shape))
    (slot : SelectorInvocation C.pairing (C.groupIndex I)
      (S.plan.descent.schedule.r (C.matrixSide I) sel.2))
    (hIndex : index.val = (selectorInvocationEquiv C.pairing (C.groupIndex I) _ slot).val) :
    let D := S.plan.descent
    let node := D.nodeInstructions old.val sel offsets
    let sh := D.nodeAt sel
    D.probeWeights H.encryption.readPointer sh.address sel.2 sh.shape index =
      selectorWeightInvocation D.schedule sel.2 (D.nodeAddresses sel) sh.shape
        (D.nodeSelectorTape sel offsets (H.selectorTape old next node)) hP slot := by
  let D := S.plan.descent
  let F := C.pairing
  let κ := C.groupIndex I
  let node := D.nodeInstructions old.val sel offsets
  let sh := D.nodeAt sel
  let tape := H.selectorTape old next node
  let ie := selectorInvocationEquiv F κ node.matchingCap
  let nodeId := D.forestShapes.findIdx (fun x => decide (x.address = sh.address))
  have hAt := H.selectorAt_node hPlan old node hn
  have hId : nodeId = node.node :=
    D.find_shape_address sel (D.forestShapes_address_nodup_of_selected hSel)
  rcases slot with ⟨guess, payload, out, inner⟩
  let slot : SelectorInvocation F κ node.matchingCap := (guess, payload, out, inner)
  change index.val = (ie slot).val at hIndex
  change D.probeWeights H.encryption.readPointer sh.address sel.2 sh.shape index =
    selectorWeightInvocation D.schedule sel.2 (D.nodeAddresses sel) sh.shape
      (D.nodeSelectorTape sel offsets tape) hP slot
  apply weightInvocation_ext
  · funext g
    let g' := (D.selectionGridEquiv sel).symm g
    let ord := (D.grids sel).findIdx (fun x => x.code == g.code)
    let value := (tape.matrix payload g' guess.1 out inner).val
    have hOrd : ord = g'.val := D.find_grid_code sel g
    have hp : value < 2 ^ C.orderBits I :=
      (selectorWeightInvocation D.schedule sel.2 (D.nodeAddresses sel) sh.shape
        (D.nodeSelectorTape sel offsets tape) hP slot |>.grid g).isLt
    change Cslib.BitString.equivFin _ (fun i => H.encryption.weight nodeId index.val ord i.val true) = ⟨value, hp⟩
    rw [hId, hIndex, hOrd]
    have read : (fun i : Fin (C.orderBits I) =>
        H.encryption.weight node.node (ie slot).val g'.val i.val true) =
        pairingNatWord (C.orderBits I) value :=
      funext fun i => H.weight_grid_of_hit old next hNext node hAt slot g' i.val
    rw [read]
    exact Fin.ext (natWord_value hp)
  · funext c
    let c' := (D.selectionMatchingEquiv sel).symm c
    let ord := (D.matchings sel).findIdx (fun x => decide (x = c))
    let value := (tape.column payload c' guess.2 inner).val
    have hOrd : ord = c'.val := D.find_matching sel c
    have hp : value < 2 ^ C.orderBits I :=
      (selectorWeightInvocation D.schedule sel.2 (D.nodeAddresses sel) sh.shape
        (D.nodeSelectorTape sel offsets tape) hP slot |>.matching c).isLt
    change Cslib.BitString.equivFin _ (fun i => H.encryption.weight nodeId index.val ord i.val false) = ⟨value, hp⟩
    rw [hId, hIndex, hOrd]
    have read : (fun i : Fin (C.orderBits I) =>
        H.encryption.weight node.node (ie slot).val c'.val i.val false) =
        pairingNatWord (C.orderBits I) value :=
      funext fun i => H.weight_matching_of_hit old next hNext node hAt slot c' i.val
    rw [read]
    exact Fin.ext (natWord_value hp)

end OrderHonestState

end Obfuscation.FE1

end
