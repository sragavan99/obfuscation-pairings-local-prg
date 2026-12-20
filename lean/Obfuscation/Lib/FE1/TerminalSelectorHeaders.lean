module

public import Obfuscation.Lib.FE1.TerminalLevelKeys
public import Obfuscation.Lib.FE1.InstructionOmissions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Obfuscation.Defs.Bilinear.PartitionEncoding
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time `idxOfWithInput`, `zipIdx`,
`mapWithInput`, `flatMapWithInput`, and unary arithmetic. Mathlib's
`List.Nodup.map_on` and `List.Nodup.idxOf_getElem`.
Checks the live forest selector ordinals, capacities, grid and matching
counts, and their omission positions in the level's second list.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalSelectorHeader := (ℕ × ℕ × ℕ × ℕ) × List ℕ
abbrev TerminalSelectorHeaderEncoding := encProd
  (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) (encList encUnary)

def terminalSelectorHeader (S : SelectionInstructions) : TerminalSelectorHeader :=
  ((S.node, S.matchingCap, S.grids, S.matchings), S.omissions.toList)

def terminalIndexOf {A : Type} [DecidableEq A] (xs : List A) (a : A) : ℕ :=
  @List.idxOf A instBEqOfDecidableEq a xs

lemma terminalIndexOf_eq {A : Type} [DecidableEq A] [beq : BEq A] [LawfulBEq A]
    (xs : List A) (a : A) : terminalIndexOf xs a = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold terminalIndexOf at *
    simp only [List.idxOf_cons, ih]
    have eq : (x == a) = decide (x = a) := Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    rw [eq]
    rfl

def terminalSelectorMember (p : TerminalMemberInput) : ℕ :=
  terminalIndexOf ((terminalLevelMembers p.1).map Prod.fst) p.2.1

private theorem terminalSelectorMember_polyTime :
    ComputableInPolyTime terminalSelectorMember TerminalMemberInputEncoding encUnary := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  have hAll := terminalLevelMembers_polyTime.comp h.fst'
  have hNode := ComputableInPolyTime.fst TerminalRawNodeEncoding encUnary
  exact ComputableInPolyTime.idxOfWithInput ((ComputableInPolyTime.map hNode).comp hAll) h.snd'.fst'

abbrev TerminalGridMatchingEncoding := encProd (encList PublicGridEncoding) (encList PartitionGridEncoding)

def terminalSelectorPairs (p : TerminalMemberInput) : List PublicGrid × List (List PartitionCell) :=
  let f := terminalLiveSecondKeyInput p
  let B := f.1.2.2.2.1
  let r := f.1.2.2.2.2
  (rawPublicGrids (rawGroupedHistories f.1.2.2.1 B f.2), (partitionProgram (B, r)).2)

theorem terminalSelectorPairs_polyTime :
    ComputableInPolyTime terminalSelectorPairs TerminalMemberInputEncoding TerminalGridMatchingEncoding := by
  let h := terminalLiveSecondKeyInput_polyTime
  let hB := h.fst'.snd'.snd'.snd'.fst'
  let hR := h.fst'.snd'.snd'.snd'.snd'
  have hGrids := rawPublicGrids_polyTime.comp
    (rawGroupedHistories_polyTime.comp (h.fst'.snd'.snd'.fst'.prod (hB.prod h.snd')))
  exact hGrids.prod (partitionProgram_polyTime.comp (hB.prod hR)).snd'

def terminalSelectorOmissionKeys (p : TerminalMemberInput) : List TerminalKey :=
  let width := (terminalMemberParameters p).1
  let member := terminalSelectorMember p
  let pairs := terminalSelectorPairs p
  pairs.1.flatMap fun g => pairs.2.map (rawPrivateKey member width g)

private theorem terminalSelectorOmissionKeys_polyTime :
    ComputableInPolyTime terminalSelectorOmissionKeys TerminalMemberInputEncoding (encList TerminalKeyEncoding) := by
  let p := TerminalMemberInputEncoding
  let e := encProd p PublicGridEncoding
  let hOld := ComputableInPolyTime.fst p PublicGridEncoding
  let hEnv := ComputableInPolyTime.fst e PartitionGridEncoding
  let hMatch := ComputableInPolyTime.snd e PartitionGridEncoding
  have hPair := terminalSelectorPairs_polyTime
  have hWidth := terminalMemberParameters_polyTime.fst'
  have hMember := terminalSelectorMember_polyTime
  have hKey := rawPrivateKey_polyTime.comp
    (((hMember.comp hEnv.fst').prod ((hWidth.comp hEnv.fst').prod hEnv.snd')).prod hMatch)
  have hMatches := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalMemberInput × PublicGrid) matching =>
      rawPrivateKey (terminalSelectorMember p.1) (terminalMemberParameters p.1).1 p.2 matching)
    (hPair.snd'.comp hOld) hKey
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TerminalMemberInput) g => (terminalSelectorPairs p).2.map
      (rawPrivateKey (terminalSelectorMember p) (terminalMemberParameters p).1 g))
    hPair.fst' hMatches

def terminalCandidateHeader (levels : ℕ) (p : TerminalMemberInput) : TerminalSelectorHeader :=
  let pairs := terminalSelectorPairs p
  let keys := terminalLevelSecondKeys levels p.1
  ((p.2.2, (terminalMemberParameters p).2, pairs.1.length, pairs.2.length),
    (terminalSelectorOmissionKeys p).map (terminalIndexOf keys))

private theorem terminalCandidateHeader_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalCandidateHeader levels) TerminalMemberInputEncoding TerminalSelectorHeaderEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  let hP := ComputableInPolyTime.fst TerminalMemberInputEncoding TerminalKeyEncoding
  let hKey := ComputableInPolyTime.snd TerminalMemberInputEncoding TerminalKeyEncoding
  have hIdx : ComputableInPolyTime (fun p : TerminalMemberInput × TerminalKey =>
      terminalIndexOf (terminalLevelSecondKeys levels p.1.1) p.2)
      (encProd TerminalMemberInputEncoding TerminalKeyEncoding) encUnary :=
    ComputableInPolyTime.idxOfWithInput ((terminalLevelSecondKeys_polyTime levels).comp hP.fst') hKey
  have hOm := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalMemberInput) key => terminalIndexOf (terminalLevelSecondKeys levels p.1) key)
    terminalSelectorOmissionKeys_polyTime hIdx
  have hGrid := (ComputableInPolyTime.length_list PublicGridEncoding).comp terminalSelectorPairs_polyTime.fst'
  have hMatch := (ComputableInPolyTime.length_list PartitionGridEncoding).comp terminalSelectorPairs_polyTime.snd'
  exact (h.snd'.snd'.prod (terminalMemberParameters_polyTime.snd'.prod (hGrid.prod hMatch))).prod hOm

def terminalCandidateSelected (levels : ℕ) (p : TerminalMemberInput) : Bool :=
  let pairs := terminalSelectorPairs p
  decide (p.2.1.2.1 + 1 < levels) && (terminalNodeLevel p.2.1 == p.1.1.1) &&
    (pairs.1.length * pairs.2.length != 0)

private theorem terminalCandidateSelected_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalCandidateSelected levels) TerminalMemberInputEncoding encBool := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  have hRound := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_add' h.snd'.fst'.snd'.fst' (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const levels)
  have hLevel := ComputableInPolyTime.decide_eq' (terminalNodeLevel_polyTime.comp h.snd'.fst') h.fst'.fst'.fst'
  have hGrid := (ComputableInPolyTime.length_list PublicGridEncoding).comp terminalSelectorPairs_polyTime.fst'
  have hMatch := (ComputableInPolyTime.length_list PartitionGridEncoding).comp terminalSelectorPairs_polyTime.snd'
  have hNonzero := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_mul' hGrid hMatch) (ComputableInPolyTime.const 0))
  have hEq : (fun p : TerminalMemberInput => decide (p.2.1.2.1 + 1 < levels) &&
      decide (terminalNodeLevel p.2.1 = p.1.1.1) &&
      !decide ((terminalSelectorPairs p).1.length * (terminalSelectorPairs p).2.length = 0)) =
      terminalCandidateSelected levels := by
    funext p
    unfold terminalCandidateSelected
    have hl : decide (terminalNodeLevel p.2.1 = p.1.1.1) = (terminalNodeLevel p.2.1 == p.1.1.1) :=
      Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    have hn : decide ((terminalSelectorPairs p).1.length * (terminalSelectorPairs p).2.length = 0) =
        ((terminalSelectorPairs p).1.length * (terminalSelectorPairs p).2.length == 0) :=
      Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    rw [hl, hn]
    rfl
  rw [← hEq]
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hRound.prod hLevel)).prod hNonzero)

def terminalSelectorHeaders (levels : ℕ) (p : TerminalLevelInput) : List TerminalSelectorHeader :=
  p.2.2.zipIdx.flatMap fun node =>
    if terminalCandidateSelected levels (p, node) then [terminalCandidateHeader levels (p, node)] else []

theorem terminalSelectorHeaders_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalSelectorHeaders levels) TerminalLevelInputEncoding
      (encList TerminalSelectorHeaderEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TerminalLevelInputEncoding)
  have hNodes := (ComputableInPolyTime.zipIdx TerminalRawNodeEncoding).comp h.snd'.snd'
  have hOne := ComputableInPolyTime.cons' (terminalCandidateHeader_polyTime levels) (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.flatMapWithInput hNodes
    ((terminalCandidateSelected_polyTime levels).ite hOne (ComputableInPolyTime.const []))

theorem terminalEdgeCode_injective (n : ℕ) : Function.Injective (@terminalEdgeCode n) := by
  intro a b h
  cases a <;> cases b <;> simp only [terminalEdgeCode, List.cons.injEq, and_true] at h
  · rfl
  · omega
  · omega
  · obtain ⟨_, rfl, hg, hm⟩ := h
    congr 1
    · exact Fin.ext hg
    · exact Fin.ext hm

theorem terminalRawNode_eq_address {k M roots n : ℕ} {a b : ForestNodeShape k M roots n}
    (h : terminalRawNode a = terminalRawNode b) : a.address = b.address := by
  have root : a.address.root = b.address.root :=
    Fin.ext (congrArg (fun nd : TerminalRawNode => nd.1.1) h)
  have path : a.address.path = b.address.path :=
    (List.map_inj_right (fun x y h => terminalEdgeCode_injective n h :
      ∀ x y, terminalEdgeCode x = terminalEdgeCode y → x = y)).mp (congrArg (fun nd : TerminalRawNode => nd.1.2) h)
  have eta (c : ForestAddress roots n) : ForestAddress.mk c.root c.path = c := by cases c; rfl
  rw [← eta a.address, ← eta b.address, root, path]

private theorem terminalForestAddresses_nodup {k M m roots n : ℕ} (D : DescentPlan k M m roots n) :
    (D.forestShapes.map ForestNodeShape.address).Nodup := by
  cases h : D.direct
  · let X : Fin roots → Arrays k M m := fun _ _ _ _ => 0
    let W : D.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
    have hs : forestPublicShape (D.numericalForest W X) = D.forestShapes := by
      simp only [DescentPlan.forestShapes, h, Bool.false_eq_true, ite_false]
      exact descentForest_shape_eq D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X
    rw [← hs]
    change (((D.numericalForest W X).map ForestNode.publicShape).map ForestNodeShape.address).Nodup
    rw [List.map_map]
    exact descentForest_address_nodup D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X
  · simp [DescentPlan.forestShapes, h]

private theorem terminalLevelNodes_nodup {k M m roots n : ℕ} (D : DescentPlan k M m roots n) (t : ℕ) :
    ((D.Members t).map terminalRawNode).Nodup := by
  have hAddr : ((D.Members t).map ForestNodeShape.address).Nodup :=
    (terminalForestAddresses_nodup D).sublist ((List.filter_sublist ..).map _)
  apply hAddr.of_map ForestNodeShape.address |>.map_on
  intro a ha b hb heq
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  let xs := (D.Members t).map ForestNodeShape.address
  let ai : Fin xs.length := ⟨i.val, by simp only [xs, List.length_map]; exact i.isLt⟩
  let bj : Fin xs.length := ⟨j.val, by simp only [xs, List.length_map]; exact j.isLt⟩
  have equal : xs.get ai = xs.get bj := by
    simp only [xs, ai, bj, List.get_eq_getElem, List.getElem_map]
    change ((D.Members t).get i).address = ((D.Members t).get j).address
    rw [hi, hj]
    exact terminalRawNode_eq_address heq
  have same : i = j := Fin.ext (congrArg (fun x : Fin xs.length => x.val) (hAddr.injective_get equal))
  exact hi.symm.trans (same ▸ hj)

private theorem terminalSelectorMember_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n) (t : ℕ)
    (i : Fin (D.Members t).length) (j : ℕ) :
    terminalSelectorMember (terminalLevelInput D.schedule D.addresses D.forestShapes t,
      terminalRawNode ((D.Members t).get i), j) = i.val := by
  unfold terminalSelectorMember terminalLevelMembers
  dsimp only [terminalLevelInput]
  rw [terminalFilterLevel_eq, List.map_map, terminalIndexOf_eq]
  have hList : (List.finRange (D.Members t).length).map
      (fun j => terminalRawNode ((D.Members t).get j)) = (D.Members t).map terminalRawNode := by
    rw [← List.ofFn_eq_map]
    change List.ofFn (terminalRawNode ∘ (D.Members t).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  change ((List.finRange (D.Members t).length).map (fun j => terminalRawNode ((D.Members t).get j))).idxOf _ = _
  rw [hList]
  have hi : i.val < ((D.Members t).map terminalRawNode).length := by simp only [List.length_map]; exact i.isLt
  have eq := (terminalLevelNodes_nodup D t).idxOf_getElem i.val hi
  simpa only [List.getElem_map, List.get_eq_getElem] using eq

theorem terminalSelectorPairs_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n) (t : ℕ)
    (p : ForestNodeShape k M roots n) (j : ℕ) (h : p.round.val + 1 < k) :
    let v := RealisationLayout.asStep p.round h
    let a := D.addresses p.address.root
    terminalSelectorPairs (terminalLevelInput D.schedule D.addresses D.forestShapes t, terminalRawNode p, j) =
      ((selectorNodeGridOrder D.schedule v a p.shape).map publicGrid,
        (selectorNodeMatchingOrder M D.schedule v).map (fun c => describeGridCells c.val)) := by
  dsimp only
  let v := RealisationLayout.asStep p.round h
  let a := D.addresses p.address.root
  let input := terminalLevelInput D.schedule D.addresses D.forestShapes t
  have hShape := terminalRawHistories_eq p.shape (a p.round)
  have hRound : terminalMemberParameters (input, terminalRawNode p, j) =
      (D.schedule.B M p.round, D.schedule.r M v) := by
    change (terminalRecipeRoundTable D.schedule).getD p.round.val (0, 0) = _
    rw [show (terminalRecipeRoundTable (M := M) D.schedule).getD p.round.val (0, 0) =
      (D.schedule.B M p.round, if hr : p.round.val + 1 < k then
        D.schedule.r M (RealisationLayout.asStep p.round hr) else 0) from List.getD_ofFn _ p.round _]
    rw [dite_eq_left h]
  have hAddr : terminalNodeAddresses (terminalAddressTable D.addresses, terminalRawNode p) =
      terminalAddressList (a p.round) := by
    change ((terminalAddressTable D.addresses).getD p.address.root.val []).getD p.round.val [] = _
    rw [show (terminalAddressTable D.addresses).getD p.address.root.val [] =
      List.ofFn (fun round => terminalAddressList (a round)) from List.getD_ofFn _ p.address.root _, List.getD_ofFn]
  unfold terminalSelectorPairs terminalLiveSecondKeyInput
  change (rawPublicGrids (rawGroupedHistories m (terminalMemberParameters (input, terminalRawNode p, j)).1
    (terminalRawHistories (terminalNodeAddresses (terminalAddressTable D.addresses, terminalRawNode p)) p.shape.code)),
    (partitionProgram (terminalMemberParameters (input, terminalRawNode p, j))).2) = _
  rw [hRound, hAddr, hShape, rawPublicGrids_eq, partitionProgram_eq]
  congr 1
  simp only [partitionDescription, selectorNodeMatchingOrder, List.map_map, Function.comp_def,
    List.attach_map_val]
  rfl

private theorem terminalCandidateSelected_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (t : ℕ) (p : ForestNodeShape k M roots n) (j : ℕ) (h : p.round.val < k - 1) :
    let v : Step k := ⟨p.round.val, h⟩
    terminalCandidateSelected k (terminalLevelInput D.schedule D.addresses D.forestShapes t, terminalRawNode p, j) =
      ((p.address.level == t) && privateSumCount D.schedule v (D.addresses p.address.root) p.shape != 0) := by
  let input := (terminalLevelInput D.schedule D.addresses D.forestShapes t, terminalRawNode p, j)
  let v : Step k := ⟨p.round.val, h⟩
  have hStep : p.round.val + 1 < k := by
    have hk := D.roundsPos
    omega
  have hPairs := terminalSelectorPairs_eq D t p j hStep
  have hGrid : (terminalSelectorPairs input).1.length = gridCount D.schedule v (D.addresses p.address.root) p.shape := by
    rw [hPairs, List.length_map, selectorNodeGridOrder_length]
    rfl
  have hMatch : (terminalSelectorPairs input).2.length = matchingCount D.schedule v M := by
    rw [hPairs, List.length_map, selectorNodeMatchingOrder_length]
    rfl
  change (decide (p.round.val + 1 < k) && (terminalNodeLevel (terminalRawNode p) == t) &&
    ((terminalSelectorPairs input).1.length * (terminalSelectorPairs input).2.length != 0)) = _
  rw [decide_eq_true hStep, Bool.true_and, terminalNodeLevel_eq, hGrid, hMatch]
  rfl

private theorem terminalHeaderRawKeys_eq {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    (i : ℕ) (g : Grid sh a B) (C : Finset (GridCell B)) :
    rawPrivateKey i B (publicGrid g) (describeGridCells C) =
      [i, 2] ++ g.code ++ ((gridCellOrder B).filter (fun p => decide (p ∈ C))).flatMap (fun p => [p.1.val, p.2.val]) := by
  simp only [rawPrivateKey, rawGridCode_eq, describeGridCells, List.flatMap_map]
  apply congrArg (List.append ([i, 2] ++ g.code))
  exact List.flatMap_congr fun c _ => by simp only [boundedGridCell_eq]

private theorem terminalCandidateHeader_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (t : ℕ) (node : D.SelectionNode) (hn : node ∈ D.selectionNodes t) :
    terminalCandidateHeader k (terminalLevelInput D.schedule D.addresses D.forestShapes t,
      terminalRawNode (D.nodeAt node), node.1.val) = terminalSelectorHeader (D.nodeInstructions t node (0, 0, 0, 0)) := by
  let p := D.nodeAt node
  let input := terminalLevelInput D.schedule D.addresses D.forestShapes t
  let arg : TerminalMemberInput := (input, terminalRawNode p, node.1.val)
  have hData := D.selectionNode_data hn
  have hRound : p.round = node.2.round := hData.2.1
  have hStep : p.round.val + 1 < k := by
    rw [hRound]
    have := node.2.isLt
    change node.2.val + 1 < k
    omega
  have hV : RealisationLayout.asStep p.round hStep = node.2 := Fin.ext (congrArg (fun x : Fin k => x.val) hRound)
  have hPairs := terminalSelectorPairs_eq D t p node.1.val hStep
  dsimp only at hPairs
  rw [hV] at hPairs
  change terminalSelectorPairs arg = ((D.grids node).map publicGrid,
    (D.matchings node).map (fun c => describeGridCells c.val)) at hPairs
  have hp : terminalMemberParameters arg = (D.schedule.B M node.2.round, D.schedule.r M node.2) := by
    change (terminalRecipeRoundTable (M := M) D.schedule).getD p.round.val (0, 0) = _
    rw [show (terminalRecipeRoundTable (M := M) D.schedule).getD p.round.val (0, 0) =
      (D.schedule.B M p.round, if hr : p.round.val + 1 < k then
        D.schedule.r M (RealisationLayout.asStep p.round hr) else 0) from List.getD_ofFn _ p.round _]
    rw [dite_eq_left hStep, hV, hRound]
  obtain ⟨i, hi⟩ := D.selectionNode_member hn
  have hi' : terminalSelectorMember arg = i.val := by
    unfold arg p
    rw [← hi]
    exact terminalSelectorMember_eq D t i node.1.val
  have hMissing : terminalSelectorOmissionKeys arg = D.nodeOmissionKeys t node i := by
    unfold terminalSelectorOmissionKeys DescentPlan.nodeOmissionKeys
    rw [hPairs, hp, hi', List.flatMap_map]
    apply List.flatMap_congr
    intro g _
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    exact terminalHeaderRawKeys_eq _ g c.val
  unfold terminalCandidateHeader terminalSelectorHeader DescentPlan.nodeInstructions
  change ((node.1.val, (terminalMemberParameters arg).2, (terminalSelectorPairs arg).1.length,
    (terminalSelectorPairs arg).2.length),
    (terminalSelectorOmissionKeys arg).map (terminalIndexOf (terminalLevelSecondKeys k input))) = _
  rw [hPairs, hp, hMissing, terminalLevelSecondKeys_eq, D.nodeOmissions_eq_map hi]
  simp only [List.length_map]
  congr 1
  exact List.map_congr_left fun key _ => terminalIndexOf_eq _ _

private theorem terminalFlatMap_option {A B : Type} (f : A → Option B) (l : List A) :
    l.flatMap (fun a => (f a).toList) = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filterMap_cons]
    cases f a <;> rfl

theorem terminalSelectorHeaders_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n) (t : ℕ) :
    terminalSelectorHeaders k (terminalLevelInput D.schedule D.addresses D.forestShapes t) =
      (D.selectionNodes t).map (fun node => terminalSelectorHeader (D.nodeInstructions t node (0, 0, 0, 0))) := by
  let input := terminalLevelInput D.schedule D.addresses D.forestShapes t
  let emit (i : Fin D.forestShapes.length) : Option TerminalSelectorHeader :=
    let arg : TerminalMemberInput := (input, terminalRawNode (D.forestShapes.get i), i.val)
    if terminalCandidateSelected k arg then some (terminalCandidateHeader k arg) else none
  have hForest : D.forestShapes.map terminalRawNode =
      (List.finRange D.forestShapes.length).map (fun i => terminalRawNode (D.forestShapes.get i)) := by
    rw [← List.ofFn_eq_map]
    change _ = List.ofFn (terminalRawNode ∘ D.forestShapes.get)
    rw [← List.map_ofFn, List.ofFn_get]
  change (D.forestShapes.map terminalRawNode).zipIdx.flatMap (fun node =>
    if terminalCandidateSelected k (input, node) then [terminalCandidateHeader k (input, node)] else []) = _
  rw [hForest, zipIdx_map_finRange, List.flatMap_map]
  change (List.finRange D.forestShapes.length).flatMap (fun i =>
    if terminalCandidateSelected k (input, terminalRawNode (D.forestShapes.get i), i.val) then
      [terminalCandidateHeader k (input, terminalRawNode (D.forestShapes.get i), i.val)] else []) = _
  have emitList (i : Fin D.forestShapes.length) :
      (if terminalCandidateSelected k (input, terminalRawNode (D.forestShapes.get i), i.val) then
        [terminalCandidateHeader k (input, terminalRawNode (D.forestShapes.get i), i.val)] else []) = (emit i).toList := by
    dsimp only [emit]
    split <;> rfl
  simp only [emitList, terminalFlatMap_option, DescentPlan.selectionNodes, List.map_filterMap]
  apply congrArg (fun f => (List.finRange D.forestShapes.length).filterMap f)
  funext i
  let p := D.forestShapes.get i
  by_cases hr : p.round.val < k - 1
  · let v : Step k := ⟨p.round.val, hr⟩
    let arg : TerminalMemberInput := (input, terminalRawNode p, i.val)
    let pick := (p.address.level == t) && privateSumCount D.schedule v (D.addresses p.address.root) p.shape != 0
    have hSelect : terminalCandidateSelected k arg = pick := terminalCandidateSelected_eq D t p i.val hr
    change emit i = (if h : p.round.val < k - 1 then
      if (p.address.level == t) && privateSumCount D.schedule ⟨p.round.val, h⟩ (D.addresses p.address.root) p.shape != 0
      then some (i, (⟨p.round.val, h⟩ : Step k)) else none else none).map _
    rw [dite_eq_left hr]
    change (if terminalCandidateSelected k arg then some (terminalCandidateHeader k arg) else none) =
      (if pick then some (i, v) else none).map _
    rw [hSelect]
    by_cases hp : pick = true
    · rw [ite_eq_left hp, ite_eq_left hp, Option.map_some]
      have hn : (i, v) ∈ D.selectionNodes t := by
        apply List.mem_filterMap.mpr
        refine ⟨i, List.mem_finRange _, ?_⟩
        change (if h : p.round.val < k - 1 then
          if (p.address.level == t) && privateSumCount D.schedule ⟨p.round.val, h⟩ (D.addresses p.address.root) p.shape != 0
          then some (i, (⟨p.round.val, h⟩ : Step k)) else none else none) = _
        rw [dite_eq_left hr]
        exact ite_eq_left hp
      exact congrArg some (terminalCandidateHeader_eq D t (i, v) hn)
    · rw [ite_eq_right hp, ite_eq_right hp]
      rfl
  · have hk := D.roundsPos
    have no : ¬ p.round.val + 1 < k := by omega
    change emit i = (if h : p.round.val < k - 1 then _ else none).map _
    rw [dite_eq_right hr]
    simp only [emit, terminalCandidateSelected, terminalRawNode, show (D.forestShapes.get i).round = p.round from rfl,
      decide_eq_false no, Bool.false_and, Bool.false_eq_true, ite_false, Option.map_none]

end Obfuscation.FE1

end
