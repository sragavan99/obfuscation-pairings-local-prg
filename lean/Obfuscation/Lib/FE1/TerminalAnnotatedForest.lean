module

public import Obfuscation.Lib.FE1.TerminalRawChildState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time `idxOfWithInput`,
`listGetDWithInput`, `mapWithInput`, `flatMapWithInput`, and
`optionElimWithInput`; Mathlib's `List.getD_append_right`.
Checks that the live forest traversal emits the exact symbolic payload
of every public node, preserving the global weight pointer indices.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalAnnotatedNode := TerminalRawNode × TerminalRawState
abbrev TerminalAnnotatedNodeEncoding := encProd TerminalRawNodeEncoding TerminalRawStateEncoding

abbrev TerminalAnnotationAdvice := TerminalForestTables × List TerminalRawNode × TerminalLiteralTable
abbrev TerminalAnnotationAdviceEncoding := encProd TerminalForestTablesEncoding
  (encProd (encList TerminalRawNodeEncoding) TerminalLiteralTableEncoding)

abbrev TerminalAnnotationInput := TerminalAnnotationAdvice × TerminalAnnotatedNode
abbrev TerminalAnnotationInputEncoding := encProd TerminalAnnotationAdviceEncoding TerminalAnnotatedNodeEncoding

private abbrev terminalAnnotationAddressEncoding := encProd encUnary (encList (encList encUnary))

def terminalAddressOrdinal (nodes : List TerminalRawNode) (node : TerminalRawNode) : ℕ :=
  terminalIndexOf (nodes.map Prod.fst) node.1

private theorem terminalAddressOrdinal_polyTime :
    ComputableInPolyTime (fun p : List TerminalRawNode × TerminalRawNode => terminalAddressOrdinal p.1 p.2)
      (encProd (encList TerminalRawNodeEncoding) TerminalRawNodeEncoding) encUnary := by
  let h := id' (encIn := encProd (encList TerminalRawNodeEncoding) TerminalRawNodeEncoding)
  let proj := fst terminalAnnotationAddressEncoding (encProd encUnary TerminalRawShapeEncoding)
  exact idxOfWithInput ((map proj).comp h.fst') h.snd'.fst'

private theorem terminalAddressOrdinal_eq {k M roots n : ℕ}
    (nodes : List (ForestNodeShape k M roots n)) (node : ForestNodeShape k M roots n) :
    terminalAddressOrdinal (nodes.map terminalRawNode) (terminalRawNode node) =
      nodes.findIdx (fun other => decide (other.address = node.address)) := by
  rw [terminalAddressOrdinal, terminalIndexOf_eq, List.idxOf, List.map_map, List.findIdx_map]
  apply congrArg nodes.findIdx
  funext other
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have er : other.address.root = node.address.root := Fin.ext (congrArg Prod.fst h)
    have ep : other.address.path = node.address.path :=
      (List.map_inj_right (fun _ _ h => terminalEdgeCode_injective n h)).mp (congrArg Prod.snd h)
    exact congrArg₂ ForestAddress.mk er ep
  · intro h
    exact congrArg (fun a : ForestAddress roots n => (a.root.val, a.path.map terminalEdgeCode)) h

abbrev TerminalAnnotationChildInput := (TerminalAnnotationInput × TerminalChildParameters) × TerminalRawNode
abbrev TerminalAnnotationChildInputEncoding := encProd
  (encProd TerminalAnnotationInputEncoding TerminalChildParametersEncoding) TerminalRawNodeEncoding

def terminalAnnotatedChild (p : TerminalAnnotationChildInput) : TerminalAnnotatedNode :=
  let ((advice, (parent, state)), params) := p.1
  let addresses := terminalNodeAddresses (advice.1.2, parent)
  let rootLiterals := advice.2.2.getD parent.1.1 []
  let edge := p.2.1.2.getD parent.1.2.length []
  let payload := terminalRawChildState
    (((params, parent), (addresses, terminalAddressOrdinal advice.2.1 parent), rootLiterals, state, edge), p.2.2.2)
  (p.2, payload)

private theorem terminalAnnotatedChild_polyTime :
    ComputableInPolyTime terminalAnnotatedChild TerminalAnnotationChildInputEncoding TerminalAnnotatedNodeEncoding := by
  let h := id' (encIn := TerminalAnnotationChildInputEncoding)
  let hadvice := h.fst'.fst'.fst'
  let hparent := h.fst'.fst'.snd'.fst'
  let hchild := h.snd'
  let hstate := h.fst'.fst'.snd'.snd'
  let hparams := h.fst'.snd'
  have haddr := terminalNodeAddresses_polyTime.comp (hadvice.fst'.snd'.prod hparent)
  have hord := terminalAddressOrdinal_polyTime.comp (hadvice.snd'.fst'.prod hparent)
  have hlit := listGetDWithInput hadvice.snd'.snd' hparent.fst'.fst' []
  have hpath := (length_list (encList encUnary)).comp hparent.fst'.snd'
  have hedge := listGetDWithInput hchild.fst'.snd' hpath []
  have hstep := (hparams.prod hparent).prod ((haddr.prod hord).prod (hlit.prod (hstate.prod hedge)))
  exact hchild.prod (terminalRawChildState_polyTime.comp (hstep.prod hchild.snd'.snd'))

def terminalAnnotatedChildren (p : TerminalAnnotationInput) : List TerminalAnnotatedNode :=
  (p.1.1.1.getD p.2.1.2.1 none).elim [] fun params =>
    (terminalRawChildren (params, terminalNodeAddresses (p.1.1.2, p.2.1), p.2.1)).map
      fun child => terminalAnnotatedChild ((p, params), child)

private theorem terminalAnnotatedChildren_polyTime :
    ComputableInPolyTime terminalAnnotatedChildren TerminalAnnotationInputEncoding (encList TerminalAnnotatedNodeEncoding) := by
  let h := id' (encIn := TerminalAnnotationInputEncoding)
  let old := fst TerminalAnnotationInputEncoding TerminalChildParametersEncoding
  let params := snd TerminalAnnotationInputEncoding TerminalChildParametersEncoding
  let parent := old.snd'.fst'
  have hparams := listGetDWithInput h.fst'.fst'.fst' h.snd'.fst'.snd'.fst' none
  have haddr := terminalNodeAddresses_polyTime.comp (old.fst'.fst'.snd'.prod parent)
  have hchildren := terminalRawChildren_polyTime.comp (params.prod (haddr.prod parent))
  exact optionElimWithInput hparams (const []) (mapWithInput hchildren terminalAnnotatedChild_polyTime)

def terminalAnnotatedLayers (fuel : ℕ) (p : TerminalAnnotationAdvice × List TerminalAnnotatedNode) :
    List TerminalAnnotatedNode := forestLayers (fun node => terminalAnnotatedChildren (p.1, node)) fuel p.2

private theorem terminalAnnotatedLayers_polyTime (fuel : ℕ) :
    ComputableInPolyTime (terminalAnnotatedLayers fuel)
      (encProd TerminalAnnotationAdviceEncoding (encList TerminalAnnotatedNodeEncoding))
      (encList TerminalAnnotatedNodeEncoding) := by
  induction fuel with
  | zero => exact const []
  | succ fuel ih =>
    let input := encProd TerminalAnnotationAdviceEncoding (encList TerminalAnnotatedNodeEncoding)
    let h := id' (encIn := input)
    let old := fst input TerminalAnnotatedNodeEncoding
    let node := snd input TerminalAnnotatedNodeEncoding
    have hnext := terminalAnnotatedChildren_polyTime.comp (old.fst'.prod node)
    have hlayer := flatMapWithInput
      (f := fun (p : TerminalAnnotationAdvice × List TerminalAnnotatedNode) node => terminalAnnotatedChildren (p.1, node))
      h.snd' hnext
    exact listAppend' h.snd' (ih.comp (h.fst'.prod hlayer))

abbrev TerminalAnnotatedForestInput := TerminalForestInput × ℕ × TerminalLiteralTable
abbrev TerminalAnnotatedForestInputEncoding := encProd TerminalForestInputEncoding (encProd encUnary TerminalLiteralTableEncoding)

def terminalAnnotatedRoots (p : TerminalAnnotatedForestInput) : List TerminalAnnotatedNode :=
  (terminalRawRoots p.1.1.1 p.1.1.2.1 p.1.1.2.2).map fun node =>
    (node, terminalRawRootState ((p.1.1.2.1, p.2.1), node.2.2))

private theorem terminalAnnotatedRoots_polyTime :
    ComputableInPolyTime terminalAnnotatedRoots TerminalAnnotatedForestInputEncoding (encList TerminalAnnotatedNodeEncoding) := by
  let h := id' (encIn := TerminalAnnotatedForestInputEncoding)
  let old := fst TerminalAnnotatedForestInputEncoding TerminalRawNodeEncoding
  let node := snd TerminalAnnotatedForestInputEncoding TerminalRawNodeEncoding
  have hroots := terminalRawRoots_polyTime.comp h.fst'.fst'
  have hstate := terminalRawRootState_polyTime.comp
    ((old.fst'.fst'.snd'.fst'.prod old.snd'.fst').prod node.snd'.snd')
  exact mapWithInput hroots (node.prod hstate)

def terminalAnnotatedForest (fuel : ℕ) (p : TerminalAnnotatedForestInput) : List TerminalAnnotatedNode :=
  terminalAnnotatedLayers fuel ((p.1.2, terminalRawForest fuel p.1, p.2.2), terminalAnnotatedRoots p)

theorem terminalAnnotatedForest_polyTime (fuel : ℕ) :
    ComputableInPolyTime (terminalAnnotatedForest fuel) TerminalAnnotatedForestInputEncoding
      (encList TerminalAnnotatedNodeEncoding) := by
  let h := id' (encIn := TerminalAnnotatedForestInputEncoding)
  have hforest := (terminalRawForest_polyTime fuel).comp h.fst'
  exact (terminalAnnotatedLayers_polyTime fuel).comp
    ((h.fst'.snd'.prod (hforest.prod h.snd'.snd')).prod terminalAnnotatedRoots_polyTime)

def TerminalSymbolicNode.rawAnnotated {k M m roots n : ℕ} {D : DescentPlan k M m roots n}
    (p : TerminalSymbolicNode D) : TerminalAnnotatedNode :=
  (terminalRawNode p.publicShape, terminalRawState p.state)

private theorem terminalRawChildren_eq_of_rule {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (ell₁ ell₂ : ℕ) (rule : ForestRule k M)
    (hRule : rule = selectorInvocationRule s M ell₁ ell₂) (W : ForestWeights s a rule n)
    (hM : 0 < M) (hA : s.Admissible) (ν : Step k) (address : ForestAddress roots n)
    (state : State M m ν.round (s.B M ν.round)) :
    let parent : ForestNode s M m roots n := ⟨ν.round, address, state⟩
    terminalRawChildren (terminalChildParameters (M := M) (m := m) s ν ell₁ ell₂ n,
      terminalAddressList (a address.root ν.round), terminalRawNode parent.publicShape) =
      (parent.children a rule W hM hA).map (terminalRawNode ∘ ForestNode.publicShape) := by
  subst rule
  exact terminalRawChildren_eq s a ell₁ ell₂ W hM hA ν address state

abbrev terminalAnnotationAdvice {k M m roots n : ℕ} (D : DescentPlan k M m roots n) (ell₁ ell₂ : ℕ)
    (literals : RootLiterals k M m roots) : TerminalAnnotationAdvice :=
  ((terminalRoundTable (M := M) (m := m) D.schedule ell₁ ell₂ n, terminalAddressTable D.addresses),
    D.forestShapes.map terminalRawNode, terminalLiteralTable literals)

private theorem terminalAnnotatedChild_eq {k M m roots n : ℕ} {D : DescentPlan k M m roots n}
    (parent child : TerminalSymbolicNode D) (ell₁ ell₂ : ℕ) (literals : RootLiterals k M m roots)
    (hr : parent.round.val < k - 1) (edge : Descent n) (hEdge : child.address = parent.address.child edge) :
    let ν : Step k := ⟨parent.round.val, hr⟩
    let params := terminalChildParameters (M := M) (m := m) D.schedule ν ell₁ ell₂ n
    let ordinal := D.forestShapes.findIdx (fun node => decide (node.address = parent.address))
    terminalAnnotatedChild (((terminalAnnotationAdvice D ell₁ ell₂ literals, parent.rawAnnotated), params),
      terminalRawNode child.publicShape) =
      (terminalRawNode child.publicShape,
        terminalRawChildState (terminalRawStepOnState ν (D.addresses parent.address.root) parent.state
          parent.address ell₁ ell₂ ordinal (literals parent.address.root) edge, child.state.shape.code)) := by
  let ν : Step k := ⟨parent.round.val, hr⟩
  let params := terminalChildParameters (M := M) (m := m) D.schedule ν ell₁ ell₂ n
  let raws := D.forestShapes.map terminalRawNode
  let p := terminalRawNode parent.publicShape
  let c := terminalRawNode child.publicShape
  let a := D.addresses parent.address.root
  change (c, terminalRawChildState (((params, p),
    (terminalNodeAddresses (terminalAddressTable D.addresses, p), terminalAddressOrdinal raws p),
    (terminalLiteralTable literals).getD parent.address.root.val [], terminalRawState parent.state,
      c.1.2.getD p.1.2.length []), child.state.shape.code)) = _
  have hLit : (terminalLiteralTable literals).getD parent.address.root.val [] =
      terminalRootLiteralTable (literals parent.address.root) := List.getD_ofFn _ _ _
  have hCode : c.1.2.getD p.1.2.length [] = terminalEdgeCode edge := by
    change (child.address.path.map terminalEdgeCode).getD (parent.address.path.map terminalEdgeCode).length [] = _
    rw [hEdge]
    simp only [ForestAddress.child, List.map_append, List.map_cons, List.map_nil, List.getD_append_cons_length]
  rw [terminalNodeAddresses_eq, terminalAddressOrdinal_eq, hLit, hCode]
  rfl

private theorem terminalAnnotatedChildren_eq {k M m roots n : ℕ} {D : DescentPlan k M m roots n}
    (parent : TerminalSymbolicNode D) (ell₁ ell₂ : ℕ) (literals : RootLiterals k M m roots)
    (hRule : D.rule = selectorInvocationRule D.schedule M ell₁ ell₂) :
    terminalAnnotatedChildren (terminalAnnotationAdvice D ell₁ ell₂ literals, parent.rawAnnotated) =
      (parent.children literals).map TerminalSymbolicNode.rawAnnotated := by
  let tab := terminalRoundTable (M := M) (m := m) D.schedule ell₁ ell₂ n
  let code := terminalRawNode ∘ TerminalSymbolicNode.publicShape (D := D)
  let p := terminalRawNode parent.publicShape
  have hRound : tab.getD parent.round.val none =
      if hr : parent.round.val < k - 1 then some (terminalChildParameters (M := M) (m := m)
        D.schedule ⟨parent.round.val, hr⟩ ell₁ ell₂ n) else none := List.getD_ofFn _ _ _
  unfold terminalAnnotatedChildren
  change (tab.getD parent.round.val none).elim [] (fun params =>
    (terminalRawChildren (params, terminalNodeAddresses (terminalAddressTable D.addresses, p), p)).map
      fun child => terminalAnnotatedChild (((terminalAnnotationAdvice D ell₁ ell₂ literals,
        parent.rawAnnotated), params), child)) = _
  rw [hRound]
  by_cases hr : parent.round.val < k - 1
  · let ν : Step k := ⟨parent.round.val, hr⟩
    let a := D.addresses parent.address.root
    let params := terminalChildParameters (M := M) (m := m) D.schedule ν ell₁ ell₂ n
    let read : PointerRead := fun _ => false
    let probe := parent.toProbe literals
    let number := probe.eval read
    have hMap := congrArg (List.map (terminalRawNode ∘ ForestNode.publicShape)) (probe.map_eval_children read)
    rw [List.map_map] at hMap
    have hProbe := congrArg (List.map (terminalRawNode ∘ ProbeNode.publicShape))
      (parent.map_toProbe_children literals)
    rw [List.map_map] at hProbe
    have hRaw := terminalRawChildren_eq_of_rule D.schedule D.addresses ell₁ ell₂ D.rule hRule
      (D.probeWeights read) D.rowsPos D.admissible ν parent.address number.state
    have hNodes : terminalRawChildren (params, terminalAddressList (a ν.round), p) =
        (parent.children literals).map code := by
      exact hRaw.trans (hMap.symm.trans hProbe.symm)
    rw [dite_eq_left hr, Option.elim_some, terminalNodeAddresses_eq]
    change (terminalRawChildren (params, terminalAddressList (a ν.round), p)).map _ = _
    rw [hNodes, List.map_map]
    rw [TerminalSymbolicNode.children, dite_eq_left hr]
    apply List.map_congr_left
    intro child hmem
    have hAt := (List.mem_filter.mp hmem).1
    simp only [TerminalSymbolicNode.childrenAt, List.mem_cons, List.mem_flatMap, List.mem_map] at hAt
    rcases hAt with he | ⟨slot, _, i, _, j, _, he⟩
    · subst child
      let child := TerminalSymbolicNode.subtraction ν parent.address parent.state literals
      change terminalAnnotatedChild (((terminalAnnotationAdvice D ell₁ ell₂ literals,
        parent.rawAnnotated), params), terminalRawNode child.publicShape) = child.rawAnnotated
      refine (terminalAnnotatedChild_eq parent child ell₁ ell₂ literals hr .subtraction rfl).trans ?_
      exact congrArg (Prod.mk _) (terminalRawChildState_cross_eq ν a parent.state parent.address ell₁ ell₂ _
        (literals parent.address.root))
    · subst child
      let div := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν
      let child := TerminalSymbolicNode.weighted ν parent.address parent.state div slot.val i j
      change terminalAnnotatedChild (((terminalAnnotationAdvice D ell₁ ell₂ literals,
        parent.rawAnnotated), params), terminalRawNode child.publicShape) = child.rawAnnotated
      refine (terminalAnnotatedChild_eq parent child ell₁ ell₂ literals hr (.weighted slot.val i j) rfl).trans ?_
      exact congrArg (Prod.mk _) (terminalRawChildState_weighted_eq ν a parent.state parent.address ell₁ ell₂ _
        slot.val i j (literals parent.address.root) div)
  · simp only [dite_eq_right hr, Option.elim_none, TerminalSymbolicNode.children, List.map_nil]

private theorem terminalAnnotatedLayers_eq {k M m roots n : ℕ} {D : DescentPlan k M m roots n}
    (ell₁ ell₂ : ℕ) (literals : RootLiterals k M m roots)
    (hRule : D.rule = selectorInvocationRule D.schedule M ell₁ ell₂)
    (fuel : ℕ) (layer : List (TerminalSymbolicNode D)) :
    terminalAnnotatedLayers fuel (terminalAnnotationAdvice D ell₁ ell₂ literals,
      layer.map TerminalSymbolicNode.rawAnnotated) =
      (forestLayers (fun p => p.children literals) fuel layer).map TerminalSymbolicNode.rawAnnotated := by
  induction fuel generalizing layer with
  | zero => rfl
  | succ fuel ih =>
    unfold terminalAnnotatedLayers
    rw [forestLayers, forestLayers, List.map_append]
    apply congrArg (List.append (layer.map _))
    simp only [List.flatMap_map]
    rw [← ih]
    congr 1
    simp only [List.map_flatMap]
    apply List.flatMap_congr
    intro node _
    exact terminalAnnotatedChildren_eq node ell₁ ell₂ literals hRule

abbrev terminalAnnotatedForestInput {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (ell₁ ell₂ : ℕ) (literals : RootLiterals k M m roots) : TerminalAnnotatedForestInput :=
  (((roots, M, M ⌈/⌉ D.schedule.B M (firstRound D.roundsPos)),
    terminalRoundTable (M := M) (m := m) D.schedule ell₁ ell₂ n, terminalAddressTable D.addresses),
    D.schedule.B M (firstRound D.roundsPos), terminalLiteralTable literals)

theorem terminalAnnotatedForest_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (ell₁ ell₂ : ℕ) (literals : RootLiterals k M m roots)
    (hRule : D.rule = selectorInvocationRule D.schedule M ell₁ ell₂) (hd : D.direct = false) :
    terminalAnnotatedForest k (terminalAnnotatedForestInput D ell₁ ell₂ literals) =
      (D.terminalSymbolicForest literals).map TerminalSymbolicNode.rawAnnotated := by
  let X : Fin roots → Arrays k M m := fun _ _ _ _ => 0
  let W : ForestWeights D.schedule D.addresses (selectorInvocationRule D.schedule M ell₁ ell₂) n :=
    fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
  have hRaw := terminalRawForest_eq D.schedule D.addresses ell₁ ell₂
    W D.roundsPos D.rowsPos D.admissible X
  have hNative : (descentForest D.schedule D.addresses (selectorInvocationRule D.schedule M ell₁ ell₂)
      W D.roundsPos D.rowsPos D.admissible X).map
        (terminalRawNode ∘ ForestNode.publicShape) = D.forestShapes.map terminalRawNode := by
    rw [← List.map_map]
    apply congrArg (List.map terminalRawNode)
    unfold DescentPlan.forestShapes
    rw [hd]
    change _ = descentForestShape D.schedule D.addresses D.rule n D.roundsPos D.rowsPos D.admissible
    rw [hRule]
    exact descentForest_shape_eq D.addresses _ _ D.roundsPos D.rowsPos D.admissible _
  have hRoots := terminalRawRoots_eq D.schedule D.roundsPos D.rowsPos (n := n) X
  have hRootState : terminalAnnotatedRoots (terminalAnnotatedForestInput D ell₁ ell₂ literals) =
      (List.ofFn (TerminalSymbolicNode.root (D := D))).map TerminalSymbolicNode.rawAnnotated := by
    rw [terminalAnnotatedRoots]
    change (terminalRawRoots roots M (M ⌈/⌉ D.schedule.B M (firstRound D.roundsPos))).map
      (fun node => (node, terminalRawRootState ((M, D.schedule.B M (firstRound D.roundsPos)), node.2.2))) = _
    rw [hRoots, List.map_ofFn, List.map_ofFn]
    apply congrArg (List.ofFn (n := roots))
    funext i
    apply congrArg (Prod.mk _)
    exact terminalRawRootState_eq D.schedule D.roundsPos D.rowsPos
  have hForest : terminalRawForest k (terminalAnnotatedForestInput D ell₁ ell₂ literals).1 =
      D.forestShapes.map terminalRawNode := hRaw.trans hNative
  unfold terminalAnnotatedForest DescentPlan.terminalSymbolicForest
  rw [hForest, hRootState]
  exact terminalAnnotatedLayers_eq ell₁ ell₂ literals hRule k _

end Obfuscation.FE1

end
