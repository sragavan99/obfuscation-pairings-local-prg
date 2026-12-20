module

public import Obfuscation.Lib.FE1.TerminalRawHistories
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's polynomial-time list composition and unary
arithmetic, including `mapWithInput`, `flatMapWithInput`, `replicate`,
`range`, `unary_mul'`, `unary_div'`, and `ite_decide`.
Checks the raw records and deterministic order of every child in a
nonterminal round of the live public forest.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalRawNode := (ℕ × List (List ℕ)) × ℕ × TerminalRawShape
abbrev TerminalRawNodeEncoding :=
  encProd (encProd encUnary (encList (encList encUnary))) (encProd encUnary TerminalRawShapeEncoding)

abbrev TerminalChildParameters := (ℕ × ℕ × PartitionDescription) × (ℕ × ℕ × ℕ × ℕ)
abbrev TerminalChildParametersEncoding :=
  encProd (encProd encUnary (encProd encUnary partitionOutputEncoding))
    (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

abbrev TerminalChildInput := TerminalChildParameters × List ℕ × TerminalRawNode
abbrev TerminalChildInputEncoding :=
  encProd TerminalChildParametersEncoding (encProd (encList encUnary) TerminalRawNodeEncoding)

def terminalEdgeCode {n : ℕ} : Descent n → List ℕ
  | .subtraction => [0]
  | .weighted invocation grid matching => [1, invocation, grid.val, matching.val]

def terminalRawNode {k M roots n : ℕ} (node : ForestNodeShape k M roots n) : TerminalRawNode :=
  ((node.address.root.val, node.address.path.map terminalEdgeCode), node.round.val, node.shape.code)

def terminalChildParameters {k M m : ℕ} (s : Schedule k) (ν : Step k) (ell₁ ell₂ n : ℕ) :
    TerminalChildParameters :=
  ((s.B M ν.round, s.B M ν.next, partitionDescription (roundPartition (M := M) s ν)),
    m, matchingCount s ν M, weightedInvocations ell₁ ell₂ (s.r M ν), n)

def terminalWeightedEdges (invocations bits : ℕ) : List (List ℕ) :=
  (List.range invocations).flatMap fun inv =>
    (List.range bits).flatMap fun i =>
      (List.range bits).map fun j => [1, inv, i, j]

private theorem terminalWeightedEdges_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => terminalWeightedEdges p.1 p.2)
      (encProd encUnary encUnary) (encList (encList encUnary)) := by
  let arg := encProd encUnary encUnary
  let env := encProd arg encUnary
  let env' := encProd env encUnary
  let hP := ComputableInPolyTime.id' (encIn := arg)
  let hOuter := ComputableInPolyTime.fst arg encUnary
  let hMiddle := ComputableInPolyTime.fst env encUnary
  let hInner := ComputableInPolyTime.fst env' encUnary
  let hJ := ComputableInPolyTime.snd env' encUnary
  have hWord := ComputableInPolyTime.cons' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.cons' hInner.fst'.snd'
      (ComputableInPolyTime.cons' hInner.snd' (ComputableInPolyTime.cons' hJ (ComputableInPolyTime.const []))))
  have hInnerMap := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((ℕ × ℕ) × ℕ) × ℕ) j => [1, p.1.2, p.2, j])
    (ComputableInPolyTime.range.comp hMiddle.fst'.snd') hWord
  have hMiddleMap := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (ℕ × ℕ) × ℕ) i => (List.range p.1.2).map fun j => [1, p.2, i, j])
    (ComputableInPolyTime.range.comp hOuter.snd') hInnerMap
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ℕ × ℕ) inv =>
      (List.range p.2).flatMap fun i => (List.range p.2).map fun j => [1, inv, i, j])
    (ComputableInPolyTime.range.comp hP.fst') hMiddleMap

def terminalAppendChild (parent : TerminalRawNode) (edge : List ℕ) (shape : TerminalRawShape) :
    TerminalRawNode :=
  ((parent.1.1, parent.1.2 ++ [edge]), parent.2.1 + 1, shape)

private theorem terminalAppendChild_polyTime :
    ComputableInPolyTime (fun p : TerminalRawNode × List ℕ × TerminalRawShape =>
      terminalAppendChild p.1 p.2.1 p.2.2)
      (encProd TerminalRawNodeEncoding (encProd (encList encUnary) TerminalRawShapeEncoding))
      TerminalRawNodeEncoding := by
  let hInput := ComputableInPolyTime.id' (encIn :=
    encProd TerminalRawNodeEncoding (encProd (encList encUnary) TerminalRawShapeEncoding))
  have hPath := ComputableInPolyTime.listAppend' hInput.fst'.fst'.snd'
    (ComputableInPolyTime.cons' hInput.snd'.fst' (ComputableInPolyTime.const []))
  have hRound := ComputableInPolyTime.unary_add' hInput.fst'.snd'.fst' (ComputableInPolyTime.const 1)
  exact (hInput.fst'.fst'.fst'.prod hPath).prod (hRound.prod hInput.snd'.snd')

def terminalRawInvocations (params : TerminalChildParameters) (histories : List PublicHistory) : ℕ :=
  let grids := rawPublicGrids (rawGroupedHistories params.2.1 params.1.1 histories)
  if grids.length * params.2.2.1 = 0 then 0 else params.2.2.2.1

private theorem terminalRawInvocations_polyTime :
    ComputableInPolyTime (fun p : TerminalChildParameters × List PublicHistory =>
      terminalRawInvocations p.1 p.2)
      (encProd TerminalChildParametersEncoding (encList PublicHistoryEncoding)) encUnary := by
  let hP := ComputableInPolyTime.id'
    (encIn := encProd TerminalChildParametersEncoding (encList PublicHistoryEncoding))
  have hHist := rawGroupedHistories_polyTime.comp
    (hP.fst'.snd'.fst'.prod (hP.fst'.fst'.fst'.prod hP.snd'))
  have hNum := (ComputableInPolyTime.length_list PublicGridEncoding).comp (rawPublicGrids_polyTime.comp hHist)
  have hProd := ComputableInPolyTime.unary_mul' hNum hP.fst'.snd'.snd'.fst'
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hProd (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0) hP.fst'.snd'.snd'.snd'.fst'

def terminalRawChildren (p : TerminalChildInput) : List TerminalRawNode :=
  let (params, addresses, parent) := p
  let histories := terminalRawHistories addresses parent.2.2
  let cross := terminalRawChildShape params.1.1
    (rawCrossBucketCounts params.1.1 params.1.2.1 params.1.2.2) histories
  let weighted := terminalRawChildShape params.1.1
    (List.replicate params.1.1 (params.1.1 / params.1.2.1)) histories
  let edges := terminalWeightedEdges (terminalRawInvocations params histories) params.2.2.2.2
  let children := terminalAppendChild parent [0] cross :: edges.map fun edge =>
    terminalAppendChild parent edge weighted
  children.filter fun node => !node.2.2.isEmpty

theorem terminalRawChildren_polyTime :
    ComputableInPolyTime terminalRawChildren TerminalChildInputEncoding (encList TerminalRawNodeEncoding) := by
  let hInput := ComputableInPolyTime.id' (encIn := TerminalChildInputEncoding)
  let hParams := hInput.fst'
  let hParent := hInput.snd'.snd'
  let hB := hParams.fst'.fst'
  let hB' := hParams.fst'.snd'.fst'
  have hHist := terminalRawHistories_polyTime.comp (hInput.snd'.fst'.prod hParent.snd'.snd')
  have hCrossCounts := rawCrossBucketCounts_polyTime.comp hParams.fst'
  have hWeightCounts := ComputableInPolyTime.replicate hB (ComputableInPolyTime.unary_div' hB hB')
  have hCrossShape := terminalRawChildShape_polyTime.comp (hB.prod (hCrossCounts.prod hHist))
  have hWeightShape := terminalRawChildShape_polyTime.comp (hB.prod (hWeightCounts.prod hHist))
  have hCross := terminalAppendChild_polyTime.comp (hParent.prod ((ComputableInPolyTime.const [0]).prod hCrossShape))
  have hInv := terminalRawInvocations_polyTime.comp (hParams.prod hHist)
  have hEdges := terminalWeightedEdges_polyTime.comp (hInv.prod hParams.snd'.snd'.snd'.snd')
  let hP := ComputableInPolyTime.fst TerminalChildInputEncoding (encList encUnary)
  let hEdge := ComputableInPolyTime.snd TerminalChildInputEncoding (encList encUnary)
  have hWeight := terminalAppendChild_polyTime.comp
    ((hParent.comp hP).prod (hEdge.prod (hWeightShape.comp hP)))
  have hAll := ComputableInPolyTime.cons' hCross (ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalChildInput) edge => terminalAppendChild p.2.2 edge
      (terminalRawChildShape p.1.1.1 (List.replicate p.1.1.1 (p.1.1.1 / p.1.1.2.1))
        (terminalRawHistories p.2.1 p.2.2.2.2))) hEdges hWeight)
  let hNode := ComputableInPolyTime.id' (encIn := TerminalRawNodeEncoding)
  have hTest := ComputableInPolyTime.bool_not.comp
    ((ComputableInPolyTime.listIsEmpty' (encList encUnary)).comp hNode.snd'.snd')
  exact (ComputableInPolyTime.filter hTest).comp hAll


theorem terminalRawChildren_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (ell₁ ell₂ : ℕ)
    (W : ForestWeights s a (selectorInvocationRule s M ell₁ ell₂) n)
    (hM : 0 < M) (hA : s.Admissible) (ν : Step k)
    (address : ForestAddress roots n) (state : State M m ν.round (s.B M ν.round)) :
    let parent : ForestNode s M m roots n := ⟨ν.round, address, state⟩
    terminalRawChildren (terminalChildParameters (M := M) (m := m) s ν ell₁ ell₂ n,
      terminalAddressList (a address.root ν.round), terminalRawNode parent.publicShape) =
      (parent.children a (selectorInvocationRule s M ell₁ ell₂) W hM hA).map
        (terminalRawNode ∘ ForestNode.publicShape) := by
  classical
  dsimp only
  let parent : ForestNode s M m roots n := ⟨ν.round, address, state⟩
  let toRaw : ForestNode s M m roots n → TerminalRawNode := terminalRawNode ∘ ForestNode.publicShape
  let addr := a address.root
  let rule := selectorInvocationRule s M ell₁ ell₂
  let B := s.B M ν.round
  let B' := s.B M ν.next
  let P := roundPartition (M := M) s ν
  let params := terminalChildParameters (M := M) (m := m) s ν ell₁ ell₂ n
  let hdiv := s.B_dvd_of_admissible M hM hA ν
  let hist := publicHistories state.shape (addr ν.round)
  let sub := ForestNode.subtraction s ν addr address state
  let nextCount := invocationCount s addr rule ν state.shape
  let wt (inv : Fin nextCount) (i j : Fin n) :=
    ForestNode.weighted s ν addr address state hdiv inv.val (W address ν state.shape inv) i j
  let candidates := sub :: (List.finRange nextCount).flatMap fun inv =>
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => wt inv i j
  have hHist : terminalRawHistories (terminalAddressList (addr ν.round)) (toRaw parent).2.2 = hist :=
    terminalRawHistories_eq _ _
  have hCount : terminalRawInvocations params hist = nextCount := by
    unfold terminalRawInvocations
    have hGrid := terminalRawGridCount_eq s ν addr state.shape
    change (if (rawPublicGrids (rawGroupedHistories m B hist)).length * matchingCount s ν M = 0
      then 0 else weightedInvocations ell₁ ell₂ (s.r M ν)) = _
    rw [hGrid]
    rfl
  have hCandidates : parent.children a rule W hM hA =
      candidates.filter (fun child => decide (0 < child.state.cellCount)) := by
    unfold ForestNode.children
    have hRound : parent.round.val < k - 1 := ν.isLt
    rw [dite_eq_left hRound]
    rfl
  have hSub : terminalAppendChild (toRaw parent) [0]
      (terminalRawChildShape B (rawCrossBucketCounts B B' (partitionDescription P)) hist) = toRaw sub := by
    rw [terminalRawChildShape_cross]
    simp only [terminalAppendChild, toRaw, Function.comp_apply, terminalRawNode, ForestNode.publicShape,
      sub, ForestNode.subtraction, ForestAddress.child, List.map_append, List.map_cons,
      terminalEdgeCode, List.map_nil]
    rfl
  have hWt (inv : Fin nextCount) (i j : Fin n) :
      terminalAppendChild (toRaw parent) [1, inv.val, i.val, j.val]
        (terminalRawChildShape B (List.replicate B (B / B')) hist) = toRaw (wt inv i j) := by
    rw [terminalRawChildShape_weighted]
    simp only [terminalAppendChild, toRaw, Function.comp_apply, terminalRawNode, ForestNode.publicShape,
      wt, ForestNode.weighted, ForestAddress.child, List.map_append, List.map_cons,
      terminalEdgeCode, List.map_nil]
    rfl
  have hCoded :
      (terminalAppendChild (toRaw parent) [0]
        (terminalRawChildShape B (rawCrossBucketCounts B B' (partitionDescription P)) hist) ::
      (terminalWeightedEdges nextCount n).map (fun edge => terminalAppendChild (toRaw parent) edge
        (terminalRawChildShape B (List.replicate B (B / B')) hist))) = candidates.map toRaw := by
    simp only [hSub, candidates, List.map_cons, terminalWeightedEdges, range_eq_finRange,
      List.map_flatMap, List.flatMap_map, List.map_map]
    apply congrArg (List.cons (toRaw sub))
    apply List.flatMap_congr
    intro inv _
    apply List.flatMap_congr
    intro i _
    apply List.map_congr_left
    intro j _
    exact hWt inv i j
  change terminalRawChildren (params, terminalAddressList (addr ν.round), toRaw parent) =
    (parent.children a rule W hM hA).map toRaw
  rw [hCandidates]
  unfold terminalRawChildren
  change ((terminalAppendChild (toRaw parent) [0]
      (terminalRawChildShape B (rawCrossBucketCounts B B' (partitionDescription P))
        (terminalRawHistories (terminalAddressList (addr ν.round)) (toRaw parent).2.2))) ::
    ((terminalWeightedEdges (terminalRawInvocations params
      (terminalRawHistories (terminalAddressList (addr ν.round)) (toRaw parent).2.2)) n).map
      fun edge => terminalAppendChild (toRaw parent) edge
        (terminalRawChildShape B (List.replicate B (B / B'))
          (terminalRawHistories (terminalAddressList (addr ν.round)) (toRaw parent).2.2)))).filter
      (fun node => !node.2.2.isEmpty) = _
  rw [hHist, hCount, hCoded, List.filter_map]
  apply congrArg (List.map toRaw)
  apply List.filter_congr
  intro child hc
  change (!child.state.shape.code.isEmpty) = decide (0 < child.state.cellCount)
  apply Bool.eq_iff_iff.mpr
  have hNot (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  rw [hNot, List.isEmpty_eq_false_iff, decide_eq_true_eq]
  apply terminalShapeCode_ne_nil_iff_cells _ _ child.state.width_pos
  simp only [candidates, List.mem_cons, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨inv, _, i, _, j, _, rfl⟩
  · exact Shape.reduced_reduce _
  · exact Shape.reduced_reduce _

end Obfuscation.FE1

end
