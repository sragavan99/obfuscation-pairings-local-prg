module

public import Obfuscation.Lib.FE1.TerminalForestChildren
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time `listGetDWithInput`,
`optionElimWithInput`, `mapWithInput`, `flatMapWithInput`, and
`listAppend'`; Mathlib's `Fin.sort_univ` and `List.getD_eq_getElem`.
Checks that the live terminal forest machine visits the frozen public
nodes in breadth-first order at the configuration's fixed number of rounds.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalAddressTable := List (List (List ℕ))
abbrev TerminalAddressTableEncoding := encList (encList (encList encUnary))
abbrev TerminalRoundTable := List (Option TerminalChildParameters)
abbrev TerminalRoundTableEncoding := encList (encSilentOption TerminalChildParametersEncoding)
abbrev TerminalForestTables := TerminalRoundTable × TerminalAddressTable
abbrev TerminalForestTablesEncoding := encProd TerminalRoundTableEncoding TerminalAddressTableEncoding
abbrev TerminalForestInput := (ℕ × ℕ × ℕ) × TerminalForestTables
abbrev TerminalForestInputEncoding :=
  encProd (encProd encUnary (encProd encUnary encUnary)) TerminalForestTablesEncoding

def terminalAddressTable {k M m roots : ℕ} (a : Fin roots → Addresses k M m) : TerminalAddressTable :=
  List.ofFn fun root => List.ofFn fun round => terminalAddressList (a root round)

def terminalRoundTable {k M m : ℕ} (s : Schedule k) (ell₁ ell₂ n : ℕ) : TerminalRoundTable :=
  List.ofFn fun round : Fin k =>
    if h : round.val < k - 1 then some (terminalChildParameters (M := M) (m := m) s ⟨round.val, h⟩ ell₁ ell₂ n)
    else none

def terminalRawRoots (roots M buckets : ℕ) : List TerminalRawNode :=
  (List.range roots).map fun root => ((root, []), 0, [buckets :: List.range M])

theorem terminalRawRoots_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => terminalRawRoots p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) (encList TerminalRawNodeEncoding) := by
  let input := encProd encUnary (encProd encUnary encUnary)
  let hData := ComputableInPolyTime.fst input encUnary
  let hRoot := ComputableInPolyTime.snd input encUnary
  let hInput := ComputableInPolyTime.id' (encIn := input)
  have hShape := ComputableInPolyTime.cons'
    (ComputableInPolyTime.cons' hData.snd'.snd' (ComputableInPolyTime.range.comp hData.snd'.fst'))
    (ComputableInPolyTime.const [])
  have hNode := (hRoot.prod (ComputableInPolyTime.const [] (encOut := encList (encList encUnary)))).prod
    ((ComputableInPolyTime.const 0 (encOut := encUnary)).prod hShape)
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ × ℕ) root => ((root, []), 0, [p.2.2 :: List.range p.2.1]))
    (ComputableInPolyTime.range.comp hInput.fst') hNode

def terminalNodeAddresses (p : TerminalAddressTable × TerminalRawNode) : List ℕ :=
  (p.1.getD p.2.1.1 []).getD p.2.2.1 []

theorem terminalNodeAddresses_polyTime :
    ComputableInPolyTime terminalNodeAddresses
      (encProd TerminalAddressTableEncoding TerminalRawNodeEncoding) (encList encUnary) := by
  let hP := ComputableInPolyTime.id' (encIn := encProd TerminalAddressTableEncoding TerminalRawNodeEncoding)
  have hRoot := ComputableInPolyTime.listGetDWithInput hP.fst' hP.snd'.fst'.fst' []
  exact ComputableInPolyTime.listGetDWithInput hRoot hP.snd'.snd'.fst' []

def terminalRawNext (p : TerminalForestTables × TerminalRawNode) : List TerminalRawNode :=
  (p.1.1.getD p.2.2.1 none).elim [] fun params =>
    terminalRawChildren (params, terminalNodeAddresses (p.1.2, p.2), p.2)

private theorem terminalRawNext_polyTime :
    ComputableInPolyTime terminalRawNext
      (encProd TerminalForestTablesEncoding TerminalRawNodeEncoding) (encList TerminalRawNodeEncoding) := by
  let input := encProd TerminalForestTablesEncoding TerminalRawNodeEncoding
  let hInput := ComputableInPolyTime.id' (encIn := input)
  let hOld := ComputableInPolyTime.fst input TerminalChildParametersEncoding
  let hNew := ComputableInPolyTime.snd input TerminalChildParametersEncoding
  have hRound := ComputableInPolyTime.listGetDWithInput hInput.fst'.fst' hInput.snd'.snd'.fst' none
  have hAddr := terminalNodeAddresses_polyTime.comp (hOld.fst'.snd'.prod hOld.snd')
  have hNext := terminalRawChildren_polyTime.comp (hNew.prod (hAddr.prod hOld.snd'))
  exact ComputableInPolyTime.optionElimWithInput hRound (ComputableInPolyTime.const []) hNext

def terminalRawLayers (fuel : ℕ) (p : TerminalForestTables × List TerminalRawNode) : List TerminalRawNode :=
  forestLayers (fun node => terminalRawNext (p.1, node)) fuel p.2

private theorem terminalRawLayers_polyTime (fuel : ℕ) :
    ComputableInPolyTime (terminalRawLayers fuel)
      (encProd TerminalForestTablesEncoding (encList TerminalRawNodeEncoding))
      (encList TerminalRawNodeEncoding) := by
  induction fuel with
  | zero => exact ComputableInPolyTime.const []
  | succ fuel ih =>
    let input := encProd TerminalForestTablesEncoding (encList TerminalRawNodeEncoding)
    let hInput := ComputableInPolyTime.id' (encIn := input)
    let hOld := ComputableInPolyTime.fst input TerminalRawNodeEncoding
    let hNode := ComputableInPolyTime.snd input TerminalRawNodeEncoding
    have hNext := terminalRawNext_polyTime.comp (hOld.fst'.prod hNode)
    have hLayer := ComputableInPolyTime.flatMapWithInput
      (f := fun (p : TerminalForestTables × List TerminalRawNode) node => terminalRawNext (p.1, node))
      hInput.snd' hNext
    exact ComputableInPolyTime.listAppend' hInput.snd' (ih.comp (hInput.fst'.prod hLayer))

def terminalRawForest (fuel : ℕ) (p : TerminalForestInput) : List TerminalRawNode :=
  terminalRawLayers fuel (p.2, terminalRawRoots p.1.1 p.1.2.1 p.1.2.2)

theorem terminalRawForest_polyTime (fuel : ℕ) :
    ComputableInPolyTime (terminalRawForest fuel) TerminalForestInputEncoding
      (encList TerminalRawNodeEncoding) := by
  let hIn := ComputableInPolyTime.id' (encIn := TerminalForestInputEncoding)
  exact (terminalRawLayers_polyTime fuel).comp (hIn.snd'.prod (terminalRawRoots_polyTime.comp hIn.fst'))

theorem terminalNodeAddresses_eq {k M m roots n : ℕ}
    (a : Fin roots → Addresses k M m) (node : ForestNodeShape k M roots n) :
    terminalNodeAddresses (terminalAddressTable a, terminalRawNode node) =
      terminalAddressList (a node.address.root node.round) := by
  have hRoot : node.address.root.val < (terminalAddressTable a).length := by simp [terminalAddressTable]
  have hRound : node.round.val <
      (List.ofFn (fun round => terminalAddressList (a node.address.root round))).length := by simp
  unfold terminalNodeAddresses
  change (((terminalAddressTable a).getD node.address.root.val []).getD node.round.val []) = _
  rw [List.getD_eq_getElem _ _ hRoot]
  simp only [terminalAddressTable, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ hRound]
  simp only [List.getElem_ofFn]

theorem terminalRawRoots_eq {k M m roots n : ℕ} (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (X : Fin roots → Arrays k M m) :
    terminalRawRoots roots M (M ⌈/⌉ s.B M (firstRound hk)) =
      (List.ofFn fun i => terminalRawNode (n := n) (ForestNode.root s hk hM i (X i)).publicShape) := by
  rw [terminalRawRoots, range_eq_finRange roots, List.map_map, ← List.ofFn_eq_map]
  change List.ofFn (fun i : Fin roots => ((i.val, []), 0, [M ⌈/⌉ s.B M (firstRound hk) :: List.range M])) = _
  apply congrArg (List.ofFn (n := roots))
  funext i
  simp only [terminalRawNode, ForestNode.publicShape, ForestNode.root, State.rebucket,
    State.rebucketShape, State.root, Shape.code, Fin.sort_univ, List.finRange_succ, List.finRange_zero,
    List.map_nil, List.map_cons, Nat.one_mul, ← range_eq_finRange]
  rfl

private theorem terminalRawNext_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (ell₁ ell₂ : ℕ)
    (W : ForestWeights s a (selectorInvocationRule s M ell₁ ell₂) n)
    (hM : 0 < M) (hA : s.Admissible) (parent : ForestNode s M m roots n) :
    terminalRawNext ((terminalRoundTable (M := M) (m := m) s ell₁ ell₂ n, terminalAddressTable a),
      terminalRawNode parent.publicShape) =
      (parent.children a (selectorInvocationRule s M ell₁ ell₂) W hM hA).map
        (terminalRawNode ∘ ForestNode.publicShape) := by
  have hRound : parent.round.val < (terminalRoundTable (M := M) (m := m) s ell₁ ell₂ n).length := by
    simp [terminalRoundTable]
  unfold terminalRawNext
  change ((terminalRoundTable (M := M) (m := m) s ell₁ ell₂ n).getD parent.round.val none).elim []
    (fun params => terminalRawChildren (params,
      terminalNodeAddresses (terminalAddressTable a, terminalRawNode parent.publicShape),
      terminalRawNode parent.publicShape)) = _
  rw [List.getD_eq_getElem _ _ hRound, terminalNodeAddresses_eq]
  simp only [terminalRoundTable, List.getElem_ofFn]
  rcases parent with ⟨round, address, state⟩
  dsimp only [ForestNode.publicShape]
  by_cases h : round.val < k - 1
  · rw [dite_eq_left h]
    exact terminalRawChildren_eq s a ell₁ ell₂ W hM hA ⟨round.val, h⟩ address state
  · rw [dite_eq_right h]
    simp only [Option.elim_none, ForestNode.children, dite_eq_right h, List.map_nil]

private theorem terminalRawLayers_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (ell₁ ell₂ : ℕ)
    (W : ForestWeights s a (selectorInvocationRule s M ell₁ ell₂) n)
    (hM : 0 < M) (hA : s.Admissible) (fuel : ℕ) (layer : List (ForestNode s M m roots n)) :
    let tables := (terminalRoundTable (M := M) (m := m) s ell₁ ell₂ n, terminalAddressTable a)
    let code := terminalRawNode ∘ ForestNode.publicShape
    terminalRawLayers fuel (tables, layer.map code) =
      (forestLayers (ForestNode.children a (selectorInvocationRule s M ell₁ ell₂) W hM hA) fuel layer).map code := by
  dsimp only
  induction fuel generalizing layer with
  | zero => rfl
  | succ fuel ih =>
    unfold terminalRawLayers
    rw [forestLayers, forestLayers, List.map_append]
    apply congrArg (List.append (layer.map _))
    simp only [List.flatMap_map, Function.comp_apply]
    rw [← ih]
    congr 1
    simp only [List.map_flatMap]
    apply List.flatMap_congr
    intro node _
    exact terminalRawNext_eq s a ell₁ ell₂ W hM hA node

theorem terminalRawForest_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (ell₁ ell₂ : ℕ)
    (W : ForestWeights s a (selectorInvocationRule s M ell₁ ell₂) n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m) :
    terminalRawForest k ((roots, M, M ⌈/⌉ s.B M (firstRound hk)),
      terminalRoundTable (M := M) (m := m) s ell₁ ell₂ n, terminalAddressTable a) =
      (descentForest s a (selectorInvocationRule s M ell₁ ell₂) W hk hM hA X).map
        (terminalRawNode ∘ ForestNode.publicShape) := by
  unfold terminalRawForest descentForest
  rw [terminalRawRoots_eq s hk hM (n := n) X]
  have hMap : (List.ofFn fun i => terminalRawNode (n := n) (ForestNode.root s hk hM i (X i)).publicShape) =
      (List.ofFn fun i => ForestNode.root (n := n) s hk hM i (X i)).map (terminalRawNode ∘ ForestNode.publicShape) := by
    rw [List.map_ofFn]
    rfl
  rw [hMap]
  exact terminalRawLayers_eq s a ell₁ ell₂ W hM hA k _

end Obfuscation.FE1

end
