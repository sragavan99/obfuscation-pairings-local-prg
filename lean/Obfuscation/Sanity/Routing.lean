module

import Obfuscation.Statements.lem_routing

/-! Exact finite checks of the routing of `lem:routing` at M = 2 and M = 4, normalization, compilation and the word encoders. -/

namespace Obfuscation.Routing

open Cslib.Circuits Turing.MultiTapeTM

private theorem degreesAtTwo : (positions 1).all (fun v =>
    decide ((predecessorTable v).length ≤ 6 ∧ (successorTable v).length ≤ 6)) = true := by
  decide

example (v : Position 1) (hv : v ∈ positions 1) :
    (predecessors v).length ≤ 6 ∧ (successors v).length ≤ 6 := by
  have h := of_decide_eq_true (List.all_eq_true.mp degreesAtTwo v hv)
  simpa only [predecessors, successors, incidentOrder, List.length_insertionSort] using h

private theorem useIndicesAtTwo : (positions 1).all (fun v =>
    decide (((successorTable v).map Incident.useIndex).Nodup)) = true := by
  decide

example (v : Position 1) (hv : v ∈ positions 1) :
    ((successors v).map Incident.useIndex).Nodup := by
  have h := of_decide_eq_true (List.all_eq_true.mp useIndicesAtTwo v hv)
  exact ((List.perm_insertionSort _ _).map Incident.useIndex).nodup_iff.mpr h

private theorem orderAtTwo : (positions 1).all (fun u => (successorTable u).all (fun edge =>
    decide (compareBlockKeys u.blockKey edge.position.blockKey = .lt ∧
      (orderedPositions 1).idxOf u < (orderedPositions 1).idxOf edge.position))) = true := by
  decide

example (u v : Position 1) (hu : u ∈ positions 1) (edge : Candidate u v) :
    compareBlockKeys u.blockKey v.blockKey = .lt ∧
      (orderedPositions 1).idxOf u < (orderedPositions 1).idxOf v := by
  obtain ⟨link, hlink, rfl⟩ := edge
  have hraw : link ∈ successorTable u := (List.mem_insertionSort _).mp hlink
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp orderAtTwo u hu) link hraw)

example : (orderedPositions 1).length = 36 ∧ (orderedPositions 1).Nodup := by decide

-- At the lower end of a nonterminal pair a wire has all six candidate uses,
-- including the last index 5. Each occurs once.
example : let u : Position 1 := ⟨.outgoing 0 0, 0⟩
    (successorTable u).length = 6 ∧
      (successorTable u).map (fun e => e.useIndex.val) = [0, 1, 2, 3, 4, 5] := by decide

-- In the last level there is a low-side input port with no predecessor. The
-- forward turn into the high half has no backward counterpart.
example : (predecessorTable (⟨.incoming 1 0, 0⟩ : Position 1)).isEmpty = true := by decide
example : let v : Position 1 := ⟨.outgoing 0 0, 1⟩
    (successorTable v).all (fun link => decide (link.position.track ≠ .incoming 0 0)) = true :=
  by decide

example : ((positions 1).map fun u => (successorTable u).length).sum = 96 := by decide
example : (usedTrackOffsets 1).length = 13 := by decide
example : (flipSite 0 (0 : Site 1)).column.val = 1 ∧ (flipSite 0 (0 : Site 1)).row.val = 0 ∧
    (flipSite 1 (0 : Site 1)).column.val = 0 ∧ (flipSite 1 (0 : Site 1)).row.val = 1 := by decide

private def incidentNumbers {q : ℕ} (edges : List (Incident q)) : List (ℕ × ℕ × ℕ) :=
  edges.map fun e => (e.position.track.number.val, e.position.site.val, e.useIndex.val)

attribute [local cbv_eval] List.insertionSort_cons List.insertionSort_nil
  List.orderedInsert_cons List.orderedInsert_nil

-- The computation port is the R0 use index. On a descent the site member comes first
-- and the destination port second in the code, while the list sorts by port then site.
example : let h : Position 1 := ⟨.computation, 1⟩
    let i : Position 1 := ⟨.incoming 1 0, 1⟩
    (incidentNumbers (successors h) == [(1, 1, 0), (2, 1, 1)]) = true ∧
      (incidentNumbers (successors h) == [(1, 1, 1), (2, 1, 0)]) = false ∧
      (incidentNumbers (successors i) == [(3, 0, 0), (3, 1, 2), (4, 0, 1), (4, 1, 3)]) = true ∧
      (incidentNumbers (successors i) == [(3, 0, 0), (3, 1, 1), (4, 0, 2), (4, 1, 3)]) = false := by
  cbv

private def listsAgreeAtTwo : Bool :=
  (positions 1).all fun v =>
    (successorTable v).all (fun e => (predecessorTable e.position).contains ⟨v, e.useIndex⟩) &&
      (predecessorTable v).all (fun e => (successorTable e.position).contains ⟨v, e.useIndex⟩)

-- A turn from outgoing level zero to the next site uses index 4 on both lists.
example : let u : Position 1 := ⟨.outgoing 0 0, 0⟩
    let v : Position 1 := ⟨.incoming 0 0, 1⟩
    listsAgreeAtTwo = true ∧ ⟨u, 4⟩ ∈ predecessors v ∧ ⟨u, 5⟩ ∉ predecessors v ∧
      ⟨⟨.outgoing 0 0, 1⟩, 4⟩ ∉ predecessors v := by
  simp only [predecessors, incidentOrder, List.mem_insertionSort]
  decide +kernel

private def candidateOrder {q : ℕ} (order : List (Position q)) : Bool :=
  let ranks := order.zipIdx.foldl
    (fun (acc : Array ℕ) (v, rank) => acc.setIfInBounds v.number.val rank)
    (Array.replicate (D q * siteCount q) order.length)
  (positions q).all fun u => (successorTable u).all fun edge =>
    decide (ranks.getD u.number.val order.length < ranks.getD edge.position.number.val order.length ∧
      compareBlockKeys u.blockKey edge.position.blockKey = .lt)

-- At M = 4, there are three levels with ascents and descents.
example : (positions 2).all (fun v => decide ((predecessorTable v).length = expectedInDegree v ∧
    (successorTable v).length = expectedOutDegree v ∧ (predecessorTable v).length ≤ 6 ∧
    (successorTable v).length ≤ 6)) = true := by decide +kernel

example : (successorTable (⟨.outgoing 3 0, 0⟩ : Position 2)).length ≠ 6 := by decide

example : let order := orderedPositions 2
    order.length = 272 ∧ (order.map fun v => v.number.val).Nodup ∧
      candidateOrder order = true ∧ candidateOrder order.reverse = false := by
  decide +kernel

example : let n := ((positions 2).map fun u => (successorTable u).length).sum
    n = 960 ∧ n ≠ 4 * 96 := by decide +kernel

-- Parallel edges must be split as distinct occurrences in a degree-four pair multigraph.
example : (colorPairs 1 #[(0, 0), (0, 0), (0, 0), (0, 0)]).1.toList = [3, 1, 2, 0] := by
  decide +kernel

private def repeatedOutput : NormalCircuit 1 3 := ⟨#[0], #[], fun _ => 0⟩

-- The repeated output wire contributes three demands and one additional copy.
example : repeatedOutput.demand ⟨0, by decide⟩ = 3 ∧ repeatedOutput.siteDemand = 7 := by decide
example : forwardMatching 4 #[(⟨0, 4⟩ : Obfuscation.Universal.WireDemand), ⟨2, 4⟩] = false :=
  by decide

private def repeatedConstantsAndNot : def_circuit 3 4 :=
  ⟨.gate (.gate (.gate .empty ⟨Boolean.Op.const false, Fin.elim0⟩)
    ⟨Boolean.Op.const false, Fin.elim0⟩) ⟨Boolean.Op.not, fun _ => .input 1⟩,
    fun i => if i.val = 1 then .gate 0 else if i.val = 2 then .gate 1 else .gate 2⟩

-- Only input 1 is referenced. The two false gates merge and the NOT keeps its one argument.
example : let C := normalize repeatedConstantsAndNot
    C.inputs.toList.map Fin.val = [1] ∧ C.inputs.toList.map Fin.val ≠ [0, 1, 2] ∧
      C.gates.toList.map NormalGate.arguments = [[0]] ∧ List.ofFn C.output = [3, 1, 1, 3] ∧
      C.demands.toList = [1, 2, 0, 2] := by decide +kernel

example : (List.range 8).all (fun row =>
    let x : def_bits 3 := fun i => row.testBit i.val
    decide (List.ofFn ((normalize repeatedConstantsAndNot).eval x) =
      List.ofFn (evalCircuit repeatedConstantsAndNot x))) = true ∧
    List.ofFn ((normalize repeatedConstantsAndNot).eval (fun _ => false)) ≠
      [false, false, false, false] := by decide +kernel

private def boundaryCircuit : NormalCircuit 1 1 := ⟨#[0], #[], fun _ => 0⟩

private def boundaryOutputs (compiled : Compilation 1 1 1) : ℕ × ℕ × Bool × Bool × Bool × Bool :=
  ((compiled.selected.output 0).number.val, (compiled.complete.output 0).number.val,
    compiled.selected.eval (fun _ => false) 0, compiled.selected.eval (fun _ => true) 0,
    compiled.complete.eval (fun _ => false) 0, compiled.complete.eval (fun _ => true) 0)

private theorem predecessor_get {q : ℕ} (v : Position q) (i : Fin (predecessors v).length) :
    (predecessors v).get i = (predecessors v)[i.val]?.getD ⟨v, 0⟩ := by
  rw [List.get_eq_getElem, getElem?_pos (predecessors v) i.val i.isLt]
  rfl

-- The optional lookup can reduce after the sorting equations rewrite the dependent list.
attribute [local cbv_eval] predecessor_get

-- One referenced input, the two constants and one output occupy exactly the four sites.
example : let result := (compile 1 boundaryCircuit).map boundaryOutputs
    boundaryCircuit.siteDemand = siteCount 1 ∧
      (result == some (3, 3, false, true, false, true)) = true ∧
      (result == some (0, 0, false, true, false, true)) = false := by cbv

example : (compile 1 (⟨#[0], #[], fun _ => 0⟩ : NormalCircuit 1 2)).isNone = true := by
  decide +kernel

private def binaryFanOut : NormalCircuit 1 3 := ⟨#[0], #[.binary 0 0 Bool.and], fun _ => 3⟩

-- Evaluate each layout once per input before reading its designated outputs.
private def layoutReadout {q N o : ℕ} (layout : Layout q N o) : List ℕ × List (List Bool) :=
  (List.ofFn fun i => (layout.output i).number.val,
    (List.range (2 ^ N)).map fun row =>
      let values := layout.values fun i => row.testBit i.val
      List.ofFn fun i => values (layout.output i))

private def fanOutReadout : Option ((List ℕ × List (List Bool)) × (List ℕ × List (List Bool))) :=
  (compile 2 binaryFanOut).map fun c => (layoutReadout c.selected, layoutReadout c.complete)

private def fanOutExpected : List ℕ × List (List Bool) :=
  ([13, 14, 15], [[false, false, false], [true, true, true]])

-- The binary gate reads its argument twice and feeds three output copies.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1900000 in
set_option maxHeartbeats 3000000 in
private theorem fanOutReadout_eq : fanOutReadout = some (fanOutExpected, fanOutExpected) := by
  cbv

example : binaryFanOut.demand ⟨3, by decide⟩ = 3 ∧ binaryFanOut.siteDemand = 8 ∧
    fanOutReadout = some (fanOutExpected, fanOutExpected) ∧
    fanOutReadout ≠ some (fanOutExpected, ([12, 14, 15], fanOutExpected.2)) ∧
    fanOutReadout ≠ some (fanOutExpected, (fanOutExpected.1, [[false, false, false], [true, false, true]])) := by
  rw [fanOutReadout_eq]
  exact ⟨by decide, by decide, rfl, by decide, by decide⟩

private def networkFixtureEncoding :
    (List (ℕ × (ℕ × ℕ × Bool × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ) ↪ List Bool :=
  let encLinks := encList (encProd encNat encNat)
  let encKey := encProd encNat (encProd encNat (encProd encBool encNat))
  let encRecord := encProd encNat (encProd encKey (encProd encLinks encLinks))
  encProd (encList encRecord) (encList encNat)

private def networkFixture (useIndex firstPosition : ℕ) : List Bool :=
  let incident (edge : Incident 1) := (edge.position.number.val, edge.useIndex.val)
  let rest := (positions 1).tail.map fun v =>
    let (address, kind, level) := v.blockKey
    (v.number.val, (address, kind, decide (level < 0), level.natAbs),
      (predecessors v).map incident, (successors v).map incident)
  let first := (0, (0, 1, false, 0), [(12, 0), (16, 0)], [(4, 0), (8, useIndex)])
  let order := firstPosition :: ((orderedPositions 1).tail.map fun v => v.number.val)
  networkFixtureEncoding (first :: rest, order)

set_option maxRecDepth 4096 in
private theorem networkWord_atTwo : networkWord 1 = networkFixture 1 28 := by
  unfold networkWord networkFixture
  change networkFixtureEncoding _ = networkFixtureEncoding _
  apply congrArg networkFixtureEncoding
  cbv

-- At M = 2, the first record is H at site zero. Its second forward port has index one.
example : networkWord 1 = networkFixture 1 28 ∧ networkWord 1 ≠ networkFixture 0 28 := by
  refine ⟨networkWord_atTwo, ?_⟩
  rw [networkWord_atTwo]
  intro same
  have first : (1 : ℕ) = 0 :=
    congrArg (fun data => ((((data.1.head!).2.2.2)[1]!).2)) (networkFixtureEncoding.injective same)
  cases first

-- In the public order the first position is the level-one incoming port at site zero.
example : networkWord 1 = networkFixture 1 28 ∧ networkWord 1 ≠ networkFixture 1 29 := by
  refine ⟨networkWord_atTwo, ?_⟩
  rw [networkWord_atTwo]
  intro same
  have first : (28 : ℕ) = 29 :=
    congrArg (fun data => data.2.head!) (networkFixtureEncoding.injective same)
  cases first

private def binaryFanOutWord : List Bool :=
  encProd encNat (encProd (encList encNat) (encProd (encList encGateData) (encList encNat)))
    (1, [0], [([0, 0], [false, false, false, true])], [3, 3, 3])

example : normalCircuitWord binaryFanOut = binaryFanOutWord ∧ normalCircuitWord binaryFanOut ≠
    normalCircuitWord { binaryFanOut with gates := #[.binary 0 0 Bool.or] } := by
  decide +kernel

example : normalCircuitWord binaryFanOut = binaryFanOutWord ∧ normalCircuitWord binaryFanOut ≠
    normalCircuitWord { binaryFanOut with output := fun (i : Fin 3) => if i = 1 then 0 else 3 } := by
  decide +kernel

private def wordFixturePosition : Position 1 := ⟨.computation, 0⟩

private def wordFixtureGate (input : Fin 2) (table : Bool → Bool) : Gate wordFixturePosition where
  arity := 1
  arity_le := by decide
  inputs := fun _ => input.cast (by
    rw [predecessors, incidentOrder, List.length_insertionSort]
    decide)
  inOrder := by intro i j h; omega
  table := fun args => table (args 0)

private def wordFixtureCell (input : Fin 2) (table : Bool → Bool) : Cell 1 wordFixturePosition :=
  .gate (wordFixtureGate input table)

example :
    (wordFixtureCell 0 id).word = [true, true] ++ encGateData ([0], [false, true]) ∧
      (wordFixtureCell 0 id).word ≠ (wordFixtureCell 1 id).word := by
  decide +kernel

example :
    (wordFixtureCell 0 id).word = [true, true] ++ encGateData ([0], [false, true]) ∧
      (wordFixtureCell 0 id).word ≠ (wordFixtureCell 0 Bool.not).word := by
  decide +kernel

private def wordFixtureLayout : Layout 1 1 1 :=
  ⟨fun _ => .const false, fun _ => wordFixturePosition⟩

private def wordFixtureChangedCell : Layout 1 1 1 :=
  { wordFixtureLayout with cell := fun v => .const (v == wordFixturePosition) }

private def wordFixtureChangedOutput : Layout 1 1 1 :=
  { wordFixtureLayout with output := fun _ => ⟨.computation, 1⟩ }

private def wordFixtureLayoutWord : List Bool :=
  encProd (encList encBits) (encList encNat) (List.replicate 36 [false, true, false], [0])

example : layoutWord wordFixtureLayout = wordFixtureLayoutWord ∧
    layoutWord wordFixtureLayout ≠ layoutWord wordFixtureChangedCell := by
  decide +kernel

example : layoutWord wordFixtureLayout = wordFixtureLayoutWord ∧
    layoutWord wordFixtureLayout ≠ layoutWord wordFixtureChangedOutput := by
  decide +kernel

private def wordFixtureCompilation : Compilation 1 1 1 :=
  ⟨wordFixtureLayout, wordFixtureChangedCell, 0⟩

example : compilationWord wordFixtureCompilation =
    encProd encBits encBits (layoutWord wordFixtureLayout, layoutWord wordFixtureChangedCell) ∧
    compilationWord wordFixtureCompilation ≠
    compilationWord { wordFixtureCompilation with selected := wordFixtureChangedCell } := by
  decide +kernel

example : compilationWord wordFixtureCompilation =
    encProd encBits encBits (layoutWord wordFixtureLayout, layoutWord wordFixtureChangedCell) ∧
    compilationWord wordFixtureCompilation ≠
    compilationWord { wordFixtureCompilation with complete := wordFixtureChangedOutput } := by
  decide +kernel

end Obfuscation.Routing
