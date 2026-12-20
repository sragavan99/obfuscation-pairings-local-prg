module

public import Obfuscation.Lib.Routing.FrameCrossings
public import Mathlib.Logic.Relation

/-!
Outside Lean: `Mathlib.Logic.Relation` (`Relation.TransGen.single`, `Relation.TransGen.mono`,
`Relation.TransGen.head`, `Relation.TransGen.tail`) and Lean's `Array.isEmpty_iff`,
`List.mem_filter` and `List.mem_zipIdx_iff_getElem?`.

The frame recursion joins a direct turn, or an ascent, a child path and a
return descent, for each forward request. The depth induction also tracks the
scope of every write and that each routing port has at most one continuation.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)
open Relation (TransGen)

/-- The endpoints of every request are joined by a nonempty path of written edges. -/
def FramePaths {q : ℕ} (r residue : ℕ) (wires : List WireDemand) (edges : PortRelation q) : Prop :=
  ∀ w ∈ wires, ∃ (hr : r < bM q) (u v : Position q),
    framePort ⟨r, hr⟩ residue w.source true = some u ∧ framePort ⟨r, hr⟩ residue w.target false = some v ∧
    TransGen edges u v

/-- Sound edge types, their recursion scope, and the matching property. -/
structure FrameEdges {q : ℕ} (r residue : ℕ) (edges : PortRelation q) : Prop where
  localEdges : ∀ u v, edges u v → Candidate u v ∧ FrameScope r residue true u ∧ FrameScope r residue false v
  uniqueTails : edges.UniqueTails

private theorem frameEarly_outside {q : ℕ} {r : Fin (bM q)} {hn : r.val + 1 < bM q} {residue : ℕ}
    {wires : List WireDemand} {colors : Array ℕ} {rows : List (WireDemand × ℕ)}
    {u v : Position q} (edge : ((TurnEdges r residue wires).union (CrossingEdges r hn residue colors rows)) u v)
    (res : ℕ) : ¬ FrameScope (r.val + 1) res true u ∧ ¬ FrameScope (r.val + 1) res false v := by
  rcases edge with ⟨w, _, _, hu, hv⟩ | crosses
  · constructor <;> intro h
    · have tr := h.2
      rw [(framePort_coordinates hu).2] at tr
      change r.val + 1 ≤ r.val at tr
      omega
    · have tr := h.2
      rw [(framePort_coordinates hv).2] at tr
      change r.val + 1 ≤ r.val at tr
      omega
  · exact CrossingEdges.outside_child crosses res

private theorem turnsCross_distinct {q n : ℕ} {r : Fin (bM q)} {hn : r.val + 1 < bM q} {residue : ℕ}
    {wires : List WireDemand} {crossed : Array WireDemand} {colors : Array ℕ}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands n wires)
    (filter : crossed.toList = (wires.filter fun w => w.source / 4 != w.target / 4)) :
    let t := TurnEdges r residue wires
    let c := CrossingEdges r hn residue colors crossed.zipIdx.toList
    t.SeparateTails c ∧ t.SeparateHeads c := by
  have memCross (x : WireDemand × ℕ) (hx : x ∈ crossed.zipIdx.toList) :
      x.1 ∈ wires ∧ x.1.source / 4 ≠ x.1.target / 4 := by
    rcases x with ⟨w, i⟩
    obtain ⟨hi, eq⟩ := zipRequest_entry hx
    have h : w ∈ crossed.toList := eq ▸ Array.getElem_mem_toList hi
    rw [filter] at h
    obtain ⟨mem, test⟩ := List.mem_filter.1 h
    exact ⟨mem, by simpa using test⟩
  constructor
  · intro u v w a b
    obtain ⟨x, mx, pair, hx, _⟩ := a
    obtain ⟨y, my, ports, whereTo⟩ := b
    rcases whereTo with ⟨eq, _⟩ | ⟨eq, _⟩
    · have same := framePort_injective inside hx (eq.symm ▸ ports.parentAt true)
      have req : x = y.1 := List.inj_on_of_nodup_map valid.sourceUnique mx (memCross y my).1 same
      exact (memCross y my).2 (req ▸ pair)
    · have ne : u.track ≠ (ports.child false).track := by
        rw [(framePort_coordinates hx).2, (framePort_coordinates (ports.childAt false)).2]
        simp
      exact ne (congrArg Position.track eq)
  · intro u w v a b
    obtain ⟨x, mx, pair, _, hx⟩ := a
    obtain ⟨y, my, ports, whereTo⟩ := b
    rcases whereTo with ⟨_, eq⟩ | ⟨_, eq⟩
    · have ne : v.track ≠ (ports.child true).track := by
        rw [(framePort_coordinates hx).2, (framePort_coordinates (ports.childAt true)).2]
        simp
      exact ne (congrArg Position.track eq)
    · have same := framePort_injective inside hx (eq.symm ▸ ports.parentAt false)
      have req : x = y.1 := List.inj_on_of_nodup_map valid.targetUnique mx (memCross y my).1 same
      exact (memCross y my).2 (req ▸ pair)

private theorem FrameEdges.early {q m layers : ℕ} {r : Fin (bM q)} {hn : r.val + 1 < bM q} {residue : ℕ}
    {wires : List WireDemand} {crossed : Array WireDemand} {colors : Array ℕ}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands (2 ^ layers) wires) (crossValid : ForwardDemands (2 ^ layers) crossed.toList)
    (filter : crossed.toList = (wires.filter fun w => w.source / 4 != w.target / 4))
    (coloring : PairColoring m (framePairs crossed) colors) :
    FrameEdges r.val residue ((TurnEdges r residue wires).union (CrossingEdges r hn residue colors crossed.zipIdx.toList)) := by
  have sep := turnsCross_distinct (hn := hn) (colors := colors) inside valid filter
  refine ⟨?_, (TurnEdges.uniqueTails inside valid).union
    (CrossingEdges.uniqueTails inside crossValid coloring (fun _ h => h)) sep.1⟩
  intro u v h
  rcases h with turns | crosses
  · exact TurnEdges.valid inside valid turns
  · exact CrossingEdges.valid inside coloring (fun _ h => h) crosses

private theorem FrameEdges.withChildren {q : ℕ} {r : Fin (bM q)} {hn : r.val + 1 < bM q} {residue : ℕ}
    {wires : List WireDemand} {colors : Array ℕ} {rows : List (WireDemand × ℕ)} {lo hi : PortRelation q}
    (inside : residue < 2 ^ r.val)
    (early : FrameEdges r.val residue ((TurnEdges r residue wires).union (CrossingEdges r hn residue colors rows)))
    (lower : FrameEdges (r.val + 1) residue lo) (higher : FrameEdges (r.val + 1) (residue + 2 ^ r.val) hi) :
    FrameEdges r.val residue ((((TurnEdges r residue wires).union (CrossingEdges r hn residue colors rows)).union lo).union hi) := by
  have withLow := early.uniqueTails.union lower.uniqueTails
    (fun u v w a b => (frameEarly_outside a residue).1 (lower.localEdges u w b).2.1)
  refine ⟨?_, withLow.union higher.uniqueTails ?_⟩
  · intro u v member
    rcases member with (a | b) | c
    · exact early.localEdges u v a
    · obtain ⟨sound, tail, head⟩ := lower.localEdges u v b
      exact ⟨sound, frameScope_child (child := 0) inside (by simpa using tail),
        frameScope_child (child := 0) inside (by simpa using head)⟩
    · obtain ⟨sound, tail, head⟩ := higher.localEdges u v c
      exact ⟨sound, frameScope_child (child := 1) inside (by simpa using tail),
        frameScope_child (child := 1) inside (by simpa using head)⟩
  · intro u v w a b
    have upper := (higher.localEdges u w b).2.1
    rcases a with a | a
    · exact (frameEarly_outside a _).1 upper
    · exact frameScope_children_disjoint (lower.localEdges u v a).2.1 upper

private theorem combineChildUpdates {q n : ℕ} {r : Fin (bM q)} {hn : r.val + 1 < bM q} {residue : ℕ}
    {wires : List WireDemand} {crossed : Array WireDemand} {colors : Array ℕ}
    {before turned crossedState lowerState after : PortRouting q} {lo hi : PortRelation q}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands n wires)
    (filter : crossed.toList = (wires.filter fun w => w.source / 4 != w.target / 4))
    (turn : PortUpdate before turned (TurnEdges r residue wires))
    (cross : PortUpdate turned crossedState (CrossingEdges r hn residue colors crossed.zipIdx.toList))
    (lower : PortUpdate crossedState lowerState lo) (higher : PortUpdate lowerState after hi)
    (lowerShape : FrameEdges (r.val + 1) residue lo) (higherShape : FrameEdges (r.val + 1) (residue + 2 ^ r.val) hi) :
    PortUpdate before after ((((TurnEdges r residue wires).union (CrossingEdges r hn residue colors crossed.zipIdx.toList)).union lo).union hi) := by
  have early := turn.union cross (turnsCross_distinct (hn := hn) (colors := colors) inside valid filter).2
  have withLow := early.union lower
    (fun u w v a b => (frameEarly_outside a residue).2 (lowerShape.localEdges w v b).2.2)
  apply withLow.union higher
  intro u w v a b
  have tooHigh := (higherShape.localEdges w v b).2.2
  rcases a with a | a
  · exact (frameEarly_outside a _).2 tooHigh
  · exact frameScope_children_disjoint (lowerShape.localEdges u v a).2.2 tooHigh

private theorem turnsPath {q layers residue : ℕ} {r : Fin (bM q)} {wires : List WireDemand}
    (width : r.val + layers = bM q) (inside : residue < 2 ^ r.val) (valid : ForwardDemands (2 ^ layers) wires)
    {w : WireDemand} (member : w ∈ wires) (pair : w.source / 4 = w.target / 4) :
    ∃ u v : Position q, framePort r residue w.source true = some u ∧ framePort r residue w.target false = some v ∧
      TransGen (TurnEdges r residue wires) u v := by
  obtain ⟨forward, fit⟩ := valid.forward w member
  obtain ⟨u, src⟩ := framePort_exists r width inside (forwardSource_lt forward fit) true
  obtain ⟨v, tgt⟩ := framePort_exists r width inside fit false
  exact ⟨u, v, src, tgt, TransGen.single ⟨w, member, pair, src, tgt⟩⟩

private theorem crossingPath {q layers residue : ℕ} {r : Fin (bM q)} {hn : r.val + 1 < bM q}
    {crossed : Array WireDemand} {colors : Array ℕ} {lo hi : PortRelation q}
    (width : r.val + 1 + layers = bM q) (inside : residue < 2 ^ r.val)
    (crossValid : ForwardDemands (2 ^ (layers + 1)) crossed.toList)
    (coloring : PairColoring (2 ^ layers) (framePairs crossed) colors)
    (lower : FramePaths (r.val + 1) residue (childRequests crossed colors 0) lo)
    (higher : FramePaths (r.val + 1) (residue + 2 ^ r.val) (childRequests crossed colors 1) hi)
    {w : WireDemand} (member : w ∈ crossed.toList) :
    ∃ u v : Position q, framePort r residue w.source true = some u ∧ framePort r residue w.target false = some v ∧
      TransGen (((CrossingEdges r hn residue colors crossed.zipIdx.toList).union lo).union hi) u v := by
  obtain ⟨i, hi', eq⟩ := List.mem_iff_getElem.1 member
  have row : (w, i) ∈ crossed.zipIdx.toList := by
    rw [Array.toList_zipIdx, List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi', eq]
  let color := colors.getD i 0
  have range : color < 4 := coloring.requestRange row
  have ⟨ord, fit⟩ := crossValid.forward w member
  obtain ⟨ports⟩ := CrossingPorts.exists_of_bounds r hn width inside range ord fit
  have joinLo : (CrossingEdges r hn residue colors crossed.zipIdx.toList) ≤
      (((CrossingEdges r hn residue colors crossed.zipIdx.toList).union lo).union hi) := fun _ _ e => Or.inl (Or.inl e)
  have ascend := joinLo (ports.parent true) (ports.child true) ⟨(w, i), row, ports, Or.inl ⟨rfl, rfl⟩⟩
  have descend := joinLo (ports.child false) (ports.parent false) ⟨(w, i), row, ports, Or.inr ⟨rfl, rfl⟩⟩
  have assigned : childDemand w color ∈ childRequests crossed colors (color / 2) :=
    List.mem_map.2 ⟨(w, i), List.mem_filter.2 ⟨row, beq_self_eq_true _⟩, rfl⟩
  have which : color / 2 = 0 ∨ color / 2 = 1 := by omega
  refine ⟨ports.parent true, ports.parent false, ports.parentAt true, ports.parentAt false, ?_⟩
  have fromPort := ports.childAt true
  have toPort := ports.childAt false
  rcases which with h | h
  · rw [h] at assigned
    obtain ⟨_, u, v, src, tgt, path⟩ := lower _ assigned
    have from' : framePort ⟨r.val + 1, hn⟩ residue (childDemand w color).source true = some (ports.child true) := by
      change framePort ⟨r.val + 1, hn⟩ (residue + (color / 2) * 2 ^ r.val) _ true = _ at fromPort
      simpa only [h, Nat.zero_mul, Nat.add_zero, sideSlot, Bool.not_true, Bool.false_eq_true, ite_false] using fromPort
    have to' : framePort ⟨r.val + 1, hn⟩ residue (childDemand w color).target false = some (ports.child false) := by
      change framePort ⟨r.val + 1, hn⟩ (residue + (color / 2) * 2 ^ r.val) _ false = _ at toPort
      simpa only [h, Nat.zero_mul, Nat.add_zero, sideSlot, Bool.not_false, ite_true] using toPort
    obtain rfl := Option.some.inj (src.symm.trans from')
    obtain rfl := Option.some.inj (tgt.symm.trans to')
    have inner : TransGen (((CrossingEdges r hn residue colors crossed.zipIdx.toList).union lo).union hi)
        (ports.child true) (ports.child false) := TransGen.mono (fun _ _ e => Or.inl (Or.inr e)) _ _ path
    exact (inner.head ascend).tail descend
  · rw [h] at assigned
    obtain ⟨_, u, v, src, tgt, path⟩ := higher _ assigned
    have from' : framePort ⟨r.val + 1, hn⟩ (residue + 2 ^ r.val) (childDemand w color).source true = some (ports.child true) := by
      change framePort ⟨r.val + 1, hn⟩ (residue + (color / 2) * 2 ^ r.val) _ true = _ at fromPort
      simpa only [h, Nat.one_mul, sideSlot, Bool.not_true, Bool.false_eq_true, ite_false] using fromPort
    have to' : framePort ⟨r.val + 1, hn⟩ (residue + 2 ^ r.val) (childDemand w color).target false = some (ports.child false) := by
      change framePort ⟨r.val + 1, hn⟩ (residue + (color / 2) * 2 ^ r.val) _ false = _ at toPort
      simpa only [h, Nat.one_mul, sideSlot, Bool.not_false, ite_true] using toPort
    obtain rfl := Option.some.inj (src.symm.trans from')
    obtain rfl := Option.some.inj (tgt.symm.trans to')
    have inner : TransGen (((CrossingEdges r hn residue colors crossed.zipIdx.toList).union lo).union hi)
        (ports.child true) (ports.child false) := TransGen.mono (fun _ _ e => Or.inr e) _ _ path
    exact (inner.head ascend).tail descend

private theorem filteredCrosses {n : ℕ} {wires crossed : Array WireDemand}
    (valid : ForwardDemands n wires.toList)
    (filter : crossed.toList = (wires.toList.filter fun w => w.source / 4 != w.target / 4)) :
    ∀ w ∈ crossed.toList, w.source / 4 < w.target / 4 := by
  intro w mem
  rw [filter] at mem
  obtain ⟨member, test⟩ := List.mem_filter.1 mem
  have order := (valid.forward w member).1
  have monotone := Nat.div_le_div_right (c := 2) (Nat.le_of_lt order)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at monotone
  have unequal : w.source / 4 ≠ w.target / 4 := by simpa using test
  exact Nat.lt_of_le_of_ne monotone unequal

private theorem nextLevel_exists {q layers : ℕ} {r : Fin (bM q)} {wires : Array WireDemand}
    (width : r.val + (layers + 1) = bM q)
    (valid : ForwardDemands (2 ^ (layers + 1)) wires.toList)
    (crossed : ∀ w ∈ wires.toList, w.source / 4 < w.target / 4) (nonempty : wires.isEmpty ≠ true) :
    r.val + 1 < bM q := by
  by_contra noNext
  have small : layers = 0 := by omega
  have nil : wires.toList = [] := List.eq_nil_iff_forall_not_mem.2 fun w mem => by
    have ord := crossed w mem
    have bounded := (valid.forward w mem).2
    rw [small] at bounded
    change w.target < 4 at bounded
    omega
  exact nonempty (Array.isEmpty_iff.2 (Array.toList_eq_nil_iff.1 nil))

private theorem routeFrame_step {q layers r residue : ℕ} {wires crossed low high : Array WireDemand}
    {before turned routed lower after : PortRouting q} (hr : r < bM q) (next : r + 1 < bM q)
    (turnRun : routeTurns ⟨r, hr⟩ residue wires
      { before with wordWork := before.wordWork + 64 * (wires.size + 1) } = some (turned, crossed))
    (nonempty : crossed.isEmpty ≠ true)
    (splitRun : let cs := colorPairs (2 ^ layers) (framePairs crossed)
      routeCrossings ⟨r, hr⟩ ⟨r + 1, next⟩ residue crossed cs.1
        { turned with wordWork := turned.wordWork + cs.2 + 128 * crossed.size } = some (routed, low, high))
    (lowerRun : routeFrame q layers (r + 1) residue low routed = some lower)
    (higherRun : routeFrame q layers (r + 1) (residue + 2 ^ r) high lower = some after) :
    routeFrame q (layers + 1) r residue wires before = some after := by
  rw [routeFrame, dite_eq_left hr]
  refine Option.bind_eq_some_iff.2 ⟨(turned, crossed), turnRun, ?_⟩
  change (if crossed.isEmpty then some turned else (if h : r + 1 < bM q then _ else none)) = some after
  rw [ite_eq_right nonempty, dite_eq_left next]
  have colored : ∃ colors work, colorPairs (2 ^ layers) (framePairs crossed) = (colors, work) := by
    rcases colorPairs (2 ^ layers) (framePairs crossed) with ⟨colors, charge⟩
    exact ⟨colors, charge, rfl⟩
  obtain ⟨colors, work, colorEq⟩ := colored
  have colorEq' : colorPairs (2 ^ layers) (crossed.map fun w => (w.source / 4, w.target / 4)) = (colors, work) := colorEq
  rw [colorEq']
  dsimp only at splitRun
  rw [colorEq] at splitRun
  exact Option.bind_eq_some_iff.2 ⟨(routed, low, high), splitRun,
    Option.bind_eq_some_iff.2 ⟨lower, lowerRun, higherRun⟩⟩

/-- The concrete routing recursion succeeds and stores candidate paths for every request. -/
theorem routeFrame_spec {q : ℕ} (layers r residue : ℕ) (width : r + layers = bM q) (inside : residue < 2 ^ r)
    (wires : Array WireDemand) (valid : ForwardDemands (2 ^ layers) wires.toList) (before : PortRouting q)
    (size : before.previous.size = D q * siteCount q) :
    ∃ after edges, routeFrame q layers r residue wires before = some after ∧ PortUpdate before after edges ∧
      FrameEdges r residue edges ∧ FramePaths r residue wires.toList edges := by
  induction layers generalizing r residue wires before with
  | zero =>
    have nil : wires.toList = [] := List.eq_nil_iff_forall_not_mem.2 fun w mem => by
      have ⟨order, bounded⟩ := valid.forward w mem
      change w.target < 2 at bounded
      omega
    have empty : wires.isEmpty = true := Array.isEmpty_iff.2 (Array.toList_eq_nil_iff.1 nil)
    refine ⟨before, .empty, by simp [routeFrame, empty], PortUpdate.same rfl,
      ⟨fun _ _ h => h.elim, fun _ _ _ h _ => h.elim⟩, ?_⟩
    simp [FramePaths, nil]
  | succ layers ih =>
    have hr : r < bM q := by omega
    let level : Fin (bM q) := ⟨r, hr⟩
    let turnStart := { before with wordWork := before.wordWork + 64 * (wires.size + 1) }
    obtain ⟨turned, crossed, turnRun, turnList, turnUpdate⟩ :=
      routeTurns_spec level width inside wires valid turnStart size
    have first : PortUpdate before turned (TurnEdges level residue wires.toList) :=
      ⟨turnUpdate.size, turnUpdate.writes, turnUpdate.preserves⟩
    by_cases empty : crossed.isEmpty = true
    · refine ⟨turned, TurnEdges level residue wires.toList, ?_, first,
        ⟨fun _ _ => TurnEdges.valid inside valid, TurnEdges.uniqueTails inside valid⟩, ?_⟩
      · rw [routeFrame, dite_eq_left hr]
        refine Option.bind_eq_some_iff.2 ⟨(turned, crossed), turnRun, ?_⟩
        change (if crossed.isEmpty then some turned else _) = some turned
        rw [ite_eq_left empty]
      · intro w mem
        have same : w.source / 4 = w.target / 4 := by
          by_contra h
          have inCross : w ∈ crossed.toList := by
            rw [turnList]
            exact List.mem_filter.2 ⟨mem, by simpa using h⟩
          rw [Array.isEmpty_iff.1 empty] at inCross
          simp at inCross
        obtain ⟨u, v, atSource, atTarget, path⟩ := turnsPath (r := level) width inside valid mem same
        exact ⟨hr, u, v, atSource, atTarget, path⟩
    · have crossValid := valid.sublist (show List.Sublist crossed.toList wires.toList by
        rw [turnList]; exact List.filter_sublist)
      have crossing := filteredCrosses valid turnList
      have next : r + 1 < bM q := nextLevel_exists (r := level) width crossValid crossing empty
      have childWidth : r + 1 + layers = bM q := by omega
      have highInside : residue + 2 ^ r < 2 ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      have lowInside : residue < 2 ^ (r + 1) := Nat.lt_of_lt_of_le inside
        (Nat.pow_le_pow_right (by decide) (by omega))
      have contracted := framePairs_spec (m := 2 ^ layers) (wires := crossed) (by
        simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ layers) 2] using crossValid)
      let colors := colorPairs (2 ^ layers) (framePairs crossed)
      have coloring : PairColoring (2 ^ layers) (framePairs crossed) colors.1 :=
        colorPairs_spec contracted.1 contracted.2
      let crossStart := { turned with wordWork := turned.wordWork + colors.2 + 128 * crossed.size }
      obtain ⟨routed, low, high, splitRun, lowerList, higherList, splitUpdate⟩ :=
        routeCrossings_spec level next childWidth inside crossed crossValid colors.1 coloring crossStart (first.size.trans size)
      have second : PortUpdate turned routed (CrossingEdges level next residue colors.1 crossed.zipIdx.toList) :=
        ⟨splitUpdate.size, splitUpdate.writes, splitUpdate.preserves⟩
      have lowerDemands : ForwardDemands (2 ^ layers) low.toList := by
        rw [lowerList]
        apply childRequests_forward _ coloring crossing
        simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ layers) 2] using crossValid
      have higherDemands : ForwardDemands (2 ^ layers) high.toList := by
        rw [higherList]
        apply childRequests_forward _ coloring crossing
        simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ layers) 2] using crossValid
      obtain ⟨lower, lo, lowerRun, lowerUpdate, lowerShape, lowerPaths⟩ :=
        ih (r + 1) residue childWidth lowInside low lowerDemands routed (second.size.trans (first.size.trans size))
      obtain ⟨after, hi, higherRun, higherUpdate, higherShape, higherPaths⟩ :=
        ih (r + 1) (residue + 2 ^ r) childWidth highInside high higherDemands lower (lowerUpdate.size.trans (second.size.trans (first.size.trans size)))
      let turns := TurnEdges level residue wires.toList
      let crosses := CrossingEdges level next residue colors.1 crossed.zipIdx.toList
      let edges := (((turns.union crosses).union lo).union hi)
      have update : PortUpdate before after edges := combineChildUpdates inside valid turnList first second
        lowerUpdate higherUpdate lowerShape higherShape
      have early : FrameEdges r residue (turns.union crosses) :=
        FrameEdges.early (r := level) (hn := next) inside valid crossValid turnList coloring
      have shape : FrameEdges r residue edges :=
        FrameEdges.withChildren (r := level) inside early lowerShape higherShape
      refine ⟨after, edges, ?_, update, shape, ?_⟩
      · exact routeFrame_step hr next turnRun empty splitRun lowerRun higherRun
      · intro w mem
        by_cases same : w.source / 4 = w.target / 4
        · obtain ⟨u, v, atSource, atTarget, path⟩ := turnsPath (r := level) width inside valid mem same
          exact ⟨hr, u, v, atSource, atTarget, TransGen.mono (fun _ _ e => Or.inl (Or.inl (Or.inl e))) _ _ path⟩
        · have inCross : w ∈ crossed.toList := by
            rw [turnList]
            exact List.mem_filter.2 ⟨mem, by simpa using same⟩
          rw [lowerList] at lowerPaths
          rw [higherList] at higherPaths
          obtain ⟨u, v, atSource, atTarget, path⟩ :=
            crossingPath (r := level) (hn := next) childWidth inside crossValid coloring lowerPaths higherPaths inCross
          have lift : ((crosses.union lo).union hi) ≤ edges := by
            rintro u v ((a | b) | c)
            · exact Or.inl (Or.inl (Or.inr a))
            · exact Or.inl (Or.inr b)
            · exact Or.inr c
          exact ⟨hr, u, v, atSource, atTarget, TransGen.mono lift _ _ path⟩

end Obfuscation.Routing

end
