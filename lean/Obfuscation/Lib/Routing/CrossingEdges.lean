module

public import Obfuscation.Lib.Routing.FrameTurns

/-!
Outside Lean: Lean's `Nat.eq_of_mul_eq_mul_right` and `List.Nodup` lemmas.

A crossing request selects four ports. Its ascent connects the two outgoing
ports, and its descent connects the two incoming ports. Parent port indices
are unique by the request matching. The colour property keeps the child
indices unique even for requests that contract to parallel edges.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

structure CrossingPorts {q : ℕ} (r : Fin (bM q)) (next : r.val + 1 < bM q)
    (residue color : ℕ) (wire : WireDemand) where
  parent : Bool → Position q
  child : Bool → Position q
  parentAt : ∀ out, framePort r residue (sideSlot (!out) wire) out = some (parent out)
  childAt : ∀ out, framePort ⟨r.val + 1, next⟩ (residue + color / 2 * 2 ^ r.val)
    (sideSlot (!out) (childDemand wire color)) out = some (child out)

theorem CrossingPorts.exists_of_bounds {q : ℕ} (r : Fin (bM q)) (next : r.val + 1 < bM q)
    {layers residue color : ℕ} {wire : WireDemand} (width : r.val + 1 + layers = bM q)
    (inside : residue < 2 ^ r.val) (range : color < 4)
    (forward : wire.source / 2 < wire.target / 2) (bound : wire.target < 2 * 2 ^ (layers + 1)) :
    Nonempty (CrossingPorts r next residue color wire) := by
  have parentBound (out : Bool) : sideSlot (!out) wire < 2 * 2 ^ (layers + 1) := by
    cases out
    · exact bound
    · exact forwardSource_lt forward bound
  have childBound (out : Bool) : sideSlot (!out) (childDemand wire color) < 2 * 2 ^ layers := by
    rw [childDemand_slot]
    have hi := parentBound out
    rw [Nat.pow_succ] at hi
    omega
  let childResidue := residue + color / 2 * 2 ^ r.val
  have childInside : childResidue < 2 ^ (r.val + 1) := frameChild_residue_lt inside (by omega)
  have parentFits : r.val + (layers + 1) = bM q := by omega
  have parentExists (out : Bool) := framePort_exists r parentFits inside (parentBound out) out
  have childExists (out : Bool) := framePort_exists ⟨r.val + 1, next⟩ width childInside (childBound out) out
  choose parent hp using parentExists
  choose child hc using childExists
  exact ⟨⟨parent, child, hp, hc⟩⟩

def CrossingPorts.Edges {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue color : ℕ} {wire : WireDemand} (p : CrossingPorts r next residue color wire) : PortRelation q :=
  (PortRelation.singleton (p.parent true) (p.child true)).union
    (PortRelation.singleton (p.child false) (p.parent false))

def CrossingEdges {q : ℕ} (r : Fin (bM q)) (next : r.val + 1 < bM q)
    (residue : ℕ) (colors : Array ℕ) (requests : List (WireDemand × ℕ)) : PortRelation q :=
  fun u v => ∃ x ∈ requests, ∃ port : CrossingPorts r next residue (colors.getD x.2 0) x.1, port.Edges u v

theorem CrossingPorts.parent_ne_child {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue colA colB : ℕ} {a b : WireDemand}
    (p : CrossingPorts r next residue colA a) (s : CrossingPorts r next residue colB b) (out other : Bool) :
    p.parent out ≠ s.child other := by
  intro eq
  have parentTrack := (framePort_coordinates (p.parentAt out)).2
  have childTrack := (framePort_coordinates (s.childAt other)).2
  rw [eq, childTrack] at parentTrack
  cases out <;> cases other <;> simp [Fin.ext_iff] at parentTrack

theorem CrossingPorts.same_parent {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue colA colB : ℕ} {a b : WireDemand}
    (p : CrossingPorts r next residue colA a) (s : CrossingPorts r next residue colB b)
    (inside : residue < 2 ^ r.val) (out : Bool) (same : p.parent out = s.parent out) :
    sideSlot (!out) a = sideSlot (!out) b :=
  framePort_injective inside (same ▸ p.parentAt out) (s.parentAt out)

theorem CrossingPorts.same_child {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue colA colB : ℕ} {a b : WireDemand}
    (p : CrossingPorts r next residue colA a) (s : CrossingPorts r next residue colB b)
    (inside : residue < 2 ^ r.val) (hA : colA < 4) (hB : colB < 4) (out : Bool) (same : p.child out = s.child out) :
    colA / 2 = colB / 2 ∧ sideSlot (!out) (childDemand a colA) = sideSlot (!out) (childDemand b colB) := by
  have resA := frameChild_residue_lt inside (show colA / 2 < 2 by omega)
  have resB := frameChild_residue_lt inside (show colB / 2 < 2 by omega)
  have modA := (framePort_has_scope resA (p.childAt out)).1
  have modB := (framePort_has_scope resB (s.childAt out)).1
  rw [same, modB] at modA
  have children : colA / 2 = colB / 2 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _)
    (Nat.add_left_cancel modA.symm)
  refine ⟨children, ?_⟩
  have pa := p.childAt out
  rw [same, children] at pa
  exact framePort_injective resB pa (s.childAt out)

theorem CrossingPorts.same_request {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue color : ℕ} {a : WireDemand}
    (p s : CrossingPorts r next residue color a) : p = s := by
  cases p with
  | mk pt pc hp hc =>
    cases s with
    | mk st sc hst hsc =>
      have eqParent : pt = st := funext fun out => Option.some.inj ((hp out).symm.trans (hst out))
      have eqChild : pc = sc := funext fun out => Option.some.inj ((hc out).symm.trans (hsc out))
      subst st sc
      rfl

theorem CrossingPorts.scope_and_candidate {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue color : ℕ} {a : WireDemand} (p : CrossingPorts r next residue color a)
    (inside : residue < 2 ^ r.val) (range : color < 4) {u v : Position q} (edge : p.Edges u v) :
    Candidate u v ∧ FrameScope r.val residue true u ∧ FrameScope r.val residue false v := by
  have inner := frameChild_residue_lt inside (show color / 2 < 2 by omega)
  have childScope (out : Bool) : FrameScope r.val residue (!out) (p.child out) := by
    have coord := framePort_coordinates (p.childAt out)
    have modulo : (p.child out).site.val % 2 ^ (r.val + 1) = residue + color / 2 * 2 ^ r.val :=
      (framePort_has_scope inner (p.childAt out)).1
    have reduce := Nat.mod_mod_of_dvd (p.child out).site.val
      (Nat.pow_dvd_pow 2 (show r.val ≤ r.val + 1 by omega))
    rw [modulo, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt inside] at reduce
    refine ⟨reduce.symm, ?_⟩
    cases out <;> simp [coord.2]
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨frameCrossing_candidate r next inside range (p.parentAt true) (p.childAt true),
      framePort_has_scope inside (p.parentAt true), childScope true⟩
  · exact ⟨frameCrossing_candidate r next inside range (p.parentAt false) (p.childAt false),
      childScope false, framePort_has_scope inside (p.parentAt false)⟩

theorem PairColoring.requestRange {m : ℕ} {wires : Array WireDemand} {colors : Array ℕ}
    (coloring : PairColoring m (framePairs wires) colors) {x : WireDemand × ℕ}
    (mem : x ∈ wires.zipIdx.toList) : colors.getD x.2 0 < 4 := by
  rcases x with ⟨wire, i⟩
  obtain ⟨bound, _⟩ := zipRequest_entry mem
  exact coloring.range i (by simpa [framePairs] using bound)

theorem CrossingEdges.valid {q m : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue : ℕ} {wires : Array WireDemand} {colors : Array ℕ} {rows : List (WireDemand × ℕ)}
    (inside : residue < 2 ^ r.val) (coloring : PairColoring m (framePairs wires) colors)
    (within : rows ⊆ wires.zipIdx.toList) {u v : Position q} (edge : CrossingEdges r next residue colors rows u v) :
    Candidate u v ∧ FrameScope r.val residue true u ∧ FrameScope r.val residue false v := by
  obtain ⟨x, mx, ports, path⟩ := edge
  exact ports.scope_and_candidate inside (coloring.requestRange (within mx)) path

theorem CrossingEdges.outside_child {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue : ℕ} {colors : Array ℕ} {rows : List (WireDemand × ℕ)} {u v : Position q}
    (edge : CrossingEdges r next residue colors rows u v) (res : ℕ) :
    ¬ FrameScope (r.val + 1) res true u ∧ ¬ FrameScope (r.val + 1) res false v := by
  rcases edge with ⟨x, _, ports, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · constructor <;> intro h
    · have tr := h.2
      rw [(framePort_coordinates (ports.parentAt true)).2] at tr
      change r.val + 1 ≤ r.val at tr
      omega
    · have tr := h.2
      rw [(framePort_coordinates (ports.childAt true)).2] at tr
      change r.val + 1 < r.val + 1 at tr
      omega
  · constructor <;> intro h
    · have tr := h.2
      rw [(framePort_coordinates (ports.childAt false)).2] at tr
      change r.val + 1 < r.val + 1 at tr
      omega
    · have tr := h.2
      rw [(framePort_coordinates (ports.parentAt false)).2] at tr
      change r.val + 1 ≤ r.val at tr
      omega

private theorem parent_requests_eq {q m : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue : ℕ} {wires : Array WireDemand} {colors : Array ℕ} {a b : WireDemand × ℕ}
    {p : CrossingPorts r next residue (colors.getD a.2 0) a.1}
    {s : CrossingPorts r next residue (colors.getD b.2 0) b.1}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands m wires.toList)
    (ha : a ∈ wires.zipIdx.toList) (hb : b ∈ wires.zipIdx.toList) {out : Bool}
    (same : p.parent out = s.parent out) : a = b :=
  zipRequest_slot_injective valid (!out) ha hb (p.same_parent s inside out same)

private theorem child_requests_eq {q m : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue : ℕ} {wires : Array WireDemand} {colors : Array ℕ} {a b : WireDemand × ℕ}
    {p : CrossingPorts r next residue (colors.getD a.2 0) a.1}
    {s : CrossingPorts r next residue (colors.getD b.2 0) b.1}
    (inside : residue < 2 ^ r.val) (coloring : PairColoring m (framePairs wires) colors)
    (ha : a ∈ wires.zipIdx.toList) (hb : b ∈ wires.zipIdx.toList) {out : Bool}
    (same : p.child out = s.child out) : a = b := by
  obtain ⟨sameChild, sameSlot⟩ := p.same_child s inside (coloring.requestRange ha) (coloring.requestRange hb) out same
  exact childSlot_injective coloring (!out) ha hb sameChild sameSlot

theorem CrossingEdges.uniqueTails {q n m : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue : ℕ} {wires : Array WireDemand} {colors : Array ℕ} {rows : List (WireDemand × ℕ)}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands n wires.toList)
    (coloring : PairColoring m (framePairs wires) colors) (within : rows ⊆ wires.zipIdx.toList) :
    (CrossingEdges r next residue colors rows).UniqueTails := by
  intro u v w a b
  obtain ⟨x, hx, p, hx'⟩ := a
  obtain ⟨y, hy, s, hy'⟩ := b
  rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy' with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
  · have eq := parent_requests_eq inside valid (within hx) (within hy) tail
    subst y
    rw [p.same_request s]
  · exact (p.parent_ne_child s true false tail).elim
  · exact (s.parent_ne_child p true false tail.symm).elim
  · have eq := child_requests_eq inside coloring (within hx) (within hy) tail
    subst y
    rw [p.same_request s]

theorem CrossingEdges.separateHeads {q n m : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue : ℕ} {wires : Array WireDemand} {colors : Array ℕ} {left right : List (WireDemand × ℕ)}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands n wires.toList)
    (coloring : PairColoring m (framePairs wires) colors)
    (cl : left ⊆ wires.zipIdx.toList) (cr : right ⊆ wires.zipIdx.toList) (disjoint : left.Disjoint right) :
    (CrossingEdges r next residue colors left).SeparateHeads (CrossingEdges r next residue colors right) := by
  intro u w v a b
  obtain ⟨x, hx, p, hx'⟩ := a
  obtain ⟨y, hy, s, hy'⟩ := b
  rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy' with ⟨_, head⟩ | ⟨_, head⟩
  · have eq := child_requests_eq inside coloring (cl hx) (cr hy) head
    exact disjoint hx (eq ▸ hy)
  · exact s.parent_ne_child p false true head.symm
  · exact p.parent_ne_child s false true head
  · have eq := parent_requests_eq inside valid (cl hx) (cr hy) head
    exact disjoint hx (eq ▸ hy)

end Obfuscation.Routing

end
