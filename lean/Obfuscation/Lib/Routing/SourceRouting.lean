module

public import Obfuscation.Lib.Routing.FrameRoutes
public import Obfuscation.Lib.Routing.LayoutWrites

/-!
Outside Lean: Lean's `Array.foldlM_toList`, `Array.getElem?_replicate`,
`List.foldlM_cons`, and `Relation.TransGen.mono` and `Relation.TransGen.head`
from `Mathlib.Logic.Relation`.

The entry pass connects each computation site to its outgoing port at level
zero. Its heads are outside the recursion's write scope. The final buffer
therefore preserves all computed routes and gives a path from the computation
site to the destination's incoming port for each request.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)
open Relation (TransGen)

/-- The directed connections currently stored in the routing buffer. -/
def PortRouting.Edge {q : ℕ} (routing : PortRouting q) : PortRelation q :=
  fun u v => routing.predecessor v = some u

private def SourceEdges {q : ℕ} (hq : 0 < bM q) (wires : List WireDemand) : PortRelation q :=
  fun u v => ∃ w ∈ wires, computePosition q (w.source / 2) = some u ∧ framePort ⟨0, hq⟩ 0 w.source true = some v

private theorem sourceEdge_type {q : ℕ} {hq : 0 < bM q} {wires : List WireDemand} {u v : Position q}
    (edge : SourceEdges hq wires u v) :
    Candidate u v ∧ u.track = .computation ∧ ∃ port, v.track = .outgoing ⟨0, hq⟩ port := by
  obtain ⟨w, _, hu, hv⟩ := edge
  obtain ⟨address, track⟩ := framePort_coordinates hv
  have addr : v.site.val = w.source / 2 := by simpa [frameAddress] using address
  have compute := computePosition_at (addr ▸ v.site.isLt : w.source / 2 < siteCount q)
  have eqU := Option.some.inj (hu.symm.trans compute)
  have sites : u.site = v.site := Fin.ext ((congrArg (fun z : Position q => z.site.val) eqU).trans addr.symm)
  have ut : u.track = .computation := congrArg Position.track eqU
  refine ⟨(candidate_iff_edge ..).2 ?_, ut, ⟨_, track⟩⟩
  cases u with
  | mk uTrack uSite =>
    cases v with
    | mk vTrack vSite =>
      dsimp at ut sites track
      subst uTrack vTrack vSite
      exact ⟨_, W6Edge.computeToPort hq _ _⟩

private theorem sourceFold {q : ℕ} (hq : 0 < bM q) (wires : List WireDemand)
    (valid : ForwardDemands (siteCount q) wires) (before : PortRouting q)
    (size : before.previous.size = D q * siteCount q) :
    ∃ after, wires.foldlM (connectSource hq) before = some after ∧
      PortUpdate before after (SourceEdges hq wires) := by
  induction wires generalizing before with
  | nil =>
    exact ⟨before, rfl, (PortUpdate.same rfl).congr (by simp [PortRelation.empty, SourceEdges])⟩
  | cons w ws ih =>
    obtain ⟨ord, target⟩ := valid.forward w List.mem_cons_self
    have source := forwardSource_lt ord target
    have srcSite : w.source / 2 < siteCount q := by omega
    let u : Position q := ⟨.computation, ⟨_, srcSite⟩⟩
    have atSource : computePosition q (w.source / 2) = some u := computePosition_at srcSite
    have initialResidue : 0 < 2 ^ (⟨0, hq⟩ : Fin (bM q)).val := by change 0 < 1; decide
    obtain ⟨v, atPort⟩ := framePort_exists ⟨0, hq⟩ (layers := bM q) (residue := 0)
      (by change 0 + bM q = bM q; simp) initialResidue source true
    have first := PortUpdate.connect before u v size
    obtain ⟨after, run, more⟩ := ih (valid.sublist (List.sublist_cons_self ..)) (before.connect u v) (first.size.trans size)
    have step : connectSource hq before w = some (before.connect u v) := by
      rw [connectSource, atSource]
      change (do let p ← framePort ⟨0, hq⟩ 0 w.source true; pure (before.connect u p)) = _
      rw [atPort]
      rfl
    refine ⟨after, ?_, ?_⟩
    · rw [List.foldlM_cons, step]
      exact run
    · have separate : (PortRelation.singleton u v).SeparateHeads (SourceEdges hq ws) := by
        rintro s t a ⟨_, rfl⟩ ⟨req, mem, _, hport⟩
        have eq := framePort_injective initialResidue hport atPort
        exact (List.nodup_cons.1 valid.sourceUnique).1 (List.mem_map.2 ⟨req, mem, eq⟩)
      apply (first.union more separate).congr
      intro s t
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨w', mem, hs, ht⟩)
        · exact ⟨w, List.mem_cons_self, atSource, atPort⟩
        · exact ⟨w', List.mem_cons_of_mem _ mem, hs, ht⟩
      · rintro ⟨w', mem, hs, ht⟩
        rcases List.mem_cons.1 mem with rfl | hm
        · exact Or.inl ⟨Option.some.inj (hs.symm.trans atSource), Option.some.inj (ht.symm.trans atPort)⟩
        · exact Or.inr ⟨w', hm, hs, ht⟩

/-- A successful routing buffer has only candidate edges and one continuation
from each routing port. Each demand starts at its source computation position
and ends at the incoming port specified by its target slot. -/
structure DemandRoutes {q : ℕ} (hq : 0 < bM q) (wires : Array WireDemand) (routing : PortRouting q) : Prop where
  candidate : ∀ u v, routing.Edge u v → Candidate u v
  noComputationHead : ∀ u v, routing.Edge u v → v.track ≠ .computation
  noIncomingZeroTail : ∀ u v (p : Port), routing.Edge u v → u.track ≠ .incoming ⟨0, hq⟩ p
  onePortContinuation : ∀ u v w, u.track ≠ .computation → routing.Edge u v → routing.Edge u w → v = w
  request : ∀ w ∈ wires.toList, ∃ u v : Position q,
    computePosition q (w.source / 2) = some u ∧ framePort ⟨0, hq⟩ 0 w.target false = some v ∧ TransGen routing.Edge u v

private theorem PortUpdate.exact_edges {q : ℕ} {before after : PortRouting q} {edges : PortRelation q}
    (empty : ∀ v, before.predecessor v = none) (update : PortUpdate before after edges) :
    ∀ u v, after.Edge u v ↔ edges u v := by
  intro u v
  refine ⟨?_, update.writes u v⟩
  intro read
  by_cases connected : ∃ w, edges w v
  · obtain ⟨w, edge⟩ := connected
    have same := Option.some.inj (read.symm.trans (update.writes w v edge))
    exact same ▸ edge
  · have fallback := update.preserves v (fun w h => connected ⟨w, h⟩)
    rw [empty] at fallback
    change after.predecessor v = some u at read
    rw [read] at fallback
    cases fallback

theorem routeDemands_spec {q : ℕ} (hq : 0 < bM q) (wires : Array WireDemand)
    (valid : ForwardDemands (siteCount q) wires.toList) :
    ∃ routed finalRouting,
      routeFrame q (bM q) 0 0 wires ⟨Array.replicate (D q * siteCount q) none, 0⟩ = some routed ∧
      wires.foldlM (connectSource hq) routed = some finalRouting ∧ DemandRoutes hq wires finalRouting := by
  let start : PortRouting q := ⟨Array.replicate (D q * siteCount q) none, 0⟩
  have size : start.previous.size = D q * siteCount q := by simp [start]
  obtain ⟨routed, pathEdges, route, pathUpdate, scope, paths⟩ :=
    routeFrame_spec (bM q) 0 0 (by omega) (by decide) wires valid start size
  obtain ⟨finalRouting, sourceRun, sourceUpdate⟩ := sourceFold hq wires.toList valid routed (pathUpdate.size.trans size)
  have disjoint : pathEdges.SeparateHeads (SourceEdges hq wires.toList) := by
    intro u w v p s
    have hv := (scope.localEdges u v p).2.2.2
    obtain ⟨p, track⟩ := (sourceEdge_type s).2.2
    rw [track] at hv
    exact (Nat.lt_irrefl 0) hv
  have all := pathUpdate.union sourceUpdate disjoint
  have empty (v : Position q) : start.predecessor v = none := by
    simp [start, PortRouting.predecessor, Array.getD_eq_getD_getElem?, v.number.isLt]
  have exactEdge := all.exact_edges empty
  refine ⟨routed, finalRouting, route, by simpa only [← Array.foldlM_toList] using sourceRun,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v e
    rcases (exactEdge u v).1 e with path | source
    · exact (scope.localEdges u v path).1
    · exact (sourceEdge_type source).1
  · intro u v e track
    rcases (exactEdge u v).1 e with path | source
    · have hv := (scope.localEdges u v path).2.2.2
      simp [track] at hv
    · obtain ⟨_, vTrack⟩ := (sourceEdge_type source).2.2
      rw [track] at vTrack
      cases vTrack
  · intro u v p e track
    rcases (exactEdge u v).1 e with path | source
    · have hu := (scope.localEdges u v path).2.1.2
      simp [track] at hu
    · have hu := (sourceEdge_type source).2.1
      rw [track] at hu
      cases hu
  · intro u v w track e f
    have onlyPaths (t : Position q) (edge : finalRouting.Edge u t) : pathEdges u t := by
      rcases (exactEdge u t).1 edge with e | s
      · exact e
      · exact (track (sourceEdge_type s).2.1).elim
    exact scope.uniqueTails u v w (onlyPaths v e) (onlyPaths w f)
  · intro w mem
    obtain ⟨_, sourcePort, targetPort, atOut, atIn, path⟩ := paths w mem
    have source := forwardSource_lt (valid.forward w mem).1 (valid.forward w mem).2
    have bounded : w.source / 2 < siteCount q := by omega
    let u : Position q := ⟨.computation, ⟨_, bounded⟩⟩
    have atSource : computePosition q (w.source / 2) = some u := computePosition_at bounded
    have entry := (exactEdge u sourcePort).2 (Or.inr ⟨w, mem, atSource, atOut⟩)
    have inner := TransGen.mono (fun a b e => (exactEdge a b).2 (Or.inl e)) _ _ path
    exact ⟨u, targetPort, atSource, atIn, inner.head entry⟩

end Obfuscation.Routing

end
