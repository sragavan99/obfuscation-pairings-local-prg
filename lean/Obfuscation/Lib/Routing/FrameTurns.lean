module

public import Obfuscation.Lib.Routing.FrameMatchings
public import Obfuscation.Lib.Routing.PortUpdates

/-!
Outside Lean: Lean's `Array.foldlM_toList`, `Array.toList_push` and
`List.filter_sublist`, and `Mathlib.Data.List.Nodup` (`List.inj_on_of_nodup_map`).

The first frame pass connects the requests within one pair by R1, preserving
the order of the requests sent to the crossing pass. Distinct target slots
keep its writes disjoint.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

theorem ForwardDemands.sublist {n : ℕ} {wires subset : List WireDemand}
    (valid : ForwardDemands n wires) (sub : List.Sublist subset wires) : ForwardDemands n subset :=
  ⟨fun w hw => valid.forward w (sub.subset hw), (sub.map WireDemand.source).nodup valid.sourceUnique,
    (sub.map WireDemand.target).nodup valid.targetUnique⟩

theorem framePort_exists {q : ℕ} (r : Fin (bM q)) {layers residue slot : ℕ}
    (width : r.val + layers = bM q) (inside : residue < 2 ^ r.val) (fit : slot < 2 * 2 ^ layers)
    (isOut : Bool) : ∃ v, framePort r residue slot isOut = some v :=
  ⟨_, framePort_at r residue slot isOut (frameAddress_bound width inside fit)⟩

/-- Edges written by the same-pair pass. -/
def TurnEdges {q : ℕ} (r : Fin (bM q)) (residue : ℕ) (wires : List WireDemand) : PortRelation q :=
  fun u v => ∃ w ∈ wires, w.source / 4 = w.target / 4 ∧
    framePort r residue w.source true = some u ∧ framePort r residue w.target false = some v

private theorem turnEdges_fold {q : ℕ} {r : Fin (bM q)} {layers residue : ℕ}
    (width : r.val + layers = bM q) (inside : residue < 2 ^ r.val) (wires : List WireDemand)
    (valid : ForwardDemands (2 ^ layers) wires) (before : PortRouting q) (acc : Array WireDemand)
    (size : before.previous.size = D q * siteCount q) :
    ∃ after crossing, wires.foldlM (routeTurn r residue) (before, acc) = some (after, crossing) ∧
      crossing.toList = acc.toList ++ (wires.filter fun w => w.source / 4 != w.target / 4) ∧
      PortUpdate before after (TurnEdges r residue wires) := by
  induction wires generalizing before acc with
  | nil =>
    refine ⟨before, acc, rfl, by simp, (PortUpdate.same rfl).congr ?_⟩
    intro u v
    simp [PortRelation.empty, TurnEdges]
  | cons w ws ih =>
    have keep := valid.sublist (List.sublist_cons_self ..)
    by_cases pair : w.source / 4 = w.target / 4
    · have ⟨order, hi⟩ := valid.forward w List.mem_cons_self
      obtain ⟨u, hu⟩ := framePort_exists r width inside (forwardSource_lt order hi) true
      obtain ⟨v, hv⟩ := framePort_exists r width inside hi false
      have first := PortUpdate.connect before u v size
      obtain ⟨after, crossing, run, collected, writes⟩ := ih keep (before.connect u v) acc (first.size.trans size)
      refine ⟨after, crossing, ?_, ?_, ?_⟩
      · simp only [List.foldlM_cons, routeTurn, pair, ite_true, hu, hv]
        exact run
      · simpa [pair] using collected
      · have distinct : (PortRelation.singleton u v).SeparateHeads (TurnEdges r residue ws) := by
          rintro s t a ⟨_, rfl⟩ ⟨wire, mem, _, _, hh⟩
          have eq := framePort_injective inside hh hv
          exact (List.nodup_cons.1 valid.targetUnique).1 (List.mem_map.2 ⟨wire, mem, eq⟩)
        apply (first.union writes distinct).congr
        intro s t
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨wire, mem, rest⟩)
          · exact ⟨w, List.mem_cons_self, pair, hu, hv⟩
          · exact ⟨wire, List.mem_cons_of_mem _ mem, rest⟩
        · rintro ⟨wire, mem, hpair, hs, ht⟩
          rcases List.mem_cons.1 mem with rfl | later
          · exact Or.inl ⟨Option.some.inj (hs.symm.trans hu), Option.some.inj (ht.symm.trans hv)⟩
          · exact Or.inr ⟨wire, later, hpair, hs, ht⟩
    · obtain ⟨after, crossing, run, collected, writes⟩ := ih keep before (acc.push w) size
      refine ⟨after, crossing, ?_, by simpa [pair] using collected, ?_⟩
      · simp only [List.foldlM_cons, routeTurn, pair, ite_false]
        exact run
      · apply writes.congr
        intro u v
        constructor
        · rintro ⟨wire, mem, rest⟩
          exact ⟨wire, List.mem_cons_of_mem _ mem, rest⟩
        · rintro ⟨wire, mem, hpair, hs, ht⟩
          rcases List.mem_cons.1 mem with rfl | later
          · exact (pair hpair).elim
          · exact ⟨wire, later, hpair, hs, ht⟩

theorem routeTurns_spec {q : ℕ} (r : Fin (bM q)) {layers residue : ℕ}
    (width : r.val + layers = bM q) (inside : residue < 2 ^ r.val) (wires : Array WireDemand)
    (valid : ForwardDemands (2 ^ layers) wires.toList) (before : PortRouting q)
    (size : before.previous.size = D q * siteCount q) :
    ∃ after crossing, routeTurns r residue wires before = some (after, crossing) ∧
      crossing.toList = (wires.toList.filter fun w => w.source / 4 != w.target / 4) ∧
      PortUpdate before after (TurnEdges r residue wires.toList) := by
  rw [routeTurns, ← Array.foldlM_toList]
  obtain ⟨after, crossing, run, collected, writes⟩ :=
    turnEdges_fold width inside wires.toList valid before #[] size
  exact ⟨after, crossing, run, by simpa using collected, writes⟩

theorem TurnEdges.valid {q : ℕ} {r : Fin (bM q)} {layers residue : ℕ} {wires : List WireDemand}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands (2 ^ layers) wires) {u v : Position q}
    (edge : TurnEdges r residue wires u v) :
    Candidate u v ∧ FrameScope r.val residue true u ∧ FrameScope r.val residue false v := by
  obtain ⟨w, mem, pair, hu, hv⟩ := edge
  exact ⟨frameTurn_candidate r inside (valid.forward w mem).1 pair hu hv,
    framePort_has_scope inside hu, framePort_has_scope inside hv⟩

theorem TurnEdges.uniqueTails {q : ℕ} {r : Fin (bM q)} {n residue : ℕ} {wires : List WireDemand}
    (inside : residue < 2 ^ r.val) (valid : ForwardDemands n wires) : (TurnEdges r residue wires).UniqueTails := by
  rintro u v t ⟨a, ha, _, asrc, atgt⟩ ⟨b, hb, _, bsrc, btgt⟩
  have eq := List.inj_on_of_nodup_map valid.sourceUnique ha hb (framePort_injective inside asrc bsrc)
  subst b
  exact Option.some.inj (atgt.symm.trans btgt)

end Obfuscation.Routing

end
