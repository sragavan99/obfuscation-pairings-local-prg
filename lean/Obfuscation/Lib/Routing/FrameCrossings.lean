module

public import Obfuscation.Lib.Routing.CrossingEdges

/-!
Outside Lean: Lean's `List.foldlM_cons`, `Array.foldlM_toList`,
`Array.toList_push`, `List.filter_cons` and `List.zipIdx_map_snd`,
and `Mathlib.Data.List.Nodup` (`List.Nodup.of_map`).

The crossing fold writes each ascent and descent and collects its two child
request lists. The requests retain their scan order and use their original
ordinals when reading the four-colour assignment.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

private def picked (rows : List (WireDemand × ℕ)) (colors : Array ℕ) (child : ℕ) : List WireDemand :=
  (rows.filter fun (_, i) => colors.getD i 0 / 2 == child).map (fun (w, i) => childDemand w (colors.getD i 0))

private theorem picked_cons (x : WireDemand × ℕ) (xs : List (WireDemand × ℕ)) (colors : Array ℕ) (b : ℕ) :
    picked (x :: xs) colors b = if colors.getD x.2 0 / 2 = b then
      childDemand x.1 (colors.getD x.2 0) :: picked xs colors b else picked xs colors b := by
  by_cases child : colors.getD x.2 0 / 2 = b
  · simp only [picked, List.filter_cons, child, beq_self_eq_true, ite_true, List.map_cons]
  · have test : (colors.getD x.2 0 / 2 == b) = false := beq_eq_false_iff_ne.2 child
    simp only [picked, List.filter_cons, test, Bool.false_eq_true, ite_false, child]

private theorem ports_update {q : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    {residue color : ℕ} {wire : WireDemand} (p : CrossingPorts r next residue color wire)
    (before : PortRouting q) (size : before.previous.size = D q * siteCount q) :
    PortUpdate before
      ((before.connect (p.parent true) (p.child true)).connect (p.child false) (p.parent false)) p.Edges := by
  have first := PortUpdate.connect before (p.parent true) (p.child true) size
  have second := PortUpdate.connect _ (p.child false) (p.parent false) (first.size.trans size)
  exact first.union second (fun _ _ _ a b => p.parent_ne_child p false true (b.2.symm.trans a.2))

private theorem routeCrossing_fold {q layers residue : ℕ} {r : Fin (bM q)} {next : r.val + 1 < bM q}
    (width : r.val + 1 + layers = bM q) (inside : residue < 2 ^ r.val) (wires : Array WireDemand)
    (valid : ForwardDemands (2 ^ (layers + 1)) wires.toList) (colors : Array ℕ)
    (coloring : PairColoring (2 ^ layers) (framePairs wires) colors) (rows : List (WireDemand × ℕ))
    (sub : List.Sublist rows wires.zipIdx.toList) (before : PortRouting q) (accLo accHi : Array WireDemand)
    (size : before.previous.size = D q * siteCount q) :
    ∃ after low high,
      rows.foldlM (routeCrossing r ⟨r.val + 1, next⟩ residue colors) (before, accLo, accHi) =
        some (after, low, high) ∧
      low.toList = accLo.toList ++ picked rows colors 0 ∧ high.toList = accHi.toList ++ picked rows colors 1 ∧
      PortUpdate before after (CrossingEdges r next residue colors rows) := by
  induction rows generalizing before accLo accHi with
  | nil =>
    exact ⟨before, accLo, accHi, rfl, by simp [picked], by simp [picked],
      (PortUpdate.same rfl).congr (by simp [PortRelation.empty, CrossingEdges])⟩
  | cons x xs ih =>
    obtain ⟨hi, eq⟩ := zipRequest_entry (sub.subset (List.mem_cons_self (a := x)))
    have member : x.1 ∈ wires.toList := eq ▸ Array.getElem_mem_toList hi
    have sizeColor := coloring.requestRange (sub.subset (List.mem_cons_self (a := x)))
    let color := colors.getD x.2 0
    let w := childDemand x.1 color
    obtain ⟨p⟩ := CrossingPorts.exists_of_bounds r next width inside sizeColor
      (valid.forward x.1 member).1 (valid.forward x.1 member).2
    let mid := (before.connect (p.parent true) (p.child true)).connect (p.child false) (p.parent false)
    let low := if color / 2 = 0 then accLo.push w else accLo
    let high := if color / 2 = 0 then accHi else accHi.push w
    have one : PortUpdate before mid p.Edges := ports_update p before size
    have step : routeCrossing r ⟨r.val + 1, next⟩ residue colors (before, accLo, accHi) x =
        some (mid, low, high) := by
      have source := p.parentAt true
      have target := p.parentAt false
      have ascend := p.childAt true
      have descend := p.childAt false
      simp [sideSlot] at source target ascend descend
      simp [routeCrossing, color, w, low, high, mid, source, target, ascend, descend]
      split <;> simp_all
    have subtail := (List.sublist_cons_self x xs).trans sub
    obtain ⟨after, lower, higher, run, lowerList, higherList, further⟩ := ih subtail mid low high (one.size.trans size)
    have tags : (wires.zipIdx.toList).Nodup := by
      rw [Array.toList_zipIdx]
      exact List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
    have disjoint : [x].Disjoint xs := by
      intro a left right
      obtain rfl := List.mem_singleton.1 left
      exact (List.nodup_cons.1 (sub.nodup tags)).1 right
    have same : ∀ u v, p.Edges u v ↔ CrossingEdges r next residue colors [x] u v := by
      intro u v
      constructor
      · intro edge
        exact ⟨x, List.mem_singleton_self x, p, edge⟩
      · rintro ⟨y, hy, s, edge⟩
        obtain rfl := List.mem_singleton.1 hy
        rwa [p.same_request s]
    have writes := (one.congr same).union further
      (CrossingEdges.separateHeads inside valid coloring
        (fun a ha => sub.subset (List.mem_cons.2 (Or.inl (List.mem_singleton.1 ha)))) subtail.subset disjoint)
    refine ⟨after, lower, higher, ?_, ?_, ?_, writes.congr ?_⟩
    · simp only [List.foldlM_cons, step]
      exact run
    · rw [lowerList, picked_cons]
      change low.toList ++ picked xs colors 0 =
        accLo.toList ++ if color / 2 = 0 then w :: picked xs colors 0 else picked xs colors 0
      by_cases child : color / 2 = 0
      · simp only [low, child, ite_true, Array.toList_push, List.append_assoc, List.singleton_append]
      · simp only [low, child, ite_false]
    · rw [higherList, picked_cons]
      change high.toList ++ picked xs colors 1 =
        accHi.toList ++ if color / 2 = 1 then w :: picked xs colors 1 else picked xs colors 1
      have whereTo : color / 2 = 0 ∨ color / 2 = 1 := by change color < 4 at sizeColor; omega
      rcases whereTo with child | child
      · simp only [high, child, ite_true, Nat.zero_ne_one, ite_false]
      · simp only [high, child, Nat.one_ne_zero, ite_false, ite_true, Array.toList_push,
          List.append_assoc, List.singleton_append]
    · intro u v
      constructor
      · rintro (⟨a, mem, ports, uses⟩ | ⟨a, mem, ports, uses⟩)
        · exact ⟨a, List.mem_cons.2 (Or.inl (List.mem_singleton.1 mem)), ports, uses⟩
        · exact ⟨a, List.mem_cons_of_mem _ mem, ports, uses⟩
      · rintro ⟨a, mem, ports, uses⟩
        rcases List.mem_cons.1 mem with rfl | hm
        · exact Or.inl ⟨a, List.mem_singleton_self a, ports, uses⟩
        · exact Or.inr ⟨a, hm, ports, uses⟩

theorem routeCrossings_spec {q layers residue : ℕ} (r : Fin (bM q)) (next : r.val + 1 < bM q)
    (width : r.val + 1 + layers = bM q) (inside : residue < 2 ^ r.val) (wires : Array WireDemand)
    (valid : ForwardDemands (2 ^ (layers + 1)) wires.toList) (colors : Array ℕ)
    (coloring : PairColoring (2 ^ layers) (framePairs wires) colors) (before : PortRouting q)
    (size : before.previous.size = D q * siteCount q) :
    ∃ after low high, routeCrossings r ⟨r.val + 1, next⟩ residue wires colors before = some (after, low, high) ∧
      low.toList = childRequests wires colors 0 ∧ high.toList = childRequests wires colors 1 ∧
      PortUpdate before after (CrossingEdges r next residue colors wires.zipIdx.toList) := by
  rw [routeCrossings, ← Array.foldlM_toList]
  obtain ⟨after, low, high, run, lower, higher, update⟩ :=
    routeCrossing_fold width inside wires valid colors coloring _ (List.Sublist.refl _) before #[] #[] size
  exact ⟨after, low, high, run, by simpa [picked, childRequests] using lower,
    by simpa [picked, childRequests] using higher, update⟩

end Obfuscation.Routing

end
