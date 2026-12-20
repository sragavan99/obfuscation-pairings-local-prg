module

public import Obfuscation.Lib.Routing.ForwardDemands
public import Obfuscation.Lib.Routing.PairColoring

/-!
Outside Lean: Lean's `List.filter_congr`, `List.mk_mem_zipIdx_iff_getElem?`,
`List.nodup_range'` and `List.Subperm.length_le`, and
`Mathlib.Data.List.Nodup` (`List.Nodup.map_on`).

At a pair of sites there are four source slots and four target slots. A partial
matching of the slots gives a bipartite graph of degree at most four after
pair contraction. Each half of the four-colour split again gives a forward
partial matching of slots, since the two colours for that half are its two ports.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

def sideSlot (right : Bool) (wire : WireDemand) : ℕ :=
  if right then wire.target else wire.source

private theorem sideSlot_unique {n : ℕ} {wires : List WireDemand} (valid : ForwardDemands n wires)
    (right : Bool) : (wires.map (sideSlot right)).Nodup := by
  cases right
  · exact valid.sourceUnique
  · exact valid.targetUnique

private theorem sideSlot_bound {n : ℕ} {wires : List WireDemand} (valid : ForwardDemands n wires)
    {wire : WireDemand} (member : wire ∈ wires) (right : Bool) : sideSlot right wire < 2 * n := by
  have ⟨forward, bound⟩ := valid.forward wire member
  cases right
  · exact forwardSource_lt forward bound
  · exact bound

/-- The edge array at a frame, with an entry for each request occurrence. -/
def framePairs (wires : Array WireDemand) : PairEdges :=
  wires.map fun wire => (wire.source / 4, wire.target / 4)

private theorem framePairs_read (wires : Array WireDemand) (i : ℕ) (hi : i < wires.size) :
    (framePairs wires).getD i (0, 0) =
      (wires[i].source / 4, wires[i].target / 4) := by
  simp [framePairs, Array.getD_eq_getD_getElem?, hi]

private theorem sideSlot_filter_length {n : ℕ} {wires : List WireDemand} (valid : ForwardDemands n wires)
    (right : Bool) (v : ℕ) : (wires.filter fun w => sideSlot right w / 4 == v).length ≤ 4 := by
  let selected := wires.filter fun w => sideSlot right w / 4 == v
  have nodup := ((List.filter_sublist (p := fun w => sideSlot right w / 4 == v) (l := wires)).map
    (sideSlot right)).nodup (sideSlot_unique valid right)
  have included : selected.map (sideSlot right) ⊆ List.range' (v * 4) 4 := by
    intro i member
    obtain ⟨wire, hw, rfl⟩ := List.mem_map.1 member
    have pair := (List.mem_filter.1 hw).2
    simp only [beq_iff_eq] at pair
    rw [List.mem_range'_1]
    omega
  simpa [selected] using (nodup.subperm included).length_le

/-- Contraction to pairs stays inside the pair sets and creates degree at most four. -/
theorem framePairs_spec {m : ℕ} {wires : Array WireDemand} (valid : ForwardDemands (2 * m) wires.toList) :
    (framePairs wires).Bounded m ∧ ∀ v < 2 * m, pairDegree m (framePairs wires) v ≤ 4 := by
  have small (w : WireDemand) (mem : w ∈ wires.toList) (b : Bool) : sideSlot b w / 4 < m := by
    have bound := sideSlot_bound valid mem b
    omega
  constructor
  · intro i hi
    have hi' : i < wires.size := by simpa [framePairs] using hi
    rw [framePairs_read _ _ hi']
    exact ⟨small wires[i] (Array.getElem_mem_toList hi') false,
      small wires[i] (Array.getElem_mem_toList hi') true⟩
  · intro v hv
    rw [pairDegree_countP, framePairs, Array.toList_map, List.countP_map, List.countP_eq_length_filter]
    change (wires.toList.filter (fun wire => pairTouches m (wire.source / 4, wire.target / 4) v)).length ≤ 4
    by_cases left : v < m
    · have test (w : WireDemand) (_mem : w ∈ wires.toList) :
          pairTouches m (w.source / 4, w.target / 4) v = (sideSlot false w / 4 == v) := by
        rw [Bool.eq_iff_iff, pairTouches_iff, beq_iff_eq]
        change (v = w.source / 4 ∨ v = m + w.target / 4) ↔ w.source / 4 = v
        omega
      rw [List.filter_congr test]
      exact sideSlot_filter_length valid false v
    · have test (w : WireDemand) (mem : w ∈ wires.toList) :
          pairTouches m (w.source / 4, w.target / 4) v = (sideSlot true w / 4 == v - m) := by
        rw [Bool.eq_iff_iff, pairTouches_iff, beq_iff_eq]
        change (v = w.source / 4 ∨ v = m + w.target / 4) ↔ w.target / 4 = v - m
        have hs : w.source / 4 < m := small w mem false
        omega
      rw [List.filter_congr test]
      exact sideSlot_filter_length valid true (v - m)

theorem zipRequest_entry {wires : Array WireDemand} {wire : WireDemand} {i : ℕ}
    (member : (wire, i) ∈ wires.zipIdx.toList) : ∃ hi : i < wires.size, wires[i] = wire := by
  rw [Array.toList_zipIdx, List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList,
    Array.getElem?_eq_some_iff] at member
  exact member

theorem childDemand_slot (right : Bool) (wire : WireDemand) (color : ℕ) :
    sideSlot right (childDemand wire color) = 2 * (sideSlot right wire / 4) + color % 2 := by
  cases right <;> rfl

theorem zipRequest_slot_injective {n : ℕ} {wires : Array WireDemand}
    (valid : ForwardDemands n wires.toList) (right : Bool) {a b : WireDemand × ℕ}
    (ha : a ∈ wires.zipIdx.toList) (hb : b ∈ wires.zipIdx.toList)
    (sameSlot : sideSlot right a.1 = sideSlot right b.1) : a = b := by
  rcases a with ⟨w, i⟩
  rcases b with ⟨z, j⟩
  obtain ⟨hi, wi⟩ := zipRequest_entry ha
  obtain ⟨hj, wj⟩ := zipRequest_entry hb
  have hI : i < (wires.toList.map (sideSlot right)).length := by simpa using hi
  have hJ : j < (wires.toList.map (sideSlot right)).length := by simpa using hj
  have same : (wires.toList.map (sideSlot right))[i]'hI = (wires.toList.map (sideSlot right))[j]'hJ := by
    simpa only [List.getElem_map, Array.getElem_toList, wi, wj] using sameSlot
  have ij := ((sideSlot_unique valid right).getElem_inj).1 same
  subst j
  rw [← wi, wj]

theorem childSlot_injective {m : ℕ} {wires : Array WireDemand} {colors : Array ℕ}
    (coloring : PairColoring m (framePairs wires) colors)
    (right : Bool) {a b : WireDemand × ℕ}
    (ha : a ∈ wires.zipIdx.toList) (hb : b ∈ wires.zipIdx.toList)
    (sameChild : colors.getD a.2 0 / 2 = colors.getD b.2 0 / 2)
    (sameSlot : sideSlot right (childDemand a.1 (colors.getD a.2 0)) =
      sideSlot right (childDemand b.1 (colors.getD b.2 0))) : a = b := by
  rw [childDemand_slot, childDemand_slot] at sameSlot
  have sameColour : colors.getD a.2 0 = colors.getD b.2 0 := by omega
  have samePair : sideSlot right a.1 / 4 = sideSlot right b.1 / 4 := by omega
  rcases a with ⟨w, i⟩
  rcases b with ⟨z, j⟩
  obtain ⟨hi, ei⟩ := zipRequest_entry ha
  obtain ⟨hj, ej⟩ := zipRequest_entry hb
  let v := if right then m + sideSlot right w / 4 else sideSlot right w / 4
  have touchI : pairTouches m ((framePairs wires).getD i (0, 0)) v = true := by
    rw [framePairs_read wires i hi, ei, pairTouches_iff]
    cases right
    · exact Or.inl rfl
    · exact Or.inr rfl
  have touchJ : pairTouches m ((framePairs wires).getD j (0, 0)) v = true := by
    rw [framePairs_read wires j hj, ej, pairTouches_iff]
    cases right
    · exact Or.inl samePair
    · exact Or.inr (congrArg (m + ·) samePair)
  have h : i = j := coloring.injectiveAt i (by simpa [framePairs] using hi) j
    (by simpa [framePairs] using hj) v touchI touchJ sameColour
  subst j
  rw [← ei, ej]

/-- The requests passed to one child by `routeCrossings`, in their scan order. -/
def childRequests (wires : Array WireDemand) (colors : Array ℕ) (child : ℕ) : List WireDemand :=
  (wires.zipIdx.toList.filter fun (_, i) => colors.getD i 0 / 2 == child).map
    (fun (w, i) => childDemand w (colors.getD i 0))

theorem childRequests_forward {m : ℕ} {wires : Array WireDemand} {colors : Array ℕ}
    (valid : ForwardDemands (2 * m) wires.toList) (coloring : PairColoring m (framePairs wires) colors)
    (crossing : ∀ w ∈ wires.toList, w.source / 4 < w.target / 4) (child : ℕ) :
    ForwardDemands m (childRequests wires colors child) := by
  let requests := wires.zipIdx.toList.filter fun (_, i) => colors.getD i 0 / 2 == child
  let demand := fun x : WireDemand × ℕ => childDemand x.1 (colors.getD x.2 0)
  have inputUnique : requests.Nodup := by
    apply List.Nodup.filter
    rw [Array.toList_zipIdx]
    exact List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  have distinct (right : Bool) : ((requests.map demand).map (sideSlot right)).Nodup := by
    rw [List.map_map]
    apply inputUnique.map_on
    intro a ha b hb same
    obtain ⟨ma, ca⟩ := List.mem_filter.1 ha
    obtain ⟨mb, cb⟩ := List.mem_filter.1 hb
    have childA : colors.getD a.2 0 / 2 = child := beq_iff_eq.1 ca
    have childB : colors.getD b.2 0 / 2 = child := beq_iff_eq.1 cb
    exact childSlot_injective coloring right ma mb (childA.trans childB.symm) same
  refine ⟨?_, distinct false, distinct true⟩
  intro w member
  obtain ⟨⟨original, i⟩, mem, rfl⟩ := List.mem_map.1 member
  obtain ⟨hi, eq⟩ := zipRequest_entry (List.mem_filter.1 mem).1
  have before : original ∈ wires.toList := eq ▸ Array.getElem_mem_toList hi
  have crossed := crossing original before
  have bound := (valid.forward original before).2
  change (2 * (original.source / 4) + (colors.getD i 0) % 2) / 2 <
    (2 * (original.target / 4) + (colors.getD i 0) % 2) / 2 ∧
    2 * (original.target / 4) + (colors.getD i 0) % 2 < 2 * m
  omega

end Obfuscation.Routing

end
