module

public import Obfuscation.Lib.Univ.NormalizationLayout
public import Obfuscation.Lib.Univ.SlotPermutation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Count

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

theorem sourceSlotData_owns (s : SourceSiteData) (k : ℕ) :
    s.Owns (sourceSlotData s k / 2) := by
  unfold sourceSlotData SourceSiteData.Owns
  split
  · left; omega
  split
  · rename_i hk hUpper
    right; omega
  split
  · left; omega
  · right; omega

private theorem sourceSlotData_inj (s : SourceSiteData) {k l : ℕ}
    (hFirst : s.1 < s.2.1) (hk : k ≤ s.2.2 + 1) (hl : l ≤ s.2.2 + 1)
    (he : sourceSlotData s k = sourceSlotData s l) : k = l := by
  unfold sourceSlotData at he
  repeat' (first | omega | split at he)

theorem copiesOfSourceData_mem {s : SourceSiteData} {w : DemandData}
    (hw : w ∈ copiesOfSourceData s) :
    ∃ i < s.2.2, w = (2 * (if i = 0 then s.1 else s.2.1 + (i - 1)) + 1, 2 * (s.2.1 + i)) := by
  simpa only [copiesOfSourceData, List.mem_map, List.mem_range, eq_comm] using hw

theorem copySource_owns {s : SourceSiteData} {w : DemandData}
    (hw : w ∈ copiesOfSourceData s) : s.Owns (w.1 / 2) := by
  obtain ⟨i, hi, rfl⟩ := copiesOfSourceData_mem hw
  unfold SourceSiteData.Owns
  split <;> dsimp only <;> omega

theorem copyTarget_owns {s : SourceSiteData} {w : DemandData}
    (hw : w ∈ copiesOfSourceData s) : s.Owns (w.2 / 2) := by
  obtain ⟨i, hi, rfl⟩ := copiesOfSourceData_mem hw
  unfold SourceSiteData.Owns
  dsimp only
  omega

private theorem copySource_ne_sourceSlot {s : SourceSiteData} {w : DemandData}
    (hw : w ∈ copiesOfSourceData s) (hRoot : s.1 < s.2.1) (k : ℕ) :
    w.1 ≠ sourceSlotData s k := by
  obtain ⟨i, hi, rfl⟩ := copiesOfSourceData_mem hw
  unfold sourceSlotData
  dsimp only
  split <;> split <;> (try split) <;> (try split) <;> omega

private def requestSources (requests : List DemandData) : List ℕ := requests.map Prod.fst

private def ordinal (requests : List DemandData) (i : ℕ) : ℕ :=
  (requestSources (requests.take i)).count (requests.getD i (0, 0)).1

private theorem assignedSlot_get {sources : List SourceSiteData} {requests : List DemandData} {i : ℕ}
    (hi : i < requests.length) :
    (assignDemandSlots sources requests).getD i (0, 0) =
      (sourceSlotData (sources.getD requests[i].1 (0, 0, 0)) (ordinal requests i), requests[i].2) := by
  have hi' : i < (assignDemandSlots sources requests).length := by simp [assignDemandSlots, hi]
  rw [List.getD_eq_getElem _ _ hi']
  simp only [assignDemandSlots, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, ordinal,
    requestSources, countUses, List.getD_eq_getElem _ _ hi]

private theorem requestOrdinal_lt {requests : List DemandData} {i j : ℕ}
    (hi : i < j) (hj : j ≤ requests.length) (hSource : (requests.getD i (0, 0)).1 =
      (requests.getD j (0, 0)).1) :
    ordinal requests i < ordinal requests j := by
  have hi' : i < requests.length := by omega
  have h := List.Sublist.count_le (requests.getD i (0, 0)).1
    (List.Sublist.map Prod.fst (List.take_sublist_take_left (l := requests) (show i + 1 ≤ j by omega)))
  rw [List.take_succ_eq_append_getElem hi', List.map_append, List.map_singleton,
    List.count_append, ← List.getD_eq_getElem _ (0, 0) hi', List.count_singleton_self] at h
  unfold ordinal requestSources
  rw [← hSource]
  omega

private theorem sourceOrdinal_lt_count {requests : List DemandData} {i : ℕ}
    (hi : i < requests.length) :
    ordinal requests i < (requestSources requests).count (requests.getD i (0, 0)).1 := by
  have h := List.Sublist.count_le (requests.getD i (0, 0)).1
    (List.Sublist.map Prod.fst (List.take_sublist (i + 1) requests))
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.count_append, ← List.getD_eq_getElem _ (0, 0) hi, List.count_singleton_self] at h
  exact h

theorem layout_mem {n : ℕ} {fanout : List ℕ} {s : SourceSiteData}
    (hs : s ∈ (allocateSitesList n fanout).2) :
    ∃ i < fanout.length, s = siteLayout (n := n) fanout i := by
  have hl : (allocateSitesList n fanout).2.length = fanout.length := by
    rw [← allocationPrefix_full]
    exact allocationPrefix_length le_rfl
  obtain ⟨i, hi, ri⟩ := List.mem_iff_getElem.mp hs
  have hi' : i < fanout.length := hl ▸ hi
  refine ⟨i, hi', ?_⟩
  rw [← ri, ← List.getD_eq_getElem _ (0, 0, 0) hi, allocateSitesList_read hi']

theorem layout_owner_eq {n p : ℕ} {fanout : List ℕ} {a b : SourceSiteData}
    (ha : a ∈ (allocateSitesList n fanout).2) (hb : b ∈ (allocateSitesList n fanout).2)
    (hA : a.Owns p) (hB : b.Owns p) : a = b := by
  obtain ⟨i, hi, rfl⟩ := layout_mem ha
  obtain ⟨j, hj, rfl⟩ := layout_mem hb
  rw [siteLayout_owner_inj hi hj hA hB]

private theorem layout_nodup (n : ℕ) (fanout : List ℕ) :
    (allocateSitesList n fanout).2.Nodup := by
  have hl : (allocateSitesList n fanout).2.length = fanout.length := by
    rw [← allocationPrefix_full]
    exact allocationPrefix_length le_rfl
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  rw [← List.getD_eq_getElem _ (0, 0, 0) hi, ← List.getD_eq_getElem _ (0, 0, 0) hj,
    allocateSitesList_read (hl ▸ hi), allocateSitesList_read (hl ▸ hj)] at he
  exact siteLayout_owner_inj (hl ▸ hi) (hl ▸ hj) (Or.inl rfl) (Or.inl (congrArg Prod.fst he))

theorem layout_owns_lt {n p : ℕ} {fanout : List ℕ} {s : SourceSiteData}
    (hs : s ∈ (allocateSitesList n fanout).2) (hp : s.Owns p) :
    p < (allocateSitesList n fanout).1 := by
  obtain ⟨i, hi, rfl⟩ := layout_mem hs
  rw [← allocationPrefix_full]
  exact (siteLayout_owned_lt hi hp).trans_le (allocationPrefix_mono hi fanout.length.le_refl)

theorem layout_getD_mem {n i : ℕ} {fanout : List ℕ} (hi : i < fanout.length) :
    (allocateSitesList n fanout).2.getD i (0, 0, 0) ∈ (allocateSitesList n fanout).2 := by
  have hLen : (allocateSitesList n fanout).2.length = fanout.length := by
    rw [← allocationPrefix_full]
    exact allocationPrefix_length le_rfl
  rw [List.getD_eq_getElem _ _ (hLen.symm ▸ hi)]
  exact List.getElem_mem _

private theorem copySource_inj {s : SourceSiteData} (hRoot : s.1 < s.2.1) {i j : ℕ}
    (h : 2 * (if i = 0 then s.1 else s.2.1 + (i - 1)) + 1 =
      2 * (if j = 0 then s.1 else s.2.1 + (j - 1)) + 1) : i = j := by
  repeat' (first | omega | split at h)

private theorem copies_nodup {n : ℕ} {fanout : List ℕ} (port : DemandData → ℕ)
    (hOwn : ∀ s w, w ∈ copiesOfSourceData s → s.Owns (port w / 2))
    (hLocal : ∀ s, s ∈ (allocateSitesList n fanout).2 →
      ((copiesOfSourceData s).map port).Nodup) :
    ((copyDemandsData (allocateSitesList n fanout).2).map port).Nodup := by
  rw [copyDemandsData, List.map_flatMap, List.nodup_flatMap]
  refine ⟨hLocal, (layout_nodup n fanout).imp_of_mem ?_⟩
  intro a b ha hb hn
  apply List.disjoint_left.mpr
  intro p hpa hpb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hpa
  obtain ⟨v, hv, he⟩ := List.mem_map.mp hpb
  exact hn (layout_owner_eq ha hb (hOwn _ _ hu) (he ▸ hOwn _ _ hv))

private theorem copySources_nodup (n : ℕ) (fanout : List ℕ) :
    ((copyDemandsData (allocateSitesList n fanout).2).map Prod.fst).Nodup := by
  apply copies_nodup Prod.fst (fun _ _ => copySource_owns)
  intro s hs
  obtain ⟨i, hi, rfl⟩ := layout_mem hs
  simp only [copiesOfSourceData, List.map_map]
  exact List.Nodup.map (fun _ _ h => copySource_inj (siteLayout_root_lt_copy hi) h) List.nodup_range

private theorem copyTargets_nodup (n : ℕ) (fanout : List ℕ) :
    ((copyDemandsData (allocateSitesList n fanout).2).map Prod.snd).Nodup := by
  apply copies_nodup Prod.snd (fun _ _ => copyTarget_owns)
  intro s _
  simp only [copiesOfSourceData, List.map_map]
  exact List.Nodup.map (fun a b h => by change 2 * (s.2.1 + a) = 2 * (s.2.1 + b) at h; omega)
    List.nodup_range

private theorem assignedSlot_length (sources : List SourceSiteData) (requests : List DemandData) :
    (assignDemandSlots sources requests).length = requests.length := by simp [assignDemandSlots]

private theorem assignedSlot_mem {sources : List SourceSiteData} {requests : List DemandData}
    {w : DemandData} (h : w ∈ assignDemandSlots sources requests) :
    ∃ i : Fin requests.length,
      w = (sourceSlotData (sources.getD requests[i.val].1 (0, 0, 0)) (ordinal requests i.val),
        requests[i.val].2) := by
  obtain ⟨i, hi, ri⟩ := List.mem_iff_getElem.mp h
  have hi' := (assignedSlot_length sources requests) ▸ hi
  exact ⟨⟨i, hi'⟩, ri.symm.trans ((List.getD_eq_getElem _ (0, 0) hi).symm.trans
    (assignedSlot_get hi'))⟩

/-- Each request occurs in the resulting list with a slot from its own source's layout. -/
theorem assignDemandSlots_for_request {sources : List SourceSiteData} {requests : List DemandData}
    {req : DemandData} (hReq : req ∈ requests) :
    ∃ k, (sourceSlotData (sources.getD req.1 (0, 0, 0)) k, req.2) ∈ assignDemandSlots sources requests := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hReq
  have hL : j < (assignDemandSlots sources requests).length := by rwa [assignedSlot_length]
  refine ⟨ordinal requests j, ?_⟩
  rw [← assignedSlot_get hj, List.getD_eq_getElem _ _ hL]
  exact List.getElem_mem hL

private theorem assignedTargets_eq (sources : List SourceSiteData) (requests : List DemandData) :
    (assignDemandSlots sources requests).map Prod.snd = requests.map Prod.snd := by
  apply List.ext_getElem (by simp [assignedSlot_length])
  intro i ha hr
  have ha' : i < (assignDemandSlots sources requests).length := by simpa using ha
  have hr' : i < requests.length := by simpa using hr
  simp only [List.getElem_map, ← List.getD_eq_getElem _ (0, 0) ha', assignedSlot_get hr']

private theorem assignedSources_nodup {n : ℕ} {fanout : List ℕ} {requests : List DemandData}
    (hSources : ∀ w ∈ requests, w.1 < fanout.length)
    (hFanout : ∀ i < fanout.length, fanout.getD i 0 = (requestSources requests).count i) :
    ((assignDemandSlots (allocateSitesList n fanout).2 requests).map Prod.fst).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  have hi' : i < requests.length := by simpa [assignedSlot_length] using hi
  have hj' : j < requests.length := by simpa [assignedSlot_length] using hj
  have hwi := hSources requests[i] (List.getElem_mem hi')
  have hwj := hSources requests[j] (List.getElem_mem hj')
  have hi'' : i < (assignDemandSlots (allocateSitesList n fanout).2 requests).length := by
    simpa using hi
  have hj'' : j < (assignDemandSlots (allocateSitesList n fanout).2 requests).length := by
    simpa using hj
  simp only [List.getElem_map, ← List.getD_eq_getElem _ (0, 0) hi'',
    ← List.getD_eq_getElem _ (0, 0) hj'', assignedSlot_get hi', assignedSlot_get hj',
    allocateSitesList_read hwi, allocateSitesList_read hwj] at he
  have hSource := siteLayout_owner_inj hwi hwj
    (sourceSlotData_owns (siteLayout (n := n) fanout requests[i].1) (ordinal requests i))
    (congrArg (· / 2) he ▸ sourceSlotData_owns (siteLayout (n := n) fanout requests[j].1) (ordinal requests j))
  rw [← hSource] at he
  have hCount (r : ℕ) (hr : r < requests.length) (hw : requests[r].1 < fanout.length) :
      ordinal requests r ≤ (siteLayout (n := n) fanout requests[r].1).2.2 + 1 := by
    have hOrd := sourceOrdinal_lt_count hr
    rw [List.getD_eq_getElem _ _ hr, ← hFanout _ hw] at hOrd
    rw [siteLayout_copyCount]
    omega
  have hJ := hCount j hj' hwj
  rw [← hSource] at hJ
  have hOrdinal := sourceSlotData_inj _ (siteLayout_root_lt_copy hwi) (hCount i hi' hwi) hJ he
  rcases lt_trichotomy i j with h | h | h
  · have hLt := requestOrdinal_lt h hj'.le (by
      simpa only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] using hSource)
    omega
  · exact h
  · have hLt := requestOrdinal_lt h hi'.le (by
      simpa only [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hi'] using hSource.symm)
    omega

/-- Slots of an allocated layout are disjoint and only point forward. -/
private theorem layout_demands {n cap : ℕ} {fanout : List ℕ} {requests : List DemandData}
    (hCapacity : (allocateSitesList n fanout).1 ≤ cap)
    (hSources : ∀ w ∈ requests, w.1 < fanout.length)
    (hFanout : ∀ i < fanout.length, fanout.getD i 0 = (requestSources requests).count i)
    (hRequestTargets : (requests.map Prod.snd).Nodup)
    (hTargetFree : ∀ w ∈ requests, ∀ s ∈ (allocateSitesList n fanout).2,
      ¬ (s.2.1 ≤ w.2 / 2 ∧ w.2 / 2 < s.2.1 + s.2.2))
    (hForward : ∀ w ∈ requests, ∀ site,
      (siteLayout (n := n) fanout w.1).Owns site → site < w.2 / 2 ∧ w.2 < 2 * cap) :
    let sources := (allocateSitesList n fanout).2
    let demands := copyDemandsData sources ++ assignDemandSlots sources requests
    (∀ w ∈ demands, w.1 / 2 < w.2 / 2 ∧ w.2 < 2 * cap) ∧
      (demands.map Prod.fst).Nodup ∧ (demands.map Prod.snd).Nodup := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
      have hCap := (layout_owns_lt hs (copyTarget_owns hw)).trans_le hCapacity
      obtain ⟨i, hi, hLay⟩ := layout_mem hs
      have hRoot := siteLayout_root_lt_copy (n := n) hi
      obtain ⟨j, hj, rfl⟩ := copiesOfSourceData_mem hw
      rw [← hLay] at hRoot
      dsimp only at hCap ⊢
      split <;> omega
    · obtain ⟨i, rfl⟩ := assignedSlot_mem hw
      have hReq := List.getElem_mem (l := requests) i.isLt
      rw [allocateSitesList_read (hSources _ hReq)]
      exact hForward _ hReq _ (sourceSlotData_owns _ _)
  · rw [List.map_append, List.nodup_append]
    refine ⟨copySources_nodup n fanout, assignedSources_nodup hSources hFanout, ?_⟩
    intro p hCopy q hReq hpq
    subst q
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hCopy
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hReq
    obtain ⟨i, rfl⟩ := assignedSlot_mem hv
    have hWire := hSources _ (List.getElem_mem (l := requests) i.isLt)
    have hMember := layout_getD_mem (n := n) hWire
    have hEq := layout_owner_eq hs hMember (copySource_owns hu)
      (congrArg (· / 2) he ▸ sourceSlotData_owns _ _)
    have hRoot := siteLayout_root_lt_copy (n := n) hWire
    rw [← allocateSitesList_read hWire, ← hEq] at hRoot
    rw [← hEq] at he
    exact copySource_ne_sourceSlot hu hRoot _ he.symm
  · rw [List.map_append, assignedTargets_eq, List.nodup_append]
    refine ⟨copyTargets_nodup n fanout, hRequestTargets, ?_⟩
    intro p hp q hReq hpq
    subst q
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hReq
    obtain ⟨i, hi, rfl⟩ := copiesOfSourceData_mem hu
    exact hTargetFree w hw s hs (by dsimp only at he; omega)

private theorem gateRequests_sources (n : ℕ) (sources : List SourceSiteData)
    (gates : List (Boolean.Op × List ℕ)) :
    (gateRequests n sources gates).map Prod.fst = gates.flatMap Prod.snd := by
  rw [gateRequests, List.map_flatMap]
  conv => rhs; rw [← List.zipIdx_map_fst 0 gates, List.flatMap_map]
  apply List.flatMap_congr
  intro x _
  simp only [List.map_map]
  exact List.zipIdx_map_fst 0 x.1.2

private theorem outputRequests_sources (cap : ℕ) (outputs : List ℕ) :
    (outputRequests cap outputs).map Prod.fst = outputs := by
  rw [outputRequests, List.map_map]
  change outputs.zipIdx.map Prod.fst = outputs
  exact List.zipIdx_map_fst 0 outputs

private theorem zipIdx_nodup {α : Type} (xs : List α) : xs.zipIdx.Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj h
  simpa only [List.getElem_zipIdx, Nat.zero_add] using congrArg Prod.snd h

theorem zipIdx_mem {α : Type} {xs : List α} {u : α × ℕ} (h : u ∈ xs.zipIdx) :
    ∃ i : Fin xs.length, u = (xs[i.val], i.val) := by
  have hi : u.2 < xs.length := by simpa using List.snd_lt_of_mem_zipIdx h
  exact ⟨⟨u.2, hi⟩, Prod.ext (by simpa using List.fst_eq_of_mem_zipIdx h) rfl⟩

private theorem gateRequests_mem {n : ℕ} {sources : List SourceSiteData}
    {gates : List (Boolean.Op × List ℕ)} {w : DemandData} (hw : w ∈ gateRequests n sources gates) :
    ∃ i : Fin gates.length, ∃ j : Fin (gates[i.val]).2.length,
      w = (gates[i.val].2[j.val], 2 * (sources.getD (n + i.val) (0, 0, 0)).1 + j.val) := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp hw
  obtain ⟨i, rfl⟩ := zipIdx_mem hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, rfl⟩ := zipIdx_mem ha
  exact ⟨i, j, rfl⟩

private theorem outputRequests_mem {cap : ℕ} {outputs : List ℕ} {w : DemandData}
    (hw : w ∈ outputRequests cap outputs) :
    ∃ i : Fin outputs.length, w = (outputs[i.val], 2 * (cap - outputs.length + i.val)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  obtain ⟨i, rfl⟩ := zipIdx_mem hp
  exact ⟨i, rfl⟩

private theorem circuitGateArity_le {n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hGates : Program.IsCodeFrom Boolean.signature n 0 gates) {i : ℕ} (hi : i < gates.length) :
    gates[i].2.length ≤ 2 := by
  rw [(hGates.getElem _ hi).1]
  cases gates[i].1 <;> decide +revert

private theorem gateTargets_nodup {n : ℕ} {fanout : List ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hLen : fanout.length = n + gates.length)
    (hGates : Program.IsCodeFrom Boolean.signature n 0 gates) :
    ((gateRequests n (allocateSitesList n fanout).2 gates).map Prod.snd).Nodup := by
  simp only [gateRequests, List.map_flatMap, List.nodup_flatMap]
  have hH (i : Fin gates.length) : n + i.val < fanout.length := hLen ▸ Nat.add_lt_add_left i.isLt _
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.map_map]
    apply List.Nodup.map_on (d := zipIdx_nodup _)
    intro p hp q hq he
    obtain ⟨i, rfl⟩ := zipIdx_mem hp
    obtain ⟨j, rfl⟩ := zipIdx_mem hq
    have : i.val = j.val := Nat.add_left_cancel he
    cases Fin.ext this
    rfl
  · refine (zipIdx_nodup _).imp_of_mem ?_
    intro a b ha hb hDistinct
    obtain ⟨i, rfl⟩ := zipIdx_mem ha
    obtain ⟨j, rfl⟩ := zipIdx_mem hb
    apply List.disjoint_left.mpr
    intro p hI hJ
    simp only [List.map_map] at hI hJ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hI
    obtain ⟨v, hv, hPort⟩ := List.mem_map.mp hJ
    obtain ⟨r, rfl⟩ := zipIdx_mem hu
    obtain ⟨t, rfl⟩ := zipIdx_mem hv
    rw [allocateSitesList_read (hH i), allocateSitesList_read (hH j)] at hPort
    change 2 * (siteLayout (n := n) fanout (n + j.val)).1 + t.val =
      2 * (siteLayout (n := n) fanout (n + i.val)).1 + r.val at hPort
    have hr := r.isLt.trans_le (circuitGateArity_le hGates i.isLt)
    have ht := t.isLt.trans_le (circuitGateArity_le hGates j.isLt)
    have hh : (siteLayout (n := n) fanout (n + i.val)).1 =
        (siteLayout (n := n) fanout (n + j.val)).1 := by omega
    have he := siteLayout_owner_inj (hH i) (hH j) (Or.inl rfl) (Or.inl hh)
    have hIJ : i = j := Fin.ext (Nat.add_left_cancel he)
    subst j
    exact hDistinct rfl

private theorem outputTargets_nodup (cap : ℕ) (outputs : List ℕ) :
    ((outputRequests cap outputs).map Prod.snd).Nodup := by
  simp only [outputRequests, List.map_map]
  apply List.Nodup.map_on (d := zipIdx_nodup _)
  intro a ha b hb he
  obtain ⟨i, rfl⟩ := zipIdx_mem ha
  obtain ⟨j, rfl⟩ := zipIdx_mem hb
  have h : i.val = j.val := by
    change 2 * (cap - outputs.length + i.val) = 2 * (cap - outputs.length + j.val) at he
    omega
  cases Fin.ext h
  rfl

set_option maxHeartbeats 1000000 in
/-- Every successful normalization of an admitted circuit passes the frozen slot validator. -/
theorem normalizeCircuit_validDemands {n o depth : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ 2 ^ depth) {norm : NormalizedCircuit}
    (hNorm : normalizeCircuit (2 ^ depth) C = some norm) :
    validDemands depth norm.wires = true := by
  let cap := 2 ^ depth
  let code := C.code
  let fanout := sourceFanoutList (n + code.1.length) code
  let sources := (allocateSitesList n fanout).2
  let gate := gateRequests n sources code.1
  let out := outputRequests cap code.2
  have hLen : fanout.length = n + code.1.length := by simp [fanout, sourceFanoutList]
  have hSpace : (allocateSitesList n fanout).1 + o ≤ cap := by
    dsimp only [fanout, code]
    rw [sourceFanoutList_eq, allocateSitesList_eq, Circuit.length_code_fst]
    exact (normalizedSites_le C).trans hCap
  obtain ⟨hGates, hOutLen, hOutWires⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := code)).mp (by simp [code])
  have hIdx (i : Fin code.1.length) : n + i.val < fanout.length :=
    hLen ▸ Nat.add_lt_add_left i.isLt _
  have hGateSource (i : Fin code.1.length) (j : Fin code.1[i.val].2.length) :
      code.1[i.val].2[j.val] < n + i.val := by
    simpa using (hGates.getElem _ i.isLt).2 _ (List.getElem_mem j.isLt)
  have hGateSite (i : Fin code.1.length) :
      (siteLayout (n := n) fanout (n + i.val)).1 < (allocateSitesList n fanout).1 := by
    rw [← allocateSitesList_read (hIdx i)]
    exact layout_owns_lt (layout_getD_mem (hIdx i)) (Or.inl rfl)
  have hGateLane (i : Fin code.1.length) (j : Fin code.1[i.val].2.length) : j.val < 2 :=
    j.isLt.trans_le (circuitGateArity_le hGates i.isLt)
  have hGateTarget (i : Fin code.1.length) (j : Fin code.1[i.val].2.length) :
      (2 * (sources.getD (n + i.val) (0, 0, 0)).1 + j.val) / 2 =
        (siteLayout (n := n) fanout (n + i.val)).1 := by
    change (2 * ((allocateSitesList n fanout).2.getD (n + i.val) (0, 0, 0)).1 + j.val) / 2 = _
    rw [allocateSitesList_read (hIdx i)]
    have h := hGateLane i j
    omega
  have hSource (w) (hw : w ∈ gate ++ out) : w.1 < fanout.length := by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, j, rfl⟩ := gateRequests_mem hw
      exact (hGateSource i j).trans (hIdx i)
    · obtain ⟨i, rfl⟩ := outputRequests_mem hw
      exact hLen ▸ hOutWires _ (List.getElem_mem i.isLt)
  have hFanout (i) (hi : i < fanout.length) :
      fanout.getD i 0 = (requestSources (gate ++ out)).count i := by
    rw [requestSources, List.map_append, gateRequests_sources, outputRequests_sources,
      List.getD_eq_getElem _ _ hi]
    simp [fanout, sourceFanoutList, countUses, codeUses]
  have hTargets : ((gate ++ out).map Prod.snd).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨gateTargets_nodup hLen hGates, outputTargets_nodup _ _, ?_⟩
    intro a ha b hb he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, j, rfl⟩ := gateRequests_mem hu
    obtain ⟨k, rfl⟩ := outputRequests_mem hv
    have he' := congrArg (· / 2) he
    dsimp only at he'
    rw [hGateTarget] at he'
    have hLt := hGateSite i
    omega
  have hFree (w) (hw : w ∈ gate ++ out) (s) (hs : s ∈ sources) :
      ¬ (s.2.1 ≤ w.2 / 2 ∧ w.2 / 2 < s.2.1 + s.2.2) := by
    intro hCopy
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, j, rfl⟩ := gateRequests_mem hw
      dsimp only at hCopy
      rw [hGateTarget] at hCopy
      have hEq := layout_owner_eq hs (layout_getD_mem (n := n) (hIdx i))
        (Or.inr hCopy) (Or.inl (congrArg Prod.fst (allocateSitesList_read (n := n) (hIdx i))).symm)
      rw [hEq, allocateSitesList_read (hIdx i)] at hCopy
      exact (Nat.not_le_of_lt (siteLayout_root_lt_copy (n := n) (hIdx i))) hCopy.1
    · obtain ⟨i, rfl⟩ := outputRequests_mem hw
      have hLt := layout_owns_lt hs (Or.inr hCopy)
      dsimp only at hLt
      omega
  have hForward (w) (hw : w ∈ gate ++ out) (p)
      (hp : SourceSiteData.Owns (siteLayout (n := n) fanout w.1) p) :
      p < w.2 / 2 ∧ w.2 < 2 * cap := by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, j, rfl⟩ := gateRequests_mem hw
      dsimp only
      rw [hGateTarget]
      refine ⟨siteLayout_owned_lt_gate (hGateSource i j) (Nat.le_add_right _ _) (hIdx i) hp, ?_⟩
      change 2 * ((allocateSitesList n fanout).2.getD (n + i.val) (0, 0, 0)).1 + j.val < _
      rw [allocateSitesList_read (hIdx i)]
      have hLt := hGateSite i
      have hLane := hGateLane i j
      omega
    · obtain ⟨i, rfl⟩ := outputRequests_mem hw
      let j := code.2[i.val]
      have hJ : j < fanout.length := hLen ▸ hOutWires _ (List.getElem_mem i.isLt)
      have hOwn := hp
      change (siteLayout (n := n) fanout j).Owns p at hOwn
      rw [← allocateSitesList_read hJ] at hOwn
      have hLt := layout_owns_lt (layout_getD_mem hJ) hOwn
      have hi := i.isLt
      dsimp only
      omega
  obtain ⟨hF, hSrc, hDst⟩ := layout_demands (by omega : (allocateSitesList n fanout).1 ≤ cap)
    hSource hFanout hTargets hFree hForward
  have hMap := congrArg Prod.fst (normalizeProgramCode_eq C hCap hNorm)
  change copyDemandsData sources ++ assignDemandSlots sources (gate ++ out) =
    norm.wires.toList.map WireDemand.asData at hMap
  rw [hMap] at hF hSrc hDst
  refine (validDemands_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro w hw
    have h := hF w.asData (List.mem_map_of_mem (Array.mem_toList_iff.mpr hw))
    rw [pow_succ]
    exact ⟨h.1, (show w.target < 2 * 2 ^ depth from h.2).trans_eq (Nat.mul_comm _ _)⟩
  · simpa only [List.map_map, Function.comp_def, WireDemand.asData] using hSrc
  · simpa only [List.map_map, Function.comp_def, WireDemand.asData] using hDst

end Obfuscation.Universal

end
