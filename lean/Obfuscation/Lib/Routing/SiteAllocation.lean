module

public import Obfuscation.Defs.Routing.Compiler
public import Obfuscation.Lib.Routing.NormalCounts
public import Mathlib.Data.List.Nodup

/-!
Outside Lean: Lean's `List.finRange_map_val`, `List.range'_succ`, `Array.toList_push`,
`Array.getElem_push_lt` and `Array.getElem_push_eq`.

The universal allocator puts the data roots first. Each source's copy
interval and each gate's root followed by its copy interval consumes one new
stretch of sites, in wire order. The placement reuses this allocation.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (SourceSites allocateSites)

/-- The first and last boundaries of the new sites consumed for a source. -/
def allocationBegin (initial i : ℕ) (sources : SourceSites) : ℕ :=
  if i < initial then sources.firstCopy else sources.root

def allocationEnd (sources : SourceSites) : ℕ := sources.firstCopy + sources.copyCount

def AllocatedTo (sources : SourceSites) (site : ℕ) : Prop :=
  site = sources.root ∨ (sources.firstCopy ≤ site ∧ site < allocationEnd sources)

structure SiteAllocation (initial occupied : ℕ) (fanout : Array ℕ) (locations : Array SourceSites) : Prop where
  initial_le : initial ≤ occupied
  count : occupied = initial + (locations.size - initial) + (locations.toList.map SourceSites.copyCount).sum
  copies : ∀ i : Fin locations.size, (locations[i.val]).copyCount = fanout.getD i.val 0 - 2
  root : ∀ i : Fin locations.size, if i.val < initial then (locations[i.val]).root = i.val
    else initial ≤ (locations[i.val]).root ∧ (locations[i.val]).firstCopy = (locations[i.val]).root + 1
  nonoverlap : ∀ i : Fin locations.size, initial ≤ (locations[i.val]).firstCopy ∧
    (locations[i.val]).root < (locations[i.val]).firstCopy ∧ allocationEnd locations[i.val] ≤ occupied
  order : ∀ i j : Fin locations.size, i.val < j.val →
    allocationEnd locations[i.val] ≤ allocationBegin initial j.val locations[j.val]

private def allocateOne (n : ℕ) (fanout : Array ℕ) (state : ℕ × Array SourceSites)
    (i : Fin fanout.size) : ℕ × Array SourceSites :=
  let copies := fanout[i] - 2
  let site := if i.val < n then ⟨i.val, state.1, copies⟩ else ⟨state.1, state.1 + 1, copies⟩
  (site.firstCopy + copies, state.2.push site)

private theorem allocateOne_spec {n next : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n next fanout locations) (i : Fin fanout.size) (index : i.val = locations.size) :
    SiteAllocation n (allocateOne n fanout (next, locations) i).1 fanout
      (allocateOne n fanout (next, locations) i).2 := by
  let d := fanout[i] - 2
  let region : SourceSites := if i.val < n then ⟨i.val, next, d⟩ else ⟨next, next + 1, d⟩
  let new := locations.push region
  have regionCount : region.copyCount = d := by unfold region; split <;> rfl
  have step : allocateOne n fanout (next, locations) i = (allocationEnd region, new) := by
    rw [allocationEnd, regionCount]
    rfl
  rw [step]
  have prior (j : Fin new.size) (h : j.val < locations.size) : new[j.val] = locations[j.val] := by
    exact Array.getElem_push_lt h
  have last (j : Fin new.size) (h : ¬j.val < locations.size) : j.val = locations.size ∧ new[j.val] = region := by
    have bound := j.isLt
    change j.val < (locations.push region).size at bound
    have eq : j.val = locations.size := by simp only [Array.size_push] at bound; omega
    refine ⟨eq, ?_⟩
    change (locations.push region)[j.val] = region
    simp [Array.getElem_push, h]
  have nextLe : next ≤ allocationEnd region := by
    unfold region allocationEnd
    split <;> simp
    omega
  refine ⟨valid.initial_le.trans nextLe, ?_, ?_, ?_, ?_, ?_⟩
  · unfold new
    rw [Array.size_push, Array.toList_push, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have prev := valid.count
    unfold region allocationEnd
    split <;> simp_all <;> omega
  · intro j
    by_cases old : j.val < locations.size
    · rw [prior j old]
      exact valid.copies ⟨j.val, old⟩
    · obtain ⟨eq, read⟩ := last j old
      rw [read, regionCount, eq, ← index]
      simp [d, Array.getD_eq_getD_getElem?, i.isLt]
  · intro j
    by_cases old : j.val < locations.size
    · rw [prior j old]
      exact valid.root ⟨j.val, old⟩
    · obtain ⟨eq, read⟩ := last j old
      rw [read, eq, ← index]
      unfold region
      by_cases h : i.val < n <;> simp [h, valid.initial_le]
  · intro j
    by_cases old : j.val < locations.size
    · rw [prior j old]
      have h := valid.nonoverlap ⟨j.val, old⟩
      exact ⟨h.1, h.2.1, h.2.2.trans nextLe⟩
    · obtain ⟨_, read⟩ := last j old
      rw [read]
      have lower := valid.initial_le
      unfold region
      split <;> dsimp <;> omega
  · intro j k order
    have old : j.val < locations.size := by
      have bound := k.isLt
      change k.val < (locations.push region).size at bound
      simp only [Array.size_push] at bound
      omega
    rw [prior j old]
    by_cases oldK : k.val < locations.size
    · rw [prior k oldK]
      exact valid.order ⟨j.val, old⟩ ⟨k.val, oldK⟩ order
    · obtain ⟨eq, read⟩ := last k oldK
      rw [read, eq, ← index, allocationBegin]
      have prior := (valid.nonoverlap ⟨j.val, old⟩).2.2
      unfold region
      by_cases h : i.val < n <;> simpa only [h, ite_true, ite_false] using prior

private theorem allocateFold_spec {n : ℕ} {fanout : Array ℕ} (seq : List (Fin fanout.size))
    (next : ℕ) (locations : Array SourceSites) (valid : SiteAllocation n next fanout locations)
    (order : seq.map Fin.val = List.range' locations.size seq.length) :
    let result := seq.foldl (allocateOne n fanout) (next, locations)
    SiteAllocation n result.1 fanout result.2 ∧ result.2.size = locations.size + seq.length := by
  induction seq generalizing next locations with
  | nil => exact ⟨valid, (Nat.add_zero _).symm⟩
  | cons i rest ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at order
    obtain ⟨current, tail⟩ := order
    have one := allocateOne_spec valid i current
    have step := ih _ _ one (by simpa [allocateOne] using tail)
    refine ⟨step.1, ?_⟩
    change (rest.foldl (allocateOne n fanout) (allocateOne n fanout (next, locations) i)).2.size = _
    rw [step.2]
    have nextSize : (allocateOne n fanout (next, locations) i).2.size = locations.size + 1 := by simp [allocateOne]
    rw [nextSize, List.length_cons]
    omega

theorem allocateSites_spec (n : ℕ) (fanout : Array ℕ) :
    let result := allocateSites n fanout
    SiteAllocation n result.1 fanout result.2 ∧ result.2.size = fanout.size := by
  have empty : SiteAllocation n n fanout #[] := by
    refine ⟨le_rfl, by simp, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact (Fin.elim0 i)
  have run := allocateFold_spec (List.finRange fanout.size) n #[] empty (by simp [List.range_eq_range'])
  change SiteAllocation n (List.foldl (allocateOne n fanout) (n, #[]) (List.finRange fanout.size)).1 fanout
    (List.foldl (allocateOne n fanout) (n, #[]) (List.finRange fanout.size)).2 ∧ _
  refine ⟨run.1, ?_⟩
  change (List.foldl (allocateOne n fanout) (n, #[]) (List.finRange fanout.size)).2.size = _
  simpa using run.2

theorem SiteAllocation.fits {n occupied : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n occupied fanout locations) (i : Fin locations.size) {y : ℕ}
    (here : AllocatedTo locations[i.val] y) : y < occupied := by
  have ⟨_, root, finish⟩ := valid.nonoverlap i
  rcases here with rfl | ⟨_, copy⟩
  · unfold allocationEnd at finish
    omega
  · exact copy.trans_le finish

theorem SiteAllocation.root_lower {n occupied : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n occupied fanout locations) (i : Fin locations.size) (h : n ≤ i.val) :
    n ≤ locations[i.val].root := by
  have root := valid.root i
  rw [ite_eq_right (by omega)] at root
  exact root.1

theorem SiteAllocation.site_before_gate {n occupied : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n occupied fanout locations) {i j : Fin locations.size}
    (order : i.val < j.val) (gate : n ≤ j.val) {y : ℕ} (here : AllocatedTo locations[i.val] y) :
    y < locations[j.val].root := by
  have earlier := valid.order i j order
  rw [allocationBegin, ite_eq_right (by omega)] at earlier
  have ⟨_, root, finish⟩ := valid.nonoverlap i
  rcases here with rfl | ⟨_, later⟩
  · unfold allocationEnd at earlier
    omega
  · exact later.trans_le earlier

private theorem SiteAllocation.below_initial {n occupied : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n occupied fanout locations) {i : Fin locations.size} {y : ℕ}
    (small : y < n) (here : AllocatedTo locations[i.val] y) : y = i.val := by
  obtain ⟨start, _, _⟩ := valid.nonoverlap i
  rcases here with equal | ⟨h, _⟩
  · by_cases root : i.val < n
    · have atIndex := valid.root i
      rw [ite_eq_left root] at atIndex
      exact equal.trans atIndex
    · have other := valid.root_lower i (by omega)
      omega
  · omega

private theorem SiteAllocation.of_above_initial {n occupied : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n occupied fanout locations) {i : Fin locations.size} {y : ℕ}
    (above : n ≤ y) (here : AllocatedTo locations[i.val] y) :
    allocationBegin n i.val locations[i.val] ≤ y ∧ y < allocationEnd locations[i.val] := by
  have root := valid.root i
  have ⟨_, before, _⟩ := valid.nonoverlap i
  by_cases h : i.val < n
  · rw [ite_eq_left h] at root
    rw [allocationBegin, ite_eq_left h]
    rcases here with eq | span
    · omega
    · exact span
  · rw [allocationBegin, ite_eq_right h]
    rcases here with eq | ⟨lo, hi⟩
    · rw [eq]
      exact ⟨le_rfl, before.trans_le (Nat.le_add_right _ _)⟩
    · exact ⟨before.le.trans lo, hi⟩

theorem SiteAllocation.location_injective {n occupied : ℕ} {fanout : Array ℕ} {locations : Array SourceSites}
    (valid : SiteAllocation n occupied fanout locations) {i j : Fin locations.size} {y : ℕ}
    (left : AllocatedTo locations[i.val] y) (right : AllocatedTo locations[j.val] y) : i = j := by
  apply Fin.ext
  by_cases small : y < n
  · exact (valid.below_initial small left).symm.trans (valid.below_initial small right)
  · have a := valid.of_above_initial (by omega) left
    have b := valid.of_above_initial (by omega) right
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · have ord := valid.order i j lt
      omega
    · exact same
    · have ord := valid.order j i gt
      omega

/-- The allocator uses exactly the wire roots and excess copies charged in the site demand. -/
theorem allocation_siteDemand {n o occupied : ℕ} {C : NormalCircuit n o} {locations : Array SourceSites}
    (valid : SiteAllocation C.sourceCount occupied C.demands locations) (length : locations.size = C.wireCount) :
    occupied + o = C.siteDemand := by
  have counts : (locations.toList.map SourceSites.copyCount) = (C.demands.toList.map (· - 2)) := by
    apply List.ext_getElem
    · simp [length, NormalCircuit.demands_size]
    · intro i hL hR
      have good : i < locations.size := by simpa using hL
      have available : i < C.demands.size := by simpa [C.demands_size, ← length] using good
      have copy := valid.copies ⟨i, good⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem available, Option.getD_some] at copy
      simpa only [List.getElem_map, Array.getElem_toList] using copy
  have used := valid.count
  rw [length, counts] at used
  have base : C.sourceCount ≤ C.wireCount := Nat.le_add_right _ _
  unfold NormalCircuit.siteDemand
  omega

end Obfuscation.Routing

end
