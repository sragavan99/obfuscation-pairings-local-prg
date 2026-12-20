module

public import Obfuscation.Lib.Routing.PlacementReads
public import Obfuscation.Lib.Routing.SourceSlots

/-!
Outside Lean: `Mathlib.Data.List.Nodup` (`List.nodup_flatMap`,
`List.Nodup.map`), and Lean's `Array.toList_flatMap`, `List.nodup_range`,
`List.ext_getElem` and `List.getElem_range`.

The copy links of distinct allocations have disjoint slots at both ends.
Each individual chain travels forward and feeds its own copy sites in order.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (DemandAssignment SourceSites WireDemand)

abbrev PlacementPlan.initial {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : DemandAssignment :=
  ⟨Array.replicate plan.locations.size 0, plan.locations.flatMap SourceSites.copyWires⟩

def PlacementPlan.chains {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : List WireDemand :=
  (List.finRange C.wireCount).flatMap fun i =>
    (List.range (plan.location i).copyCount).map (chainDemand (plan.location i))

theorem PlacementPlan.initial_wires {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    plan.initial.wires.toList = plan.chains := by
  have locationList : plan.locations.toList = (List.finRange C.wireCount).map plan.location := by
    apply List.ext_getElem
    · simp [plan.length]
    · intro i h₁ h₂
      simp [List.getElem_finRange]
  change (plan.locations.flatMap SourceSites.copyWires).toList = _
  rw [Array.toList_flatMap, locationList, List.flatMap_map, PlacementPlan.chains]
  congr 1
  funext i
  apply List.ext_getElem
  · simp [SourceSites.copyWires]
  · intro j h₁ h₂
    have bound : j < (plan.location i).copyCount := by simpa using h₂
    simpa only [Array.getElem_toList, List.getElem_map, List.getElem_range] using
      copyWires_read (plan.location i) j bound

theorem PlacementPlan.chain_mem {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) {j : ℕ} (bound : j < (plan.location i).copyCount) :
    chainDemand (plan.location i) j ∈ plan.chains :=
  List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_range.2 bound, rfl⟩⟩

theorem PlacementPlan.chain_origin {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {wire : WireDemand} (mem : wire ∈ plan.chains) :
    ∃ i : Fin C.wireCount, ∃ j < (plan.location i).copyCount, wire = chainDemand (plan.location i) j := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 mem
  obtain ⟨j, hj, eq⟩ := List.mem_map.1 hi
  exact ⟨i, j, List.mem_range.1 hj, eq.symm⟩

theorem PlacementPlan.root_before_copies {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) : (plan.location i).root < (plan.location i).firstCopy :=
  (plan.valid.nonoverlap (i.cast plan.length.symm)).2.1

theorem PlacementPlan.chain_forward {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {wire : WireDemand} (mem : wire ∈ plan.chains) :
    wire.source / 2 < wire.target / 2 ∧ wire.target < 2 * siteCount q := by
  obtain ⟨i, j, bound, rfl⟩ := plan.chain_origin mem
  have target := plan.allocated_fits (i := i) (chainDemand_target bound)
  have enough := plan.enough
  exact ⟨chainDemand_forward (plan.root_before_copies i) j, by omega⟩

private theorem chainSlots_nodup {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (endpoint : WireDemand → ℕ)
    (resident : ∀ {loc j}, j < SourceSites.copyCount loc → AllocatedTo loc (endpoint (chainDemand loc j) / 2))
    (distinct : ∀ i : Fin C.wireCount, Function.Injective (fun j => endpoint (chainDemand (plan.location i) j))) :
    (plan.chains.map endpoint).Nodup := by
  rw [PlacementPlan.chains, List.map_flatMap]
  simp only [List.map_map]
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_range.map (distinct i), (List.nodup_finRange _).imp ?_⟩
  intro i k unequal slot left right
  obtain ⟨a, ha, eqA⟩ := List.mem_map.1 left
  obtain ⟨b, hb, eqB⟩ := List.mem_map.1 right
  have aHere := resident (List.mem_range.1 ha)
  have bHere := resident (List.mem_range.1 hb)
  change endpoint (chainDemand (plan.location i) a) = slot at eqA
  change endpoint (chainDemand (plan.location k) b) = slot at eqB
  rw [eqA] at aHere
  rw [eqB] at bHere
  exact unequal (plan.loc_injective aHere bHere)

theorem PlacementPlan.chain_sources_nodup {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    (plan.chains.map WireDemand.source).Nodup :=
  chainSlots_nodup plan WireDemand.source chainDemand_source
    (fun i _ _ h => chainDemand_source_inj (plan.root_before_copies i) h)

theorem PlacementPlan.chain_targets_nodup {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    (plan.chains.map WireDemand.target).Nodup :=
  chainSlots_nodup plan WireDemand.target chainDemand_target (fun _ _ _ h => chainDemand_target_inj h)

end Obfuscation.Routing

end
