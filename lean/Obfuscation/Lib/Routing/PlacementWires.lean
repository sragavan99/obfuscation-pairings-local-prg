module

public import Obfuscation.Lib.Routing.PlacementChains
public import Obfuscation.Lib.Routing.ReadAssignment

/-!
Outside Lean: `Mathlib.Data.List.Nodup` (`List.nodup_append'`,
`List.Nodup.map_on`, `List.inj_on_of_nodup_map`), and Lean's `List.mem_map`
and `Array.getElem?_eq_getElem`.

The frozen allocator assigns all computation reads to distinct slots of
their source chains. Together with the chain links they form a forward
partial matching, and every original argument and output read has a wire.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (DemandAssignment WireDemand)

abbrev PlacementPlan.indexed {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : List IndexedRead :=
  indexedReads (fun _ => 0) plan.reads

def PlacementPlan.wires {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : List WireDemand :=
  plan.chains ++ plan.indexed.map (dataWire plan.locations)

private theorem PlacementPlan.source_bound {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (formed : C.WellFormed) {read : ℕ × ℕ} (mem : read ∈ plan.reads) :
    read.1 < C.wireCount := by
  apply formed.read_bound
  rw [← plan.reads_sources]
  exact List.mem_map.2 ⟨read, mem, rfl⟩

private theorem PlacementPlan.data_source_at {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) (read : IndexedRead) (atI : read.source = i.val) :
    (dataWire plan.locations read).source = (plan.location i).slotForDemand read.ordinal := by
  have bound : i.val < plan.locations.size := plan.length.symm ▸ i.isLt
  change (plan.locations.getD read.source _).slotForDemand read.ordinal = _
  rw [atI, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem bound, Option.getD_some]

private theorem PlacementPlan.endpoint_mem {q n o : ℕ} {C : NormalCircuit n o} {plan : PlacementPlan q C}
    {read : IndexedRead} (mem : read ∈ plan.indexed) : read.endpoints ∈ plan.reads := by
  rw [← indexedReads_endpoints plan.reads (fun _ => 0)]
  exact List.mem_map.2 ⟨read, mem, rfl⟩

private theorem PlacementPlan.data_origin {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (formed : C.WellFormed) {read : IndexedRead} (mem : read ∈ plan.indexed) :
    ∃ i : Fin C.wireCount, read.source = i.val ∧ read.ordinal ≤ (plan.location i).copyCount + 1 ∧
      (dataWire plan.locations read).source = (plan.location i).slotForDemand read.ordinal := by
  have bound : read.source < C.wireCount := plan.source_bound formed (plan.endpoint_mem mem)
  let i : Fin C.wireCount := ⟨read.source, bound⟩
  have copies := plan.valid.copies (i.cast plan.length.symm)
  change (plan.location i).copyCount = C.demands.getD read.source 0 - 2 at copies
  rw [C.demands_read bound] at copies
  have ordinal := (indexedReads_bounds mem).2
  rw [plan.reads_sources] at ordinal
  exact ⟨i, rfl, by omega, plan.data_source_at i read rfl⟩

theorem PlacementPlan.assign {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (formed : C.WellFormed) :
    ∃ assigned, plan.reads.foldlM (fun state (source, target) => state.add plan.locations source target) plan.initial =
      some assigned ∧ assigned.wires.toList = plan.wires := by
  obtain ⟨assigned, run, wires⟩ := assignReads_spec plan.locations plan.reads (fun _ => 0) plan.initial
    (fun r mem => plan.length.symm ▸ plan.source_bound formed mem) (by simp)
    (by intro s hs; simp [hs])
  exact ⟨assigned, run, by rw [wires, plan.initial_wires]; rfl⟩

theorem PlacementPlan.wire_for_read {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) {target : ℕ} (mem : (i.val, target) ∈ plan.reads) :
    ∃ ordinal, (⟨(plan.location i).slotForDemand ordinal, target⟩ : WireDemand) ∈ plan.wires := by
  rw [← indexedReads_endpoints plan.reads (fun _ => 0)] at mem
  obtain ⟨read, inReads, endpoints⟩ := List.mem_map.1 mem
  have source : read.source = i.val := congrArg Prod.fst endpoints
  have atTarget : read.target = target := congrArg Prod.snd endpoints
  have dataEq : dataWire plan.locations read = ⟨(plan.location i).slotForDemand read.ordinal, target⟩ := by
    exact congrArg₂ WireDemand.mk (plan.data_source_at i read source) atTarget
  exact ⟨read.ordinal, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨read, inReads, dataEq⟩))⟩

private theorem PlacementPlan.data_forward {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (formed : C.WellFormed) {read : IndexedRead} (mem : read ∈ plan.indexed) :
    (dataWire plan.locations read).source / 2 < read.target / 2 ∧ read.target < 2 * siteCount q := by
  have endMem := plan.endpoint_mem mem
  refine ⟨?_, plan.target_bound endMem⟩
  obtain ⟨i, source, _, slot⟩ := plan.data_origin formed mem
  rw [slot]
  have allocated := dataSlot_allocated (plan.location i) read.ordinal
  rcases plan.read_target endMem with ⟨j, arg, target⟩ | ⟨j, output⟩
  · have before : i.val < C.sourceCount + j.val := source ▸ formed.2.2.1 j read.source arg
    change read.target / 2 = (plan.gateNode j).site at target
    rw [target]
    exact plan.valid.site_before_gate (i := i.cast plan.length.symm)
      (j := (j.natAdd C.sourceCount).cast plan.length.symm) before (Nat.le_add_right _ _) allocated
  · have target : read.target = 2 * (plan.outputNode j).site := congrArg Prod.snd output
    have sourceBefore := plan.allocated_fits allocated
    have outputAfter : plan.occupied ≤ (plan.outputNode j).site := plan.output_above j
    omega

private theorem PlacementPlan.data_source_nodup {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (formed : C.WellFormed) : ((plan.indexed.map (dataWire plan.locations)).map WireDemand.source).Nodup := by
  have keys := indexedReads_keys_nodup plan.reads (fun _ => 0)
  rw [List.map_map]
  apply (keys.of_map IndexedRead.key).map_on
  intro a ha b hb same
  obtain ⟨i, sourceA, ordA, slotA⟩ := plan.data_origin formed ha
  obtain ⟨j, sourceB, ordB, slotB⟩ := plan.data_origin formed hb
  change (dataWire plan.locations a).source = (dataWire plan.locations b).source at same
  rw [slotA, slotB] at same
  have idx := plan.loc_injective (congrArg (· / 2) same ▸ dataSlot_allocated (plan.location i) a.ordinal)
    (dataSlot_allocated (plan.location j) b.ordinal)
  subst j
  have equal := dataSlot_injective (plan.root_before_copies i) ordA ordB same
  exact List.inj_on_of_nodup_map keys ha hb (Prod.ext (sourceA.trans sourceB.symm) equal)

private theorem PlacementPlan.data_target_nodup {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    ((plan.indexed.map (dataWire plan.locations)).map WireDemand.target).Nodup := by
  have same : ((plan.indexed.map (dataWire plan.locations)).map WireDemand.target) = plan.reads.map Prod.snd := by
    rw [← indexedReads_endpoints plan.reads (fun _ => 0), List.map_map, List.map_map]
    rfl
  exact same.symm ▸ plan.targets_nodup

private theorem PlacementPlan.source_disjoint {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (formed : C.WellFormed) :
    List.Disjoint (plan.chains.map WireDemand.source) ((plan.indexed.map (dataWire plan.locations)).map WireDemand.source) := by
  intro slot inChain inData
  obtain ⟨wire, hw, eqA⟩ := List.mem_map.1 inChain
  obtain ⟨i, k, hk, rfl⟩ := plan.chain_origin hw
  obtain ⟨d, hd, eqB⟩ := List.mem_map.1 inData
  obtain ⟨read, hr, rfl⟩ := List.mem_map.1 hd
  obtain ⟨j, _, ordinal, port⟩ := plan.data_origin formed hr
  have eq := eqB.trans eqA.symm
  rw [port] at eq
  have idx := plan.loc_injective
    (congrArg (· / 2) eq ▸ dataSlot_allocated (plan.location j) read.ordinal) (chainDemand_source hk)
  subst j
  exact dataSlot_separate_chain (plan.root_before_copies i) ordinal hk eq

private theorem PlacementPlan.target_disjoint {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    List.Disjoint (plan.chains.map WireDemand.target) ((plan.indexed.map (dataWire plan.locations)).map WireDemand.target) := by
  intro slot inChain inData
  obtain ⟨wire, hw, eqA⟩ := List.mem_map.1 inChain
  obtain ⟨i, k, hk, rfl⟩ := plan.chain_origin hw
  obtain ⟨d, hd, eqB⟩ := List.mem_map.1 inData
  obtain ⟨read, hr, rfl⟩ := List.mem_map.1 hd
  have target : read.target = 2 * ((plan.location i).firstCopy + k) := eqB.trans eqA.symm
  have copy := plan.copy_mem i k hk
  rcases plan.read_target (plan.endpoint_mem hr) with ⟨j, _, site⟩ | ⟨j, eq⟩
  · change read.target / 2 = (plan.gateNode j).site at site
    have same : (plan.location i).firstCopy + k = (plan.gateNode j).site := by omega
    have conflict := congrArg PlacementNode.op (plan.nodes_consistent copy (plan.gate_mem j) same)
    cases conflict
  · have output : read.target = 2 * (plan.outputNode j).site := congrArg Prod.snd eq
    have same : (plan.location i).firstCopy + k = (plan.outputNode j).site := by omega
    have conflict := congrArg PlacementNode.op (plan.nodes_consistent copy (plan.output_mem j) same)
    cases conflict

theorem PlacementPlan.forward {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (formed : C.WellFormed) : ForwardDemands (siteCount q) plan.wires := by
  refine ⟨?_, ?_, ?_⟩
  · intro wire mem
    rcases List.mem_append.1 mem with chain | data
    · exact plan.chain_forward chain
    · obtain ⟨read, hr, rfl⟩ := List.mem_map.1 data
      exact plan.data_forward formed hr
  · rw [PlacementPlan.wires, List.map_append, List.nodup_append']
    exact ⟨plan.chain_sources_nodup, plan.data_source_nodup formed, plan.source_disjoint formed⟩
  · rw [PlacementPlan.wires, List.map_append, List.nodup_append']
    exact ⟨plan.chain_targets_nodup, plan.data_target_nodup, plan.target_disjoint⟩

end Obfuscation.Routing

end
