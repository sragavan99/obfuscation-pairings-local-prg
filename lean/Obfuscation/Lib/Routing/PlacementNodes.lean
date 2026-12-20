module

public import Obfuscation.Lib.Routing.LayoutCompilation
public import Obfuscation.Lib.Routing.SiteAllocation

/-!
Outside Lean: Lean's `List.mem_finRange`, `List.mem_range`, `List.mem_flatMap`,
`List.mem_map`, `Fin.natAdd`, and `Fin.castLE`.

The placement lists one computation root per wire, its distribution copies,
and the output copies. Roots and their copies lie in disjoint allocations.
The output sites lie beyond every allocation and retain their original order.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (SourceSites allocateSites)

structure PlacementPlan {n o : ℕ} (q : ℕ) (C : NormalCircuit n o) where
  occupied : ℕ
  locations : Array SourceSites
  length : locations.size = C.wireCount
  valid : SiteAllocation C.sourceCount occupied C.demands locations
  enough : occupied + o ≤ siteCount q

abbrev PlacementPlan.location {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) : SourceSites := plan.locations[i.val]'(plan.length.symm ▸ i.isLt)

theorem PlacementPlan.fits {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : o ≤ siteCount q :=
  Nat.le_trans (Nat.le_add_left _ _) plan.enough

abbrev PlacementPlan.nodes {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : List (PlacementNode n) :=
  placementNodes C plan.location plan.fits

theorem PlacementPlan.forCircuit {q n o : ℕ} (C : NormalCircuit n o) (enough : C.siteDemand ≤ siteCount q) :
    ∃ plan : PlacementPlan q C, allocateSites C.sourceCount C.demands = (plan.occupied, plan.locations) := by
  obtain ⟨valid, length⟩ := allocateSites_spec C.sourceCount C.demands
  have length' := length.trans C.demands_size
  have total := allocation_siteDemand valid length'
  exact ⟨⟨_, _, length', valid, total ▸ enough⟩, rfl⟩

theorem PlacementPlan.node_cases {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {node : PlacementNode n} (mem : node ∈ plan.nodes) :
    (∃ i, node = placementRoot C plan.location i) ∨
    (∃ i : Fin C.wireCount, ∃ j < (plan.location i).copyCount, node = ⟨(plan.location i).firstCopy + j, .copy⟩) ∨
    (∃ j : Fin o, node = ⟨(outputPosition plan.fits j).site.val, .output (C.output j)⟩) := by
  simp only [placementNodes, List.mem_append] at mem
  rcases mem with ((source | gate) | copy) | outputs
  · obtain ⟨i, _, eq⟩ := List.mem_map.1 source
    exact Or.inl ⟨i.castLE (Nat.le_add_right _ _), eq.symm⟩
  · obtain ⟨i, _, eq⟩ := List.mem_map.1 gate
    exact Or.inl ⟨i.natAdd C.sourceCount, eq.symm⟩
  · obtain ⟨i, _, reads⟩ := List.mem_flatMap.1 copy
    obtain ⟨j, hj, eq⟩ := List.mem_map.1 reads
    exact Or.inr (Or.inl ⟨i, j, List.mem_range.1 hj, eq.symm⟩)
  · obtain ⟨j, _, eq⟩ := List.mem_map.1 outputs
    exact Or.inr (Or.inr ⟨j, eq.symm⟩)

theorem PlacementPlan.root_mem {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) : placementRoot C plan.location i ∈ plan.nodes := by
  simp only [placementNodes, List.mem_append]
  by_cases h : i.val < C.sourceCount
  · let j : Fin C.sourceCount := ⟨i.val, h⟩
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)))
  · let j : Fin C.gates.size := ⟨i.val - C.sourceCount, by
      have bound := i.isLt
      unfold NormalCircuit.wireCount at bound
      omega⟩
    have eq : j.natAdd C.sourceCount = i := by
      apply Fin.ext
      change C.sourceCount + (i.val - C.sourceCount) = i.val
      omega
    exact Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨j, List.mem_finRange j, congrArg _ eq⟩)))

theorem PlacementPlan.copy_mem {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) (j : ℕ) (bound : j < (plan.location i).copyCount) :
    (⟨(plan.location i).firstCopy + j, .copy⟩ : PlacementNode n) ∈ plan.nodes := by
  simp only [placementNodes, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_range.2 bound, rfl⟩⟩))

theorem PlacementPlan.output_mem {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (j : Fin o) :
    (⟨(outputPosition plan.fits j).site.val, .output (C.output j)⟩ : PlacementNode n) ∈ plan.nodes := by
  simp only [placementNodes, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

theorem PlacementPlan.allocated_fits {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {i : Fin C.wireCount} {y : ℕ} (allocated : AllocatedTo (plan.location i) y) : y < plan.occupied :=
  plan.valid.fits (i := i.cast plan.length.symm) allocated

theorem PlacementPlan.site_bound {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {node : PlacementNode n} (mem : node ∈ plan.nodes) : node.site < siteCount q := by
  rcases plan.node_cases mem with ⟨i, rfl⟩ | ⟨i, j, copy, rfl⟩ | ⟨j, rfl⟩
  · exact (plan.allocated_fits (i := i) (Or.inl rfl)).trans_le (Nat.le_trans (Nat.le_add_right _ _) plan.enough)
  · have allocated : AllocatedTo (plan.location i) ((plan.location i).firstCopy + j) := by
      right
      unfold allocationEnd
      omega
    exact (plan.allocated_fits (i := i) allocated).trans_le (Nat.le_trans (Nat.le_add_right _ _) plan.enough)
  · exact (outputPosition plan.fits j).site.isLt

theorem PlacementPlan.loc_injective {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {a b : Fin C.wireCount} {y : ℕ} (inA : AllocatedTo (plan.location a) y) (inB : AllocatedTo (plan.location b) y) :
    a = b := by
  have eq := plan.valid.location_injective (i := a.cast plan.length.symm) (j := b.cast plan.length.symm) inA inB
  exact Fin.ext (congrArg (fun i : Fin plan.locations.size => i.val) eq)

private theorem copy_allocated {loc : SourceSites} {j : ℕ} (copy : j < loc.copyCount) :
    AllocatedTo loc (loc.firstCopy + j) := by
  right
  unfold allocationEnd
  omega

theorem PlacementPlan.output_above {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (j : Fin o) :
    plan.occupied ≤ (outputPosition plan.fits j).site.val := by
  have fits := plan.enough
  change plan.occupied ≤ siteCount q - o + j.val
  omega

theorem PlacementPlan.nodes_consistent {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {a b : PlacementNode n} (ha : a ∈ plan.nodes) (hb : b ∈ plan.nodes) (same : a.site = b.site) : a = b := by
  have internalBefore {i : Fin C.wireCount} {y : ℕ} (allocated : AllocatedTo (plan.location i) y) (j : Fin o)
      (eq : y = (outputPosition plan.fits j).site.val) : False := by
    have above := plan.output_above j
    rw [← eq] at above
    exact (Nat.not_lt_of_ge above) (plan.allocated_fits allocated)
  have beforeFirst (i : Fin C.wireCount) : (plan.location i).root < (plan.location i).firstCopy :=
    (plan.valid.nonoverlap (i.cast plan.length.symm)).2.1
  rcases plan.node_cases ha with ⟨i, rfl⟩ | ⟨i, j, jFit, rfl⟩ | ⟨j, rfl⟩
  · have atI : AllocatedTo (plan.location i) (plan.location i).root := Or.inl rfl
    rcases plan.node_cases hb with ⟨k, rfl⟩ | ⟨k, t, tFit, rfl⟩ | ⟨k, rfl⟩
    · change (plan.location i).root = (plan.location k).root at same
      have idx := plan.loc_injective (same ▸ atI) (Or.inl rfl : AllocatedTo (plan.location k) (plan.location k).root)
      exact congrArg (placementRoot C plan.location) idx
    · change (plan.location i).root = (plan.location k).firstCopy + t at same
      have idx := plan.loc_injective (same ▸ atI) (copy_allocated tFit : AllocatedTo (plan.location k) _)
      subst k
      have below := beforeFirst i
      omega
    · exact (internalBefore atI k same).elim
  · have atI := copy_allocated jFit
    rcases plan.node_cases hb with ⟨k, rfl⟩ | ⟨k, t, tFit, rfl⟩ | ⟨k, rfl⟩
    · change (plan.location i).firstCopy + j = (plan.location k).root at same
      have idx := plan.loc_injective (same ▸ atI) (Or.inl rfl : AllocatedTo (plan.location k) (plan.location k).root)
      subst k
      have below := beforeFirst i
      omega
    · change (plan.location i).firstCopy + j = (plan.location k).firstCopy + t at same
      have idx := plan.loc_injective (same ▸ atI) (copy_allocated tFit : AllocatedTo (plan.location k) _)
      subst k
      obtain rfl : j = t := by omega
      rfl
    · exact (internalBefore atI k same).elim
  · rcases plan.node_cases hb with ⟨k, rfl⟩ | ⟨k, t, tFit, rfl⟩ | ⟨k, rfl⟩
    · exact (internalBefore (Or.inl rfl : AllocatedTo (plan.location k) (plan.location k).root) j same.symm).elim
    · exact (internalBefore (copy_allocated tFit) j same.symm).elim
    · change siteCount q - o + j.val = siteCount q - o + k.val at same
      have eq : j = k := Fin.ext (Nat.add_left_cancel same)
      rw [eq]

theorem placementRoot_gate {n o : ℕ} (C : NormalCircuit n o) (location : Fin C.wireCount → SourceSites)
    (j : Fin C.gates.size) :
    placementRoot C location (j.natAdd C.sourceCount) =
      ⟨(location (j.natAdd C.sourceCount)).root, .compute C.gates[j]⟩ := by
  have outsideInputs : ¬C.sourceCount + j.val < C.inputs.size := by unfold NormalCircuit.sourceCount; omega
  have outsideSources : ¬C.sourceCount + j.val < C.sourceCount := by omega
  simp [placementRoot, Fin.val_natAdd, outsideInputs, outsideSources]

theorem placementRoot_input {n o : ℕ} (C : NormalCircuit n o) (location : Fin C.wireCount → SourceSites)
    (i : Fin C.wireCount) (small : i.val < C.inputs.size) :
    placementRoot C location i = ⟨(location i).root, .input C.inputs[i.val]⟩ := by simp [placementRoot, small]

theorem placementRoot_const {n o : ℕ} (C : NormalCircuit n o) (location : Fin C.wireCount → SourceSites)
    (i : Fin C.wireCount) (left : C.inputs.size ≤ i.val) (right : i.val < C.sourceCount) :
    placementRoot C location i = ⟨(location i).root, .const (i.val == C.inputs.size + 1)⟩ := by
  simp [placementRoot, Nat.not_lt.2 left, right]

theorem PlacementPlan.input_root_site {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {i : Fin C.wireCount} (small : i.val < C.sourceCount) : (plan.location i).root = i.val := by
  have eq := plan.valid.root (i.cast plan.length.symm)
  change (if i.val < C.sourceCount then _ else _) at eq
  rw [ite_eq_left small] at eq
  exact eq

end Obfuscation.Routing

end
