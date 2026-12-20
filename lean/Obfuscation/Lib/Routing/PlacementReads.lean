module

public import Obfuscation.Lib.Routing.PlacementNodes
public import Mathlib.Data.List.FinRange

/-!
Outside Lean: `Mathlib.Data.List.FinRange` (`List.ofFn_eq_map`),
`Mathlib.Data.List.Nodup` (`List.nodup_flatMap`, `List.Nodup.map`), and
Lean's `List.mem_zipIdx_iff_getElem?`, `List.map_flatMap` and `List.nodup_finRange`.

The ordered read list includes each gate argument and each output once,
with its own target slot. It has exactly the source multiplicities used by
the allocator, including when two arguments of the same gate read one wire.
-/

@[expose] public section

namespace Obfuscation.Routing

abbrev PlacementPlan.gateNode {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.gates.size) : PlacementNode n :=
  ⟨(plan.location (i.natAdd C.sourceCount)).root, .compute C.gates[i]⟩

abbrev PlacementPlan.outputNode {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (j : Fin o) : PlacementNode n :=
  ⟨(outputPosition plan.fits j).site.val, .output (C.output j)⟩

abbrev PlacementPlan.reads {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) : List (ℕ × ℕ) :=
  plan.nodes.flatMap PlacementNode.reads

theorem PlacementPlan.gate_mem {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.gates.size) : plan.gateNode i ∈ plan.nodes := by
  simpa only [placementRoot_gate] using plan.root_mem (i.natAdd C.sourceCount)

private theorem PlacementPlan.reads_split {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    plan.reads = ((List.finRange C.gates.size).flatMap fun i => (plan.gateNode i).reads) ++
      ((List.finRange o).map fun j => (C.output j, 2 * (plan.outputNode j).site)) := by
  have source (i : Fin C.sourceCount) :
      (placementRoot C plan.location (i.castLE (Nat.le_add_right _ _))).reads = [] := by
    by_cases h : i.val < C.inputs.size
    · rw [placementRoot_input _ _ _ h]
      rfl
    · rw [placementRoot_const _ _ _ (Nat.le_of_not_lt h) i.isLt]
      rfl
  change (placementNodes C plan.location plan.fits).flatMap PlacementNode.reads = _
  unfold placementNodes
  have empty {α : Type} (xs : List α) : (xs.flatMap fun _ => ([] : List (ℕ × ℕ))) = [] :=
    List.flatMap_eq_nil_iff.2 (fun _ _ => rfl)
  simp only [List.flatMap_append, List.flatMap_map, source, placementRoot_gate]
  simp [List.flatMap_assoc, List.flatMap_map, PlacementNode.reads, empty, ← List.map_eq_flatMap]

theorem PlacementPlan.reads_sources {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    plan.reads.map Prod.fst = C.reads := by
  have gates : (List.finRange C.gates.size).map (fun i => C.gates[i]) = C.gates.toList := by
    rw [← List.ofFn_eq_map]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  have source (i : Fin C.gates.size) : (plan.gateNode i).reads.map Prod.fst = C.gates[i].arguments := by
    cases h : C.gates[i] <;> simp [PlacementNode.reads, h, NormalGate.arguments, List.zipIdx]
  rw [plan.reads_split, NormalCircuit.reads, List.map_append, List.map_flatMap, ← gates, List.flatMap_map]
  simp [source, List.ofFn_eq_map]

/-- A gate's occurrence at the given public input port. -/
theorem PlacementPlan.gate_read {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    (i : Fin C.gates.size) {source : ℕ} (port : Port) (arg : C.gates[i].arguments[port.val]? = some source) :
    (source, 2 * (plan.gateNode i).site + port.val) ∈ plan.reads := by
  apply List.mem_flatMap.2
  refine ⟨_, plan.gate_mem i, List.mem_map.2 ?_⟩
  exact ⟨(source, port.val), List.mem_zipIdx_iff_getElem?.2 arg, rfl⟩

theorem PlacementPlan.output_read {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) (j : Fin o) :
    (C.output j, 2 * (plan.outputNode j).site) ∈ plan.reads :=
  List.mem_flatMap.2 ⟨_, plan.output_mem j, List.mem_cons_self⟩

private theorem PlacementPlan.gate_read_origin {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {i : Fin C.gates.size} {read : ℕ × ℕ} (mem : read ∈ (plan.gateNode i).reads) :
    read.1 ∈ C.gates[i].arguments ∧ read.2 / 2 = (plan.gateNode i).site := by
  obtain ⟨⟨source, port⟩, hp, rfl⟩ := List.mem_map.1 mem
  obtain ⟨bound, eq⟩ := List.mem_zipIdx' hp
  have small : port < 2 := Nat.lt_of_lt_of_le bound (by cases C.gates[i] <;> simp [NormalGate.arguments])
  refine ⟨?_, ?_⟩
  · rw [eq]
    exact List.getElem_mem bound
  · dsimp only
    omega

theorem PlacementPlan.read_target {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {read : ℕ × ℕ} (mem : read ∈ plan.reads) :
    (∃ i : Fin C.gates.size, read.1 ∈ C.gates[i].arguments ∧ read.2 / 2 = (plan.gateNode i).site) ∨
    (∃ j : Fin o, read = (C.output j, 2 * (plan.outputNode j).site)) := by
  rw [plan.reads_split, List.mem_append] at mem
  rcases mem with gate | output
  · obtain ⟨i, _, h⟩ := List.mem_flatMap.1 gate
    exact Or.inl ⟨i, plan.gate_read_origin h⟩
  · obtain ⟨j, _, eq⟩ := List.mem_map.1 output
    exact Or.inr ⟨j, eq.symm⟩

theorem PlacementPlan.target_bound {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C)
    {read : ℕ × ℕ} (mem : read ∈ plan.reads) : read.2 < 2 * siteCount q := by
  rcases plan.read_target mem with ⟨i, _, h⟩ | ⟨j, rfl⟩
  · have fits := plan.site_bound (plan.gate_mem i)
    omega
  · have fits : (plan.outputNode j).site < siteCount q := (outputPosition plan.fits j).site.isLt
    exact Nat.mul_lt_mul_of_pos_left fits (by decide)

theorem PlacementPlan.gate_sites_injective {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    Function.Injective (fun i : Fin C.gates.size => (plan.gateNode i).site) := by
  intro i j eq
  have locEq := plan.loc_injective (a := i.natAdd C.sourceCount) (b := j.natAdd C.sourceCount)
    (y := (plan.gateNode j).site) (Or.inl eq.symm) (Or.inl rfl)
  exact Fin.ext (Nat.add_left_cancel (Fin.val_eq_of_eq locEq))

theorem PlacementPlan.targets_nodup {q n o : ℕ} {C : NormalCircuit n o} (plan : PlacementPlan q C) :
    (plan.reads.map Prod.snd).Nodup := by
  rw [plan.reads_split, List.map_append, List.map_flatMap, List.map_map, List.nodup_append']
  refine ⟨List.nodup_flatMap.2 ⟨?_, (List.nodup_finRange _).imp ?_⟩, (List.nodup_finRange _).map ?_, ?_⟩
  · intro i _
    cases h : C.gates[i] <;> simp [PlacementNode.reads, h, NormalGate.arguments, List.zipIdx]
  · intro i j ne z h₁ h₂
    obtain ⟨a, ha, hA⟩ := List.mem_map.1 h₁
    obtain ⟨b, hb, hB⟩ := List.mem_map.1 h₂
    have eq := (plan.gate_read_origin ha).2.symm.trans
      ((congrArg (· / 2) (hA.trans hB.symm)).trans (plan.gate_read_origin hb).2)
    exact ne (plan.gate_sites_injective eq)
  · intro i j eq
    apply Fin.ext
    change 2 * (siteCount q - o + i.val) = 2 * (siteCount q - o + j.val) at eq
    omega
  · intro z inGates inOutputs
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 inGates
    obtain ⟨a, ha, eqA⟩ := List.mem_map.1 hi
    obtain ⟨j, _, eqB⟩ := List.mem_map.1 inOutputs
    have atGate := (plan.gate_read_origin ha).2
    have before : (plan.gateNode i).site < plan.occupied := plan.allocated_fits (i := i.natAdd _) (Or.inl rfl)
    have after : plan.occupied ≤ (plan.outputNode j).site := plan.output_above j
    change 2 * (plan.outputNode j).site = z at eqB
    omega

end Obfuscation.Routing

end
