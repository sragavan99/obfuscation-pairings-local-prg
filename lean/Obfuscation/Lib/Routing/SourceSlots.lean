module

public import Obfuscation.Lib.Routing.SiteAllocation

/-!
Outside Lean: Lean's `Array.getElem_ofFn`, `Array.size_ofFn`, and `Nat.div_add_mod`.

The frozen allocator uses port zero at the root and each copy for data
requests. The right port continues the chain, except at its last vertex where
it serves the last data request. Every allocated demand has a distinct slot.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (SourceSites WireDemand)

/-- The link to the copy at the given offset in a distribution chain. -/
def chainDemand (loc : SourceSites) (i : ℕ) : WireDemand :=
  ⟨2 * (if i = 0 then loc.root else loc.firstCopy + (i - 1)) + 1, 2 * (loc.firstCopy + i)⟩

theorem copyWires_read (loc : SourceSites) (i : ℕ) (hi : i < loc.copyCount) :
    loc.copyWires[i]'(by simpa [SourceSites.copyWires] using hi) = chainDemand loc i := by
  simp [SourceSites.copyWires, chainDemand]

theorem chainDemand_source {loc : SourceSites} {i : ℕ} (bound : i < loc.copyCount) :
    AllocatedTo loc ((chainDemand loc i).source / 2) := by
  change AllocatedTo loc ((2 * (if i = 0 then loc.root else loc.firstCopy + (i - 1)) + 1) / 2)
  by_cases first : i = 0
  · have eq : (2 * (if i = 0 then loc.root else loc.firstCopy + (i - 1)) + 1) / 2 = loc.root := by
      rw [ite_eq_left first]
      omega
    exact Or.inl eq
  · rw [ite_eq_right first]
    right
    unfold allocationEnd
    omega

theorem chainDemand_target {loc : SourceSites} {i : ℕ} (bound : i < loc.copyCount) :
    AllocatedTo loc ((chainDemand loc i).target / 2) := by
  right
  unfold allocationEnd
  change loc.firstCopy ≤ (2 * (loc.firstCopy + i)) / 2 ∧ (2 * (loc.firstCopy + i)) / 2 < _
  omega

theorem chainDemand_forward {loc : SourceSites} (rootFirst : loc.root < loc.firstCopy) (i : ℕ) :
    (chainDemand loc i).source / 2 < (chainDemand loc i).target / 2 := by
  unfold chainDemand
  dsimp only
  split <;> omega

theorem chainDemand_source_inj {loc : SourceSites} {i j : ℕ} (rootFirst : loc.root < loc.firstCopy)
    (eq : (chainDemand loc i).source = (chainDemand loc j).source) : i = j := by
  unfold chainDemand at eq
  dsimp only at eq
  by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp [a, b] at eq <;> omega

theorem chainDemand_target_inj {loc : SourceSites} {i j : ℕ}
    (eq : (chainDemand loc i).target = (chainDemand loc j).target) : i = j := by
  unfold chainDemand at eq
  dsimp only at eq
  omega

theorem dataSlot_allocated (loc : SourceSites) (ordinal : ℕ) : AllocatedTo loc (loc.slotForDemand ordinal / 2) := by
  unfold SourceSites.slotForDemand
  split
  · left
    omega
  · rename_i notFirst
    split
    · rename_i early
      right
      unfold allocationEnd
      omega
    · split
      · left
        omega
      · rename_i nonempty
        right
        unfold allocationEnd
        omega

private theorem dataSlot_cases {loc : SourceSites} {i : ℕ} (range : i ≤ loc.copyCount + 1) :
    (i = 0 ∧ loc.slotForDemand i = 2 * loc.root) ∨
    (0 < i ∧ i ≤ loc.copyCount ∧ loc.slotForDemand i = 2 * (loc.firstCopy + (i - 1))) ∨
    (i = loc.copyCount + 1 ∧ loc.copyCount = 0 ∧ loc.slotForDemand i = 2 * loc.root + 1) ∨
    (i = loc.copyCount + 1 ∧ 0 < loc.copyCount ∧ loc.slotForDemand i = 2 * (loc.firstCopy + (loc.copyCount - 1)) + 1) := by
  by_cases first : i = 0
  · exact Or.inl ⟨first, by simp [SourceSites.slotForDemand, first]⟩
  by_cases middle : i ≤ loc.copyCount
  · exact Or.inr (Or.inl ⟨by omega, middle, by simp [SourceSites.slotForDemand, first, middle]⟩)
  by_cases none : loc.copyCount = 0
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, none, by simp [SourceSites.slotForDemand, first, none]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by simp [SourceSites.slotForDemand, first, middle, none]⟩))

theorem dataSlot_injective {loc : SourceSites} {i j : ℕ} (rootFirst : loc.root < loc.firstCopy)
    (left : i ≤ loc.copyCount + 1) (right : j ≤ loc.copyCount + 1)
    (same : loc.slotForDemand i = loc.slotForDemand j) : i = j := by
  rcases dataSlot_cases left with ⟨a, eqA⟩ | ⟨a, b, eqA⟩ | ⟨a, b, eqA⟩ | ⟨a, b, eqA⟩ <;>
    rcases dataSlot_cases right with ⟨a', eqB⟩ | ⟨a', b', eqB⟩ | ⟨a', b', eqB⟩ | ⟨a', b', eqB⟩ <;>
    rw [eqA, eqB] at same <;> omega

theorem dataSlot_separate_chain {loc : SourceSites} {i j : ℕ} (rootFirst : loc.root < loc.firstCopy)
    (ordinal : i ≤ loc.copyCount + 1) (chain : j < loc.copyCount) :
    loc.slotForDemand i ≠ (chainDemand loc j).source := by
  intro same
  rcases dataSlot_cases ordinal with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, empty, _⟩ | ⟨_, _, eq⟩
  · rw [eq, chainDemand] at same
    dsimp only at same
    split at same <;> omega
  · rw [eq, chainDemand] at same
    dsimp only at same
    split at same <;> omega
  · omega
  · rw [eq, chainDemand] at same
    dsimp only at same
    split at same <;> omega

end Obfuscation.Routing

end
