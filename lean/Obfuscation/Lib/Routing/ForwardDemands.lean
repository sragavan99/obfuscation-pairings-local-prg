module

public import Obfuscation.Defs.Routing.Compiler
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Basic

/-!
Outside Lean: Lean's `Array.foldlM_toList`,
`Array.getElem?_setIfInBounds`, `List.nodup_append` and `List.Subperm.length_le`,
and `Mathlib.Data.List.Perm.Subperm` (`List.Nodup.subperm`).

The compiler's occurrence scan accepts exactly the forward partial matchings
of the two slots at each site. Its flags encode previously visited slots.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

structure ForwardDemands (sites : ℕ) (demands : List WireDemand) : Prop where
  forward : ∀ wire ∈ demands, wire.source / 2 < wire.target / 2 ∧ wire.target < 2 * sites
  sourceUnique : (demands.map WireDemand.source).Nodup
  targetUnique : (demands.map WireDemand.target).Nodup

theorem forwardSource_lt {n : ℕ} {wire : WireDemand}
    (forward : wire.source / 2 < wire.target / 2) (target : wire.target < 2 * n) :
    wire.source < 2 * n := by omega

private def Marked (limit : ℕ) (seen : List ℕ) (flags : Array Bool) : Prop :=
  flags.size = limit ∧ ∀ k < limit, flags.getD k true = true ↔ k ∈ seen

private theorem markedEmpty (limit : ℕ) : Marked limit [] (Array.replicate limit false) := by
  refine ⟨by simp, ?_⟩
  intro k hk
  simp [Array.getD_eq_getD_getElem?, hk]

private theorem marked_push {limit : ℕ} {seen : List ℕ} {flags : Array Bool}
    (marked : Marked limit seen flags) (k : ℕ) (hk : k < limit) :
    Marked limit (k :: seen) (flags.setIfInBounds k true) := by
  refine ⟨by simpa using marked.1, ?_⟩
  intro i hi
  by_cases same : i = k
  · subst i
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt (marked.1 ▸ hk)]
  · rw [List.mem_cons, or_iff_right same, ← marked.2 i hi]
    simp [Array.getD_eq_getD_getElem?, Ne.symm same]

private theorem marked_unused {limit : ℕ} {seen : List ℕ} {flags : Array Bool}
    (marked : Marked limit seen flags) {k : ℕ} (hk : k < limit) :
    flags.getD k true = false ↔ k ∉ seen := by
  rw [← marked.2 k hk]
  cases flags.getD k true <;> decide

private theorem mark_check {n : ℕ} (wire : WireDemand) {left right : Array Bool} {fromSeen toSeen : List ℕ}
    (fromMarked : Marked (2 * n) fromSeen left) (toMarked : Marked (2 * n) toSeen right) :
    (wire.target ≥ 2 * n || wire.source / 2 ≥ wire.target / 2 ||
        left.getD wire.source true || right.getD wire.target true) = false ↔
      (wire.source / 2 < wire.target / 2 ∧ wire.target < 2 * n) ∧
        wire.source ∉ fromSeen ∧ wire.target ∉ toSeen := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  constructor
  · rintro ⟨⟨⟨target, forward⟩, sourceUnused⟩, targetUnused⟩
    exact ⟨⟨forward, target⟩,
      (marked_unused fromMarked (forwardSource_lt forward target)).1 sourceUnused,
      (marked_unused toMarked target).1 targetUnused⟩
  · rintro ⟨⟨forward, target⟩, sourceUnused, targetUnused⟩
    exact ⟨⟨⟨target, forward⟩, (marked_unused fromMarked (forwardSource_lt forward target)).2 sourceUnused⟩,
      (marked_unused toMarked target).2 targetUnused⟩

private theorem forward_fold_iff (n : ℕ) (wires : List WireDemand)
    (left right : Array Bool) (fromSeen toSeen : List ℕ)
    (fromMarked : Marked (2 * n) fromSeen left) (toMarked : Marked (2 * n) toSeen right) :
    (wires.foldlM (markForwardDemand n) (left, right)).isSome = true ↔
      ForwardDemands n wires ∧ ∀ w ∈ wires, w.source ∉ fromSeen ∧ w.target ∉ toSeen := by
  induction wires generalizing left right fromSeen toSeen with
  | nil =>
    simp
    exact ⟨by simp, by simp, by simp⟩
  | cons wire rest ih =>
    have check := mark_check wire fromMarked toMarked
    cases test : (wire.target ≥ 2 * n || wire.source / 2 ≥ wire.target / 2 ||
        left.getD wire.source true || right.getD wire.target true)
    · obtain ⟨⟨forward, targetLt⟩, sourceFresh, targetFresh⟩ := check.1 test
      have markedL := marked_push fromMarked wire.source (forwardSource_lt forward targetLt)
      have markedR := marked_push toMarked wire.target targetLt
      simp only [List.foldlM_cons, markForwardDemand, test, Bool.false_eq_true, ite_false]
      change (rest.foldlM (markForwardDemand n)
        (left.setIfInBounds wire.source true, right.setIfInBounds wire.target true)).isSome = true ↔ _
      rw [ih _ _ _ _ markedL markedR]
      constructor
      · rintro ⟨⟨hrest, srest, trest⟩, fresh⟩
        refine ⟨⟨?_, List.nodup_cons.2 ⟨?_, srest⟩, List.nodup_cons.2 ⟨?_, trest⟩⟩, ?_⟩
        · intro w mem
          rcases List.mem_cons.1 mem with rfl | hr
          · exact ⟨forward, targetLt⟩
          · exact hrest w hr
        · rintro hm
          obtain ⟨w, hw, eq⟩ := List.mem_map.1 hm
          exact (fresh w hw).1 (List.mem_cons.2 (Or.inl eq))
        · rintro hm
          obtain ⟨w, hw, eq⟩ := List.mem_map.1 hm
          exact (fresh w hw).2 (List.mem_cons.2 (Or.inl eq))
        · intro w mem
          rcases List.mem_cons.1 mem with rfl | hr
          · exact ⟨sourceFresh, targetFresh⟩
          · exact ⟨fun h => (fresh w hr).1 (List.mem_cons_of_mem _ h),
              fun h => (fresh w hr).2 (List.mem_cons_of_mem _ h)⟩
      · rintro ⟨⟨all, hs, ht⟩, fresh⟩
        have hs' := List.nodup_cons.1 hs
        have ht' := List.nodup_cons.1 ht
        refine ⟨⟨fun w hw => all w (List.mem_cons_of_mem _ hw), hs'.2, ht'.2⟩, ?_⟩
        intro w hw
        have seen := fresh w (List.mem_cons_of_mem _ hw)
        refine ⟨?_, ?_⟩
        · intro h
          rcases List.mem_cons.1 h with eq | hm
          · exact hs'.1 (List.mem_map.2 ⟨w, hw, eq⟩)
          · exact seen.1 hm
        · intro h
          rcases List.mem_cons.1 h with eq | hm
          · exact ht'.1 (List.mem_map.2 ⟨w, hw, eq⟩)
          · exact seen.2 hm
    · simp only [List.foldlM_cons, markForwardDemand, test, ite_true]
      change false = true ↔ _
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨valid, fresh⟩
      have noError := check.2 ⟨valid.forward wire List.mem_cons_self, fresh wire List.mem_cons_self⟩
      rw [test] at noError
      contradiction

theorem forwardMatching_iff {n : ℕ} (demands : Array WireDemand) :
    forwardMatching n demands = true ↔ ForwardDemands n demands.toList := by
  rw [forwardMatching, ← Array.foldlM_toList, forward_fold_iff _ _ _ _ [] [] (markedEmpty _) (markedEmpty _)]
  simp

theorem ForwardDemands.length_le {n : ℕ} {demands : List WireDemand}
    (valid : ForwardDemands n demands) : demands.length ≤ 2 * n := by
  have subset : demands.map WireDemand.target ⊆ List.range (2 * n) := by
    intro slot mem
    obtain ⟨wire, hw, rfl⟩ := List.mem_map.1 mem
    exact List.mem_range.2 (valid.forward wire hw).2
  simpa using (valid.targetUnique.subperm subset).length_le

end Obfuscation.Routing

end
