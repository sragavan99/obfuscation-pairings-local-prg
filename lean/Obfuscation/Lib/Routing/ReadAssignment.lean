module

public import Obfuscation.Lib.Routing.SourceSlots

/-!
Outside Lean: `Mathlib.Logic.Function.Basic` (`Function.update_self`,
`Function.update_of_ne`), `Mathlib.Data.List.Nodup` (`List.inj_on_of_nodup_map`),
and Lean's `List.count_cons`, `Array.getElem?_setIfInBounds` and `Array.toList_push`.

An indexed read records the number of earlier reads of its source wire.
The frozen demand assignment emits one wire in that order, assigning the
slot given by this per-source count and preserving the target slot.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (DemandAssignment SourceSites WireDemand)

structure IndexedRead where
  source : ℕ
  target : ℕ
  ordinal : ℕ

def IndexedRead.endpoints (read : IndexedRead) : ℕ × ℕ :=
  (read.source, read.target)

def IndexedRead.key (read : IndexedRead) : ℕ × ℕ :=
  (read.source, read.ordinal)

def indexedReads (seen : ℕ → ℕ) : List (ℕ × ℕ) → List IndexedRead
  | [] => []
  | (source, target) :: rest =>
    ⟨source, target, seen source⟩ :: indexedReads (Function.update seen source (seen source + 1)) rest

theorem indexedReads_endpoints (reads : List (ℕ × ℕ)) (seen : ℕ → ℕ) :
    (indexedReads seen reads).map IndexedRead.endpoints = reads := by
  induction reads generalizing seen with
  | nil => rfl
  | cons read rest ih =>
    cases read
    rw [indexedReads, List.map_cons, ih]
    rfl

theorem indexedReads_bounds {reads : List (ℕ × ℕ)} {seen : ℕ → ℕ} {read : IndexedRead}
    (mem : read ∈ indexedReads seen reads) :
    seen read.source ≤ read.ordinal ∧ read.ordinal < seen read.source + (reads.map Prod.fst).count read.source := by
  induction reads generalizing seen with
  | nil => simp [indexedReads] at mem
  | cons entry rest ih =>
    obtain ⟨source, target⟩ := entry
    rw [indexedReads, List.mem_cons] at mem
    rcases mem with rfl | later
    · simp
    · obtain ⟨lower, upper⟩ := ih later
      by_cases eq : read.source = source
      · rw [eq, Function.update_self] at lower upper
        simp only [List.map_cons, List.count_cons, eq, beq_self_eq_true, ↓reduceIte]
        omega
      · rw [Function.update_of_ne eq] at lower upper
        have ne : source ≠ read.source := Ne.symm eq
        simpa [List.count_cons, ne] using And.intro lower upper

theorem indexedReads_keys_nodup (reads : List (ℕ × ℕ)) (seen : ℕ → ℕ) :
    ((indexedReads seen reads).map IndexedRead.key).Nodup := by
  induction reads generalizing seen with
  | nil => simp [indexedReads]
  | cons entry rest ih =>
    obtain ⟨source, target⟩ := entry
    rw [indexedReads, List.map_cons]
    refine List.nodup_cons.2 ⟨?_, ih _⟩
    intro mem
    obtain ⟨read, later, eq⟩ := List.mem_map.1 mem
    have src : read.source = source := congrArg Prod.fst eq
    have ordinal : read.ordinal = seen source := congrArg Prod.snd eq
    have lower := (indexedReads_bounds later).1
    rw [src, Function.update_self, ordinal] at lower
    omega

def dataWire (locations : Array SourceSites) (read : IndexedRead) : WireDemand :=
  ⟨(locations.getD read.source ⟨0, 0, 0⟩).slotForDemand read.ordinal, read.target⟩

theorem assignReads_spec (locations : Array SourceSites) (reads : List (ℕ × ℕ)) (seen : ℕ → ℕ)
    (assignment : DemandAssignment) (valid : ∀ read ∈ reads, read.1 < locations.size)
    (size : assignment.usedSlots.size = locations.size)
    (counts : ∀ s < locations.size, assignment.usedSlots[s]? = some (seen s)) :
    ∃ assigned, reads.foldlM (fun state (source, target) => state.add locations source target) assignment = some assigned ∧
      assigned.wires.toList = assignment.wires.toList ++ (indexedReads seen reads).map (dataWire locations) := by
  induction reads generalizing assignment seen with
  | nil => exact ⟨assignment, rfl, by simp [indexedReads]⟩
  | cons entry rest ih =>
    obtain ⟨source, target⟩ := entry
    have bound : source < locations.size := valid _ List.mem_cons_self
    let wire := dataWire locations ⟨source, target, seen source⟩
    let next := DemandAssignment.mk (assignment.usedSlots.setIfInBounds source (seen source + 1))
      (assignment.wires.push wire)
    have step : assignment.add locations source target = some next := by
      simp [DemandAssignment.add, Array.getElem?_eq_getElem bound, counts _ bound, next, wire, dataWire,
        Array.getD_eq_getD_getElem?]
    have nextSize : next.usedSlots.size = locations.size := (Array.size_setIfInBounds ..).trans size
    have nextCounts (s : ℕ) (hs : s < locations.size) :
        next.usedSlots[s]? = some (Function.update seen source (seen source + 1) s) := by
      change (assignment.usedSlots.setIfInBounds source (seen source + 1))[s]? = _
      by_cases eq : s = source
      · subst s
        simp [size, bound]
      · simp [eq, Ne.symm eq, counts _ hs]
    obtain ⟨assigned, folded, wires⟩ := ih _ next (fun a ha => valid a (List.mem_cons_of_mem _ ha)) nextSize nextCounts
    refine ⟨assigned, ?_, ?_⟩
    · rw [List.foldlM_cons]
      change (assignment.add locations source target >>= _) = _
      rw [step]
      exact folded
    · rw [wires, indexedReads, List.map_cons]
      change (assignment.wires.push wire).toList ++ _ = _
      rw [Array.toList_push, List.append_assoc]
      rfl

end Obfuscation.Routing

end
