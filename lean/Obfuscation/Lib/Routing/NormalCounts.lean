module

public import Obfuscation.Defs.Routing.Normalize

/-!
Outside Lean: Lean's `Array.getElem?_setIfInBounds`, `List.count_cons`,
`List.mem_flatMap`, `List.mem_ofFn` and `List.mem_iff_getElem`.

The normalizer's array of occurrence counts includes every argument and
output slot. On the well-formed domain these slots refer to existing wires.
-/

@[expose] public section

namespace Obfuscation.Routing

private theorem countFold_size (reads : List ℕ) (counts : Array ℕ) :
    (reads.foldl (fun a w => a.setIfInBounds w (a.getD w 0 + 1)) counts).size = counts.size := by
  induction reads generalizing counts with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

private theorem countFold_read (reads : List ℕ) (counts : Array ℕ) (i : ℕ) (valid : i < counts.size) :
    (reads.foldl (fun a w => a.setIfInBounds w (a.getD w 0 + 1)) counts).getD i 0 =
      counts.getD i 0 + reads.count i := by
  induction reads generalizing counts with
  | nil => simp
  | cons w ws ih =>
    have valid' : i < (counts.setIfInBounds w (counts.getD w 0 + 1)).size := by simpa using valid
    rw [List.foldl_cons, ih _ valid', List.count_cons]
    by_cases h : w = i
    · subst w
      simp [Array.getD_eq_getD_getElem?, valid, Nat.add_right_comm, Nat.add_assoc]
    · have read : (counts.setIfInBounds w (counts.getD w 0 + 1)).getD i 0 = counts.getD i 0 := by
        simp [Array.getD_eq_getD_getElem?, h]
      rw [read]
      simp [h]

theorem NormalCircuit.demands_size {n o : ℕ} (C : NormalCircuit n o) : C.demands.size = C.wireCount := by
  rw [NormalCircuit.demands, countFold_size, Array.size_replicate]

theorem NormalCircuit.demands_read {n o : ℕ} (C : NormalCircuit n o) {i : ℕ} (bound : i < C.wireCount) :
    C.demands.getD i 0 = C.reads.count i := by
  rw [NormalCircuit.demands, countFold_read _ _ _ (by simpa using bound)]
  simp [Array.getD_eq_getD_getElem?, bound]

theorem NormalCircuit.WellFormed.read_bound {n o : ℕ} {C : NormalCircuit n o} (formed : C.WellFormed)
    {w : ℕ} (read : w ∈ C.reads) : w < C.wireCount := by
  rw [NormalCircuit.reads, List.mem_append] at read
  rcases read with arguments | outputs
  · obtain ⟨gate, mem, arg⟩ := List.mem_flatMap.1 arguments
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.1 mem
    have good : i < C.gates.size := by simpa using hi
    change C.gates[i]'good = gate at eq
    have smaller := formed.2.2.1 ⟨i, good⟩ w (eq ▸ arg)
    exact smaller.trans (Nat.add_lt_add_left good _)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 outputs
    exact formed.2.2.2 i

end Obfuscation.Routing

end
