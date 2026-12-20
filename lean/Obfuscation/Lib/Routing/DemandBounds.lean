module

public import Obfuscation.Defs.Routing.Normalize

/-!
Outside Lean: Lean's `List.foldl_cons`, `List.flatMap_cons`,
`Array.toList_setIfInBounds` and `Array.size_push`, and
`CslibFrontier.Computability.Circuit.Encoding.Basic` (`Circuit.length_code_fst`).

The demand count charges at most one demand per read and at most two reads per
normal-form gate. The input and gate scans each append at most once per item.
-/

@[expose] public section

namespace Obfuscation.Routing

private theorem foldl_measure_le {α β : Type} (measure : β → ℕ) (step : β → α → β)
    (step_le : ∀ state x, measure (step state x) ≤ measure state + 1)
    (items : List α) (init : β) :
    measure (items.foldl step init) ≤ measure init + items.length := by
  induction items generalizing init with
  | nil => simp
  | cons x items ih =>
    have suffix := ih (step init x)
    have first := step_le init x
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem increment_list_sum (counts : List ℕ) (i : ℕ) :
    (counts.set i (counts.getD i 0 + 1)).sum ≤ counts.sum + 1 := by
  induction counts generalizing i with
  | nil => simp
  | cons count counts ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getD_cons_zero, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set_cons_succ, List.getD_cons_succ, List.sum_cons]
      have bound := ih i
      omega

private theorem increment_array_sum (counts : Array ℕ) (i : ℕ) :
    (counts.setIfInBounds i (counts.getD i 0 + 1)).toList.sum ≤ counts.toList.sum + 1 := by
  rw [Array.toList_setIfInBounds]
  have read : counts.toList.getD i 0 = counts.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    by_cases hi : i < counts.size <;> simp [Array.getD, hi]
  rw [← read]
  exact increment_list_sum counts.toList i

private theorem sum_excess_le (counts : List ℕ) :
    (counts.map fun d => d - 2).sum ≤ counts.sum := by
  induction counts with
  | nil => rfl
  | cons count counts ih =>
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (Nat.sub_le count 2) ih

private theorem readCount_le (gates : List NormalGate) :
    (gates.flatMap NormalGate.arguments).length ≤ 2 * gates.length := by
  induction gates with
  | nil => simp
  | cons gate gates ih =>
    have arity : gate.arguments.length ≤ 2 := by cases gate <;> simp [NormalGate.arguments]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem NormalCircuit.siteDemand_le {N o : ℕ} (C : NormalCircuit N o) :
    C.siteDemand ≤ C.inputs.size + 2 + 3 * C.gates.size + 2 * o := by
  have hreads : C.reads.length ≤ 2 * C.gates.size + o := by
    simpa only [NormalCircuit.reads, List.length_append, Array.length_toList, List.length_ofFn] using
      Nat.add_le_add_right (readCount_le C.gates.toList) o
  have hsum : C.demands.toList.sum ≤ C.reads.length := by
    simpa only [NormalCircuit.demands, Array.toList_replicate, List.sum_replicate, nsmul_zero,
      Nat.zero_add] using
      foldl_measure_le (fun counts : Array ℕ => counts.toList.sum) _ increment_array_sum
        C.reads (Array.replicate C.wireCount 0)
  have excess := sum_excess_le C.demands.toList
  unfold NormalCircuit.siteDemand NormalCircuit.wireCount NormalCircuit.sourceCount
  omega

/-- Each step appends at most one source or gate. -/
theorem normalized_counts {N o : ℕ} (C : def_circuit N o) :
    (normalize C).inputs.size ≤ N ∧ (normalize C).gates.size ≤ C.size := by
  rw [← Cslib.Circuits.Circuit.length_code_fst]
  unfold normalize
  dsimp only
  constructor
  · refine (foldl_measure_le (fun state : Array (Fin N) × Array ℕ => state.1.size) _ ?_
      (List.finRange N) _).trans (by simp)
    rintro ⟨inputs, wireMap⟩ i
    unfold recordInput
    dsimp only
    split <;> simp
  · refine (foldl_measure_le (fun state : Array ℕ × Array NormalGate × ℕ => state.2.1.size) _ ?_
      C.code.1 _).trans (by simp)
    rintro ⟨wireMap, gates, oldWire⟩ ⟨op, args⟩
    cases op <;> simp [recordGate]

theorem cap_demand {N o τ : ℕ} (C : def_circuit N o) (bound : circuitSize C ≤ τ) :
    (normalize C).siteDemand ≤ 9 * τ + 2 := by
  have ⟨inputs, gates⟩ := normalized_counts C
  have ports := (ports_le_circuitSize C).trans bound
  have gateSize := (gateCount_le_circuitSize C).trans bound
  have size := (normalize C).siteDemand_le
  omega

end Obfuscation.Routing

end
