module

public import Obfuscation.Defs.Routing.Normalize

/-!
Outside Lean: Lean's `Array.foldl_toList`, `Array.getElem_push_lt`,
`Array.getElem_push_eq` and `List.getElem_cons_succ`.

The normalized evaluator appends exactly one gate result at a time. A
function satisfying the source and gate equations agrees with the evaluator
on every existing wire, since every gate reads an earlier array entry.
-/

@[expose] public section

namespace Obfuscation.Routing

private theorem NormalGate.eval_agrees (g : NormalGate) (a b : ℕ → Bool)
    (same : ∀ w ∈ g.arguments, a w = b w) : g.eval a = g.eval b := by
  cases g with
  | unary w table => exact congrArg table (same w List.mem_cons_self)
  | binary u v table =>
    exact congrArg₂ table (same u List.mem_cons_self) (same v (List.mem_cons_of_mem _ List.mem_cons_self))

private def appendGateValue (word : Array Bool) (g : NormalGate) : Array Bool :=
  word.push (g.eval fun w => word.getD w false)

private theorem evaluateGateList (gates : List NormalGate) (initial : Array Bool) (value : ℕ → Bool)
    (sources : ∀ w < initial.size, initial.getD w false = value w)
    (forward : ∀ i : Fin gates.length, ∀ w ∈ gates[i.val].arguments, w < initial.size + i.val)
    (equations : ∀ i : Fin gates.length, value (initial.size + i.val) = gates[i.val].eval value) :
    let result := gates.foldl appendGateValue initial
    result.size = initial.size + gates.length ∧
      ∀ w < result.size, result.getD w false = value w := by
  induction gates generalizing initial with
  | nil => exact ⟨(Nat.add_zero _).symm, sources⟩
  | cons g gs ih =>
    let first : Fin (g :: gs).length := ⟨0, by simp⟩
    let next := appendGateValue initial g
    have size : next.size = initial.size + 1 := Array.size_push _
    have gate : g.eval (fun w => initial.getD w false) = value initial.size := by
      refine (g.eval_agrees _ value ?_).trans ?_
      · intro w mem
        exact sources w (by simpa [first] using forward first w mem)
      · simpa [first] using (equations first).symm
    have records (w : ℕ) (bound : w < next.size) : next.getD w false = value w := by
      have eq : (next[w]'bound) = value w := by
        by_cases early : w < initial.size
        · refine (Array.getElem_push_lt early).trans ?_
          simpa [Array.getD_eq_getD_getElem?, early] using sources w early
        · have last : w = initial.size := by omega
          subst w
          exact (Array.getElem_push_eq ..).trans gate
      simpa [Array.getD_eq_getD_getElem?, bound] using eq
    have nextForward (i : Fin gs.length) (w : ℕ) (mem : w ∈ gs[i.val].arguments) : w < next.size + i.val := by
      have step := forward i.succ w mem
      change w < initial.size + (i.val + 1) at step
      omega
    have nextEquation (i : Fin gs.length) : value (next.size + i.val) = gs[i.val].eval value := by
      have step := equations i.succ
      change value (initial.size + (i.val + 1)) = gs[i.val].eval value at step
      simpa only [size, Nat.add_assoc, Nat.add_comm 1] using step
    obtain ⟨length, agrees⟩ := ih next records nextForward nextEquation
    refine ⟨?_, agrees⟩
    change (gs.foldl appendGateValue next).size = initial.size + (g :: gs).length
    rw [length, size, List.length_cons]
    omega

theorem NormalCircuit.values_matches {n o : ℕ} (C : NormalCircuit n o) (formed : C.WellFormed)
    (x : def_bits n) (value : ℕ → Bool)
    (sources : ∀ w < C.sourceCount, ((C.inputs.map x) ++ #[false, true]).getD w false = value w)
    (equations : ∀ i : Fin C.gates.size, value (C.sourceCount + i.val) = C.gates[i].eval value) :
    ∀ w < C.wireCount, (C.values x).getD w false = value w := by
  let initial := (C.inputs.map x) ++ #[false, true]
  have initSize : initial.size = C.sourceCount := by simp [initial, NormalCircuit.sourceCount]
  have gateLength : C.gates.toList.length = C.gates.size := Array.length_toList
  have forward (i : Fin C.gates.toList.length) (w : ℕ) (mem : w ∈ C.gates.toList[i.val].arguments) :
      w < initial.size + i.val := by
    rw [initSize]
    exact formed.2.2.1 (i.cast gateLength) w (by simpa using mem)
  have gate (i : Fin C.gates.toList.length) :
      value (initial.size + i.val) = C.gates.toList[i.val].eval value := by
    rw [initSize, Array.getElem_toList]
    exact equations (i.cast gateLength)
  obtain ⟨size, same⟩ := evaluateGateList C.gates.toList initial value
    (fun w h => sources w (initSize ▸ h)) forward gate
  intro w bound
  rw [NormalCircuit.values, ← Array.foldl_toList]
  exact same w (by rwa [size, initSize, gateLength])

end Obfuscation.Routing

end
