module

public import Obfuscation.Defs.FE1.RoutedLayout
import Obfuscation.Lib.TrackD.Routing

/-!
Outside Lean: Mathlib's `pow_two` and Lean's `List.ofFn` and `List.take` equations.

The dummy fits the original grid at every positive cap. Positive output
arity uses the normalization and routing correctness proof for the
original circuit. The external bit word is the requested prefix.
-/

@[expose] public section

namespace Obfuscation.FE1

open Routing

theorem dummyNormalForm_wellFormed (n : ℕ) : (dummyNormalForm n).WellFormed := by
  simp [dummyNormalForm, NormalCircuit.WellFormed, NormalCircuit.wireCount, NormalCircuit.sourceCount]

theorem dummyNormalForm_siteDemand (n : ℕ) : (dummyNormalForm n).siteDemand = 3 := rfl

theorem dummyNormalForm_eval {n : ℕ} (x : def_bits n) :
    (dummyNormalForm n).eval x = fun _ => false := by
  funext i
  simp [dummyNormalForm, NormalCircuit.eval, NormalCircuit.values]

theorem truncateOutputs_toList {o : ℕ} (output : def_bits (routedArity o)) :
    List.ofFn (truncateOutputs (o := o) output) = (List.ofFn output).take o := by
  cases o with
  | zero => simp [truncateOutputs]
  | succ o =>
    change List.ofFn output = (List.ofFn output).take (o + 1)
    have fits : (List.ofFn output).length ≤ o + 1 := by
      rw [List.length_ofFn]
      exact le_rfl
    exact (List.take_of_length_le fits).symm

/-- Routing uses the original grid even when the circuit requests zero outputs. -/
theorem selectedLayout_correct {q n o τ : ℕ} (hq : 0 < q) (hτ : 0 < τ)
    (capacity : 16 * τ ≤ M q ^ 2) (f : BoundedCircuit τ n o) :
    ∃ layout, selectedLayout q f.val = some layout ∧
      (∀ x, layout.eval x = (routedNormalForm f.val).eval x) ∧
      (∀ x, truncateOutputs (o := o) (layout.eval x) = evalCircuit f.val x) := by
  cases o with
  | zero =>
    have enough : (dummyNormalForm n).siteDemand ≤ siteCount q := by
      rw [dummyNormalForm_siteDemand, siteCount_eq, ← pow_two]
      omega
    obtain ⟨_, _, route⟩ := lem_routing_B
    obtain ⟨_, compiled, run, verified, _⟩ :=
      route q n 1 (dummyNormalForm n) hq (by decide) (dummyNormalForm_wellFormed n) enough
    refine ⟨compiled.selected, ?_, fun x => (verified.equivalents x).1, ?_⟩
    · exact congrArg (Option.map Compilation.selected) run
    · intro x
      funext i
      exact i.elim0
  | succ o =>
    obtain ⟨_, compiled, run, verified, eval⟩ :=
      compile_normalize_correct f.val hq (Nat.succ_pos o) hτ f.property capacity
    refine ⟨compiled.selected, ?_, fun x => (verified.equivalents x).1, fun x => (eval x).1⟩
    exact congrArg (Option.map Compilation.selected) run

end Obfuscation.FE1

end
