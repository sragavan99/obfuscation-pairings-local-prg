module

public import Obfuscation.Proofs.conv_ttc_normalize
public import Obfuscation.Proofs.lem_routing

/-!
Outside Lean: `Mathlib.Algebra.Group.Monoid` (`pow_two`).

The normalization guarantee composes with the routing layout and fit clauses.
-/

public section

namespace Obfuscation

open Routing

/-- At the routing dimension bound, both compiled layouts evaluate the original project circuit. -/
theorem compile_normalize_correct {q N o τ : ℕ} (C : def_circuit N o)
    (hq : 0 < q) (ho : 0 < o) (hτ : 0 < τ) (cap : circuitSize C ≤ τ)
    (grid : 16 * τ ≤ M q ^ 2) :
    ∃ (fits : o ≤ siteCount q) (compiled : Compilation q N o),
      compile q (normalize C) = some compiled ∧ CompilationMatches (normalize C) fits compiled ∧
        ∀ x, compiled.selected.eval x = evalCircuit C x ∧ compiled.complete.eval x = evalCircuit C x := by
  obtain ⟨formed, _, _, _, evaluation, _⟩ := conv_ttc_normalize N o τ C ho cap
  have demand := lem_routing_C.2 q τ N o C hq ho hτ cap
  have capacity : (normalize C).siteDemand ≤ siteCount q := by
    rw [siteCount_eq, ← pow_two]
    exact demand.1.trans (demand.2 grid)
  obtain ⟨_, _, compiler⟩ := lem_routing_B
  obtain ⟨fits, compiled, run, verified, _⟩ := compiler q N o (normalize C) hq ho formed capacity
  exact ⟨fits, compiled, run, verified, fun x =>
    ⟨(verified.equivalents x).1.trans (evaluation x), (verified.equivalents x).2.trans (evaluation x)⟩⟩

end Obfuscation

end
