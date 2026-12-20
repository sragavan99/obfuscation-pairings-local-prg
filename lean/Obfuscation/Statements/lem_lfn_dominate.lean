module

public import Obfuscation.Statements.Assumptions.asm_lfn

/-!
Provenance: new-here — `lem:lfn-dominate`.
Lean uses the same fixed description encoding and evaluator at both laws.
The source coefficient lies in the unit interval and is explicitly positive.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open scoped NNReal unitInterval

/-- `lem:lfn-dominate` assumes that Λ′ dominates λ₀Λ at each description, where 0 < λ₀ ≤ 1.
It transfers each witness Good unchanged, with mass λ₀µ and a new Bad law supported in Λ′.
Security under Λ with good mass µ at (t, ε) then gives security under Λ′ with good mass λ₀µ at
the same (t, ε) and noise rate.
For the sampler interpretation, take Λ′ to be its exact output law. -/
def lem_lfn_dominate : Prop :=
  ∀ {n m d : ℕ} (hn : 0 < n) (Λ Λ' : PMF (LocalDesc n m d))
    (eta mu lambda0 : unitInterval) (t : ℕ) (eps : ℝ≥0),
    0 < (lambda0 : ℝ) →
    (∀ F : LocalDesc n m d, (lambda0 : ℝ) * (Λ F).toReal ≤ (Λ' F).toReal) →
    (∀ G B : PMF (LocalDesc n m d), Λ = lfnMixture mu G B →
      ∃ B' : PMF (LocalDesc n m d),
        Λ' = lfnMixture (lambda0 * mu) G B' ∧ B'.support ⊆ Λ'.support) ∧
    (lfn_secure hn Λ eta mu t eps → lfn_secure hn Λ' eta (lambda0 * mu) t eps)

end Obfuscation.Statements

end
