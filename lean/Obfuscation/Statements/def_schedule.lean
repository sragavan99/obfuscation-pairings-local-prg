module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule

/-!
Provenance: new-here — `def:schedule` and `def:params`.

This is the construction's schedule of `def:schedule`, built from the descent
weights. Its two recurrences agree with `def:schedule`, which takes the α and k
of `def:params` in the construction. At those parameters γ = 4δ, where δ is the
succinctness saving. The inequalities and the threshold treatment are not part
of this definition; the paper places them in `lem:schedule` and `lem:direct-test`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear
open scoped BigOperators

/-- `def:schedule` specifies the recurrence, exponents and the direct test. -/
def def_schedule : Prop :=
  (∀ (k M : ℕ) (α : ℝ) (hk : 0 < k) (hα : 0 < α), α < 1 →
    let s := constructionSchedule hk hα
    let u := @constructionWeight k
    u (lastRound hk) = 3 ^ (k - 1) ∧
    (∀ ν : Step k, u ν.round = max (128 * 3 ^ ν.val) (64 * (u ν.next - 2 * 3 ^ ν.val))) ∧
    constructionWeightTotal k = ∑ ν : Fin k, u ν ∧
    s.gamma = α / constructionWeightTotal k ∧
    (∀ ν : Fin k, s.beta ν = s.gamma * u ν) ∧
    (∀ ν : Step k, s.rho ν = 2 * s.gamma * (3 : ℝ) ^ ν.val) ∧
    (Direct M hk hα ↔ (1 : ℝ) / 2 <
      k * (M : ℝ) ^ (-(α - s.betaBefore (lastRound hk))))) ∧
  (∀ G : SPRG.Family, ∀ hk : 0 < Theorem.depthCount G,
    let α : ℝ := 1 / ((Theorem.stretchDenominator G : ℝ) + 1)
    ∀ hα : 0 < α, (constructionSchedule hk hα).gamma = 4 * Theorem.succinctnessSaving G)

end Obfuscation.Statements

end
