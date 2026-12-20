module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule

/-!
Provenance: new-here — `lem:schedule` and `def:schedule`.

The five clauses follow the paper's ordering. When the direct test fails,
(R) uses the setup's density bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear
open scoped BigOperators

/-- `lem:schedule` gives the five properties of the construction's schedule. -/
def lem_schedule : Prop :=
  ∀ (k M m : ℕ) (α : ℝ) (h : Setup k M m α),
    let s := constructionSchedule h.rounds_pos h.alpha_pos
    let u := @constructionWeight k
    let final := lastRound h.rounds_pos
    (∀ ν : Step k,
      3 ^ (ν.val + 1) ≤ u ν.next ∧
      128 * 3 ^ ν.val ≤ u ν.round ∧
      (64 / 3 : ℝ) * u ν.next ≤ (u ν.round : ℝ) ∧
      s.beta ν.next < s.beta ν.round ∧
      s.rho ν ≤ s.beta ν.round / 64 ∧
      s.B M ν.next ∣ s.B M ν.round) ∧
    ((∑ ν : Fin k, s.beta ν) = α ∧
      (∀ ν : Step k, s.beta ν.next ≤ α - s.betaBefore ν.next ∧
        (3 : ℝ) ^ (ν.val + 1) * s.gamma ≤ s.beta ν.next) ∧
      α - s.betaBefore final = s.beta final ∧ s.beta final = (3 : ℝ) ^ (k - 1) * s.gamma) ∧
    (s.Admissible ∧ (∀ ν : Step k, s.rhoBar ν = s.rho ν) ∧
      (∀ ν : Fin k, s.rhoBarBefore ν = s.gamma * ((3 : ℝ) ^ ν.val - 1) ∧
        s.gammaAt ν = (3 : ℝ) ^ ν.val * s.gamma)) ∧
    (s.ChargeBound α h.rounds_pos ∧
      (∀ ν : Step k,
        s.gammaAt ν.round = s.rho ν / 2 ∧
        s.gammaAt ν.round ≤ s.beta ν.round / 128 ∧
        6 * s.gammaAt ν.round ≤ 7 * s.beta ν.round / 128 - s.rho ν / 2 ∧
        3 * s.gammaAt ν.round ≤ α - s.betaBefore ν.next) ∧
      s.gammaAt final = s.beta final ∧ s.beta final = α - s.betaBefore final) ∧
    let recursive := ¬ Direct M h.rounds_pos h.alpha_pos
    (recursive ↔ (2 : ℝ) * k ≤ (M : ℝ) ^ ((3 : ℝ) ^ (k - 1) * s.gamma)) ∧
    (recursive → s.Populated M m h.rounds_pos)

end Obfuscation.Statements

end
