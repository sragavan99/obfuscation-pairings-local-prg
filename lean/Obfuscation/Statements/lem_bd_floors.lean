module

public import Obfuscation.Defs.Bilinear.Schedule

/-!
Provenance: standard — `lem:bd-floors`, `def:schedule` and `lem:layer`.

Grid widths are bounded in all rounds and matching caps only before the last.
Part (d) states the paper's endpoint using the crossing exponent.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear

/-- `lem:bd-floors` gives the floor, divisibility, prefix and crossing bounds. -/
def lem_bd_floors : Prop :=
  ∀ (k M : ℕ) (hk : 0 < k), 0 < M → ∀ s : Schedule k,
    (∀ ν : Fin k, (M : ℝ) ^ s.beta ν / 2 < s.B M ν ∧
      (s.B M ν : ℝ) ≤ (M : ℝ) ^ s.beta ν) ∧
    (∀ ν : Step k, (M : ℝ) ^ s.rho ν / 2 < s.r M ν ∧
      (s.r M ν : ℝ) ≤ (M : ℝ) ^ s.rho ν) ∧
    (s.Admissible →
      (∀ ν : Step k, s.B M ν.next ∣ s.B M ν.round) ∧
      s.B M (firstRound hk) ≤ M ∧ (∀ ν : Step k, s.r M ν ≤ M)) ∧
    (∀ ν : Step k, s.pi M ν.next = s.pi M ν.round * s.B M ν.round) ∧
    Monotone (s.pi M) ∧
    (∀ ν : Fin k, (s.pi M ν : ℝ) ≤ (M : ℝ) ^ s.betaBefore ν) ∧
    (∀ ν : Step k,
      (s.B M ν.next : ℝ) * (s.B M ν.round : ℝ) ^ (-(1 / 64 : ℝ)) <
        (2 : ℝ) ^ (1 / 64 : ℝ) * (M : ℝ) ^ s.rhoBar ν)

end Obfuscation.Statements

end
