module

public import Obfuscation.Defs.Bilinear.Schedule

/-!
Provenance: new-here — `def:schedule-general`, `def:schedule` and `lem:layer`.

The hypotheses of the section are in Setup. The exponents are nonnegative
and γ is positive by the Schedule type. Indices start at zero.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear
open scoped BigOperators

/-- `def:schedule-general` fixes the rounded widths, the prefix sums and the schedule conditions. -/
def def_schedule_general : Prop :=
  ∀ (k M m : ℕ) (α : ℝ) (h : Setup k M m α) (s : Schedule k),
    (∀ ν : Fin k,
      s.B M ν = 2 ^ ⌊s.beta ν * Real.logb 2 M⌋₊ ∧
      s.pi M ν = ∏ u ∈ Finset.univ.filter (fun u : Fin k => u < ν), s.B M u) ∧
    (∀ ν : Step k,
      s.r M ν = 2 ^ ⌊s.rho ν * Real.logb 2 M⌋₊ ∧
      s.rhoBar ν = max (s.rho ν) (s.beta ν.next - s.beta ν.round / 64)) ∧
    (∀ ν : Fin k,
      s.betaBefore ν = ∑ u ∈ Finset.univ.filter (fun u : Fin k => u < ν), s.beta u) ∧
    (∀ ν : Fin k,
      s.rhoBarBefore ν = ∑ u ∈ Finset.univ.filter (fun u : Step k => u.round < ν), s.rhoBar u) ∧
    (∀ ν : Fin k, s.gammaAt ν = s.gamma + s.rhoBarBefore ν) ∧
    (s.Admissible ↔
      s.beta (firstRound h.rounds_pos) ≤ 1 ∧
        ∀ ν : Step k, s.beta ν.next ≤ s.beta ν.round ∧ s.rho ν ≤ 1) ∧
    (s.Populated M m h.rounds_pos ↔ (k : ℝ) * m * s.pi M (lastRound h.rounds_pos) ≤ (M : ℝ) / 2) ∧
    (s.ChargeBound α h.rounds_pos ↔
      (∀ ν : Step k,
        s.gammaAt ν.round ≤ α - s.betaBefore ν.next ∧
        s.gammaAt ν.round ≤ s.beta ν.round / 128 ∧
        s.gammaAt ν.round ≤ 7 * s.beta ν.round / 128 - s.rho ν / 2 ∧
        s.gammaAt ν.round ≤ s.rho ν / 2) ∧
      s.gammaAt (lastRound h.rounds_pos) ≤ α - s.betaBefore (lastRound h.rounds_pos) ∧
      s.gammaAt (lastRound h.rounds_pos) ≤ s.beta (lastRound h.rounds_pos))

end Obfuscation.Statements

end
