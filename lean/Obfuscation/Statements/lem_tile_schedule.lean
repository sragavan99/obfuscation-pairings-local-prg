module

public import Obfuscation.Defs.Bilinear.TileSchedule

/-!
Provenance: new-here — `lem:tile-schedule` and `cor:tile`.

All rounds carry the geometric ρ sequence. Only nonfinal rounds use a matching
cap. The paper uses the width, exponent and saving facts for the warm-up.
The hypotheses include α = 1 for the α-free machine of `cor:tile`. The proof's
bound β₁ = α/16 ≤ 1 holds at this endpoint.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear
open scoped BigOperators

/-- `lem:tile-schedule` records the five bounds on the warm-up exponents and widths. -/
def lem_tile_schedule : Prop :=
  ∀ (k M m : ℕ) (α : ℝ) (hk : 0 < k) (hα : 0 < α),
    0 < M → 0 < m → α ≤ 1 → (m : ℝ) ≤ (M : ℝ) ^ (1 - α) →
    let s := tileSchedule hk hα
    ((∑ ν : Fin k, s.beta ν) < α / 4 ∧
      (∀ ν : Fin k, (s.pi M ν : ℝ) ≤ (M : ℝ) ^ (α / 4)) ∧
      3 * α / 4 < α - s.betaBefore (lastRound hk)) ∧
    (s.Admissible ∧
      ∀ ν : Step k,
        s.B M ν.next ∣ s.B M ν.round ∧
        (s.B M ν.next : ℝ) ≤ 2 * (s.B M ν.round : ℝ) ^ (1 / 128 : ℝ)) ∧
    (∀ ν : Fin k,
      tileRhoBefore hk α ν =
        (tileRho hk α ν - tileRho hk α (firstRound hk)) / 3) ∧
    ((∀ ν : Fin k, tileRho hk α ν ≤ s.beta ν / 1024) ∧
      ∀ ν : Step k,
        (s.B M ν.round : ℝ) ^ (-(1 / 128) : ℝ) ≤ 1 / (s.r M ν : ℝ) ∧
        (s.B M ν.round : ℝ) ^ (-(7 / 128) : ℝ) ≤ 1 / (s.r M ν : ℝ)) ∧
    s.gamma = tileSaving k α

end Obfuscation.Statements

end
