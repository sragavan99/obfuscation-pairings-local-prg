module

public import Obfuscation.Defs.Bilinear.LayerCounts

/-!
Provenance: new-here — `lem:costs`, `lem:layer` and `lem:node-costs`.

The paper gives the two-term bound before simplifying the charge for
private sums. The charges use all remaining tables at a node, even though
its own expansion reads only the table for its round.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- The exact weighted private-sum estimate used in the nonfinal cost clauses. -/
def privateSumCostBound {k : ℕ} (s : Schedule k) (M : ℕ) (ν : Step k) (N : ℕ) : ℝ :=
  ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) * (M : ℝ) ^ (s.rho ν / 2 - 7 * s.beta ν.round / 128) +
    4 * (M : ℝ) ^ (-s.rho ν / 2)) * (N : ℝ)

/-- The constant, table and direct-entry costs of a nonfinal node. -/
def RoundStorageCostBound {k M m : ℕ} (s : Schedule k) (a : Addresses k M m)
    (ν : Step k) (shape : Shape M) : Prop :=
  let N := shape.cellCount (s.B M ν.round)
  let saving := (M : ℝ) ^ (-s.gammaAt ν.round) * (N : ℝ)
  2 < 4 * saving ∧
  (tableCount shape ν.round m (s.B M ν.round) : ℝ) ≤ 2 * (↑(k - ν.val) : ℝ) * saving ∧
  (leftoverCount s ν a shape : ℝ) ≤ 2 * saving ∧
  (exceptionalCount s ν a shape : ℝ) < (2 : ℝ) ^ (1 + 1 / 128 : ℝ) * saving

/-- The cost clauses of a nonfinal node, with D the private-sum multiplier. -/
def RoundCostBound {k M m : ℕ} (s : Schedule k) (a : Addresses k M m)
    (ν : Step k) (shape : Shape M) (D : ℝ) : Prop :=
  let N := shape.cellCount (s.B M ν.round)
  let saving := (M : ℝ) ^ (-s.gammaAt ν.round) * (N : ℝ)
  RoundStorageCostBound s a ν shape ∧
  D * (privateSumCount s ν a shape : ℝ) < privateSumCostBound s M ν N ∧
  privateSumCostBound s M ν N ≤ ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) + 4) * saving

/-- The last round stores constants, row multipliers and table entries. -/
def LastRoundCostBound {k M : ℕ} (s : Schedule k) (hk : 0 < k)
    (m : ℕ) (shape : Shape M) : Prop :=
  let ν := lastRound hk
  let B := s.B M ν
  let N := (shape.cellCount B : ℝ)
  let saving := (M : ℝ) ^ (-s.gammaAt ν) * N
  2 + N / (B : ℝ) < 6 * saving ∧
    (tableCount shape ν m B : ℝ) ≤ 2 * saving

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Bilinear

/-- `lem:costs` bounds the charges at a populated node under (A), (R) and (T). -/
def lem_costs : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (δ : Setup k M m α) (s : Schedule k)
    (a : Addresses k M m), s.Admissible → s.Populated M m δ.rounds_pos →
    s.ChargeBound α δ.rounds_pos →
    (∀ ν : Step k, ∀ S : State M m ν.round (s.B M ν.round),
      S.Reduced → S.Pop s → 0 < S.cellCount →
      ∀ D : ℝ, D ≤ 2 * (M : ℝ) ^ (s.rho ν / 2) → RoundCostBound s a ν S.shape D) ∧
    (∀ S : State M m (lastRound δ.rounds_pos) (s.B M (lastRound δ.rounds_pos)),
      S.Reduced → S.Pop s → 0 < S.cellCount → LastRoundCostBound s δ.rounds_pos m S.shape)

end Obfuscation.Statements

end
