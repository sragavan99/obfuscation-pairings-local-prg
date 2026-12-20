module

public import Obfuscation.Defs.Bilinear.Forest

/-!
Provenance: new-here — `lem:forest-count` and `lem:layer`.

The paper states the intermediate growth coefficient before absorbing the
matching exponent into the crossing exponent. Lean counts
actual nodes with multiplicity by their root and path. The budget bound has a
nonnegative multiplier W₀ and uses the maps of each node's root.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- The round-by-round inequalities and their iterated form. -/
def ForestCountBound {k M m roots n : ℕ} (s : Schedule k) (hk : 0 < k)
    (F : List (ForestNode s M m roots n)) (W₀ : ℝ) : Prop :=
  (∀ ν : Step k,
    let S := (roundCellCount F ν.round : ℝ)
    let next := (roundCellCount F ν.next : ℝ)
    let nextBound :=
      ((1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar ν +
        W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rho ν) * S
    next ≤ nextBound ∧
    nextBound ≤ (1 + (2 : ℝ) ^ (1 / 64 : ℝ) + W₀ * (n : ℝ) ^ 2) *
      (M : ℝ) ^ s.rhoBar ν * S) ∧
  ∀ ν : Fin k,
    (roundCellCount F ν : ℝ) ≤
      (1 + (2 : ℝ) ^ (1 / 64 : ℝ) + W₀ * (n : ℝ) ^ 2) ^ ν.val *
        (M : ℝ) ^ s.rhoBarBefore ν * (roundCellCount F (firstRound hk) : ℝ)

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Bilinear

/-- `lem:forest-count` bounds growth for every schedule admitting a descent forest. -/
def lem_forest_count : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (δ : Setup k M m α) (s : Schedule k) (hA : s.Admissible)
    (roots n : ℕ) (a : Fin roots → Addresses k M m), 0 < n →
  ∀ (W : ForestRule k M) (weights : ForestWeights s a W n)
    (X : Fin roots → Arrays k M m), (∀ i, BitArrays (X i)) →
  ∀ W₀ : ℝ, 0 ≤ W₀ →
    let F := descentForest s a W weights δ.rounds_pos δ.rows_pos hA X
    (∀ ν : Step k, ∀ node ∈ F, node.round = ν.round →
      (invocationCount s (a node.address.root) W ν node.state.shape : ℝ) ≤ W₀ * (s.r M ν : ℝ)) →
    ForestCountBound s δ.rounds_pos F W₀

end Obfuscation.Statements

end
