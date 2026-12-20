module

public import Obfuscation.Defs.Bilinear.PartitionEncoding

/-!
Provenance: new-here — `lem:matching-partition`, adapted from [AMS12] §2.2.

The finite family is the canonical partition of `def:partition`. Clause (P2)
gives the explicit crossed distance. The last bound in (P3) uses r − 1, and
(P5) counts the crossed cells. (P4) uses one
cslib polynomial-time machine on unary sides and caps and gives resource
bounds polynomial in B even for arbitrarily large caps.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear
open scoped BigOperators

/-- `lem:matching-partition` gives (P1)–(P5) for the partition of a power-of-two grid. -/
def lem_matching_partition : Prop :=
  (∀ B s r : ℕ, B = 2 ^ s → 0 < r →
    let P := partition B r
    (∀ c : GridCell B,
      (c ∈ P.exceptional ∧ ∀ C ∈ P.matchings, c ∉ C) ∨
      (c ∉ P.exceptional ∧ ∃! C : ↥P.matchings, c ∈ C.val)) ∧
    (∀ c d : GridCell B, c ∉ P.exceptional → d ∉ P.exceptional →
      partitionClass c = partitionClass d → c.1 = d.1 ∨ c.2 = d.2 → c = d) ∧
    (∀ C ∈ P.matchings, IsMatching C ∧ C.card ≤ r) ∧
    (∀ C ∈ P.matchings, ∀ c ∈ C, ∀ d ∈ C, c ≠ d →
      gridDistance s (d.1, c.2) = gridDistance s (c.1, d.2) ∧
      4 * gridDistance s (d.1, c.2) ≤ 3 * gridDistance s c ∧
      16 * gridDistance s c ≤ 9 * s ∧
      (d.1, c.2) ∈ P.exceptional ∧ (c.1, d.2) ∈ P.exceptional) ∧
    ((P.exceptional.card : ℝ) ≤ 2 * (B : ℝ) ^ ((2 : ℝ) - 1 / 128)) ∧
    ((P.matchings.card : ℝ) ≤ (B : ℝ) ^ ((2 : ℝ) - 7 / 128) + (B : ℝ) ^ (2 : ℕ) / r) ∧
    (∑ C ∈ P.matchings, C.card * (C.card - 1)) ≤ (r - 1) * B ^ 2 ∧
    P.crossPairs ⊆ P.exceptional ∧
    (∀ c ∈ P.crossPairs, 64 * gridDistance s c ≤ 27 * s) ∧
    (P.crossPairs.card : ℝ) ≤ (B : ℝ) ^ ((2 : ℝ) - 1 / 64)) ∧
  PartitionPolynomialTime

end Obfuscation.Statements

end
