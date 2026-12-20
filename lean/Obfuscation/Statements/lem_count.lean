module

public import Obfuscation.Defs.Bilinear.ConstructionInputs

/-!
Provenance: new-here — `lem:count` and `eq:bd-count`.

The bounds use the actual number of cells in each generation of the named
forest, including the padding of its nonempty children. The paper unfolds
the cumulative crossing exponent as γ(3^(ν−1)−1). The invocation count is
the same guarded rule used to build the forest, with the maps of the node's root
and the common payload length.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

def ConstructionCountBounds {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)
    (F : List c.Node) : Prop :=
  let s := c.schedule
  let S := roundCellCount F
  let A := listFactor c.encodingLength₁ c.encodingLength₂
  let F_M := (forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits : ℝ)
  (S (firstRound c.setup.rounds_pos) = c.rootCount * M ^ 2 ∧
    S (firstRound c.setup.rounds_pos) ≤ 2 * c.rootCount * M ^ 2) ∧
  (∀ ν : Step k,
    let scale := (M : ℝ) ^ (s.rho ν) * (S ν.round : ℝ)
    let oneStep := (1 + (2 : ℝ) ^ (1 / 64 : ℝ) + 16 * A * (c.pBits : ℝ) ^ 2) * scale
    (S ν.next : ℝ) ≤ oneStep ∧ oneStep ≤ F_M * scale) ∧
  (∀ ν : Fin k,
    (S ν : ℝ) ≤ 2 * c.rootCount * F_M ^ ν.val *
      (M : ℝ) ^ (2 + s.gamma * ((3 : ℝ) ^ ν.val - 1))) ∧
  (∀ node ∈ F, ∀ ν : Step k, node.round = ν.round →
    let a := c.rootAddresses node.address.root
    0 < privateSumCount s ν a node.state.shape →
    let r := s.r M ν
    let W := invocationCount s a c.invocationRule ν node.state.shape
    W = weightedInvocations c.encodingLength₁ c.encodingLength₂ r ∧ W ≤ 16 * A * r)

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `lem:count` gives the root total, one-step growth and accumulated cell bounds. -/
def lem_count : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α), ¬ c.direct →
    ∃ hA : c.schedule.Admissible,
      ∀ (X : c.RootArrays) (weights : c.Weights), c.BitRoots X →
        ConstructionCountBounds c (c.forest hA X weights)

end Obfuscation.Statements

end
