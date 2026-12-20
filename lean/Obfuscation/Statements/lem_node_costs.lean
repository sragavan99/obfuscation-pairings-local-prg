module

public import Obfuscation.Defs.Bilinear.ConstructionLists
public import Obfuscation.Statements.lem_costs

/-!
Provenance: new-here — `lem:node-costs`.

The paper gives the strict two-term bound on D·Z. The schedule inequalities
used for the saving appear in `lem:schedule`. The cost uses the selector
list cap 32.
Exceptional cells, leftovers and private sums use the node's root maps.
The payload length L equals A_M at every node.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

def ConstructionNodeCostBounds {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)
    (F : List c.Node) : Prop :=
  let s := c.schedule
  (∀ node ∈ F, 0 < node.state.cellCount →
    let a := c.rootAddresses node.address.root
    let sh := node.state.shape
    let N := node.state.cellCount
    (∀ ν : Step k, node.round = ν.round →
      let B := (s.B M ν.round : ℝ)
      let r := s.r M ν
      let Z := privateSumCount s ν a sh
      let D := digitBase r
      let L := payloadLength c.encodingLength₁ c.encodingLength₂
      let A := listFactor c.encodingLength₁ c.encodingLength₂
      let saving := (M : ℝ) ^ (-s.gammaAt ν.round) * (N : ℝ)
      ((exceptionalCount s ν a sh : ℝ) ≤ 2 * B ^ (-(1 / 128) : ℝ) * N ∧
        (Z : ℝ) ≤ (B ^ (-(7 / 128) : ℝ) + 1 / (r : ℝ)) * N) ∧
      RoundStorageCostBound s a ν sh ∧
      (0 < Z →
        (D : ℝ) * Z < privateSumCostBound s M ν N ∧
        ((c.nodeSelectorCharges ν a sh).total : ℝ) ≤ (79 / 2 : ℝ) * L * D * Z ∧
        (79 / 2 : ℝ) * L * D * Z <
          (79 / 2 : ℝ) * ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) + 4) * A * saving)) ∧
    (node.round = lastRound c.setup.rounds_pos →
      LastRoundCostBound s c.setup.rounds_pos m sh)) ∧
  (∀ ν : Fin k,
    s.gammaAt ν = (3 : ℝ) ^ ν.val * s.gamma ∧
    s.gammaAt ν - s.rhoBarBefore ν = s.gamma ∧
    (M : ℝ) ^ (2 + s.rhoBarBefore ν) * (M : ℝ) ^ (-s.gammaAt ν) =
      (M : ℝ) ^ (2 - s.gamma))

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `lem:node-costs` bounds the storage and selector charges at construction nodes. -/
def lem_node_costs : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α), ¬ c.direct →
    ∃ hA : c.schedule.Admissible,
      ∀ (X : c.RootArrays) (weights : c.Weights), c.BitRoots X →
        ConstructionNodeCostBounds c (c.forest hA X weights)

end Obfuscation.Statements

end
