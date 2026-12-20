module

public import Obfuscation.Defs.Bilinear.ConstructionInputs

/-!
Provenance: new-here — `lem:digit-facts`, `def:digits` and `lem:count`.

This applies at a nonfinal node of the construction's forest with at least
one private sum at its root's maps. It uses the least exponent e and the
shared D and the common L = A_M. The group order bounds in
ConstructionInputs supply the encoding and group-scale inequalities for
2e < L.
The digit facts state the local size bounds before the comparison of 4r
with the group order.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear

/-- `lem:digit-facts` bounds the digit base and the payload length. -/
def lem_digit_facts : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α), ¬ c.direct →
    ∃ hA : c.schedule.Admissible,
      ∀ (X : c.RootArrays) (weights : c.Weights), c.BitRoots X →
      ∀ node ∈ c.forest hA X weights, ∀ ν : Step k, node.round = ν.round →
        0 < privateSumCount c.schedule ν (c.rootAddresses node.address.root) node.state.shape →
        let r := c.schedule.r M ν
        let e := digitExponent r
        let D := digitBase r
        let L := payloadLength c.encodingLength₁ c.encodingLength₂
        2 ≤ D ∧ D ^ 2 ≤ 4 * r ∧ (D : ℝ) ≤ 2 * (M : ℝ) ^ (c.schedule.rho ν / 2) ∧
          2 * e < L ∧ L ≤ listFactor c.encodingLength₁ c.encodingLength₂

end Obfuscation.Statements

end
