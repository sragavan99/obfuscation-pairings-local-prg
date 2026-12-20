module

public import Obfuscation.Defs.Bilinear.Partition

/-!
Provenance: new-here — `def:partition`, adapted from [AMS12] §2.2.

Bits use zero-based indices. Increasing numeric order fixes the public word
order, and increasing row and column indices fix the public cell order.
The paper colours once per orientation length. Colouring once per support
gives the same table after ordering the support coordinates. The specification
uses the untruncated cap for the pieces.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `def:partition` specifies exceptions, classes, least legal colours and consecutive pieces. -/
def def_partition : Prop :=
  ∀ B s r : ℕ, B = 2 ^ s → 0 < r →
    let P := partition B r
    let colours := (List.range (s + 1)).map greedyColours
    let ordinary := (gridCellOrder B).filter fun c => decide (c ∉ P.exceptional)
    (∀ c : GridCell B, c ∈ P.exceptional ↔
      16 * gridDistance s c < 7 * s ∨ 9 * s < 16 * gridDistance s c) ∧
    (∀ c d : GridCell B,
      partitionClass c = partitionClass d ↔
        (∀ i : Fin s,
          (c.1.val.testBit i.val != c.2.val.testBit i.val) =
            (d.1.val.testBit i.val != d.2.val.testBit i.val)) ∧
        (∀ i : Fin s, c.1.val.testBit i.val = c.2.val.testBit i.val →
          c.1.val.testBit i.val = d.1.val.testBit i.val)) ∧
    (∀ c : GridCell B,
      let support := (List.range s).filter fun i => (partitionClass c).1.testBit i
      orientationWord s c < 2 ^ support.length ∧
      ∀ j : Fin support.length,
        (orientationWord s c).testBit j.val = c.1.val.testBit (support.get j)) ∧
    (∀ q : ℕ, q ≤ s →
      let table := greedyColours q
      table.length = 2 ^ q ∧
      ∀ word : Fin (2 ^ q),
        let colour := table.getD word.val 0
        (∀ earlier : ℕ, earlier < word.val → 4 * wordDistance q word.val earlier < q →
          table.getD earlier 0 ≠ colour) ∧
        ∀ smaller : ℕ, smaller < colour →
          ∃ earlier : ℕ, earlier < word.val ∧ 4 * wordDistance q word.val earlier < q ∧
            table.getD earlier 0 = smaller) ∧
    (∀ C : Finset (GridCell B), C ∈ P.matchings ↔
      ∃ c : GridCell B, c ∉ P.exceptional ∧
        let members := ordinary.filter fun d => decide (colouredClass s colours d = colouredClass s colours c)
        ∃ j : Fin (members.length ⌈/⌉ r),
          C = ((members.drop (j.val * r)).take r).toFinset) ∧
    (∀ c : GridCell B,
      (c ∈ P.exceptional → P.matchingAt c = none) ∧
      (c ∉ P.exceptional → ∃ C : ↥P.matchings, P.matchingAt c = some C ∧ c ∈ C.val)) ∧
    ∀ c : GridCell B, c ∈ P.crossPairs ↔
      ∃ C ∈ P.matchings, ∃ d ∈ C, ∃ e ∈ C, d ≠ e ∧ c = (e.1, d.2)

end Obfuscation.Statements

end
