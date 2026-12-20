module

public import Obfuscation.Defs.Bilinear.ConstructionInputs
public import Obfuscation.Defs.Bilinear.ConstructionTotals
public import Obfuscation.Defs.Bilinear.BilinearForm

/-!
Provenance: new-here — the lists and list total in `sec:bd-descents`, `lem:list-length` and `cor:descents`.

The direct lists have their actual padding at each level. In the recursive
total Λ the paper books an upper charge of 6k for padding, and uses the
selector entry cap in each node cost. All the remaining tables enter this
cost even though a cell's decoder only reads the current round's tables.
Direct products use their template's maps. The cost of a recursive node uses
its root's maps for the leftover, exceptional and selector counts.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

namespace ConstructionInputs

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)

/-- The padded lists of one level in the direct branch. -/
def directLists (X : c.RootArrays) (t : Fin k) : List ℤ × List ℤ :=
  if t.val = 0 then
    (padListToThree [1], padListToThree
      ((List.finRange c.rootCount).flatMap fun root =>
        (List.finRange M).flatMap fun i =>
          List.ofFn fun j : Fin M => arrayProduct (c.rootAddresses root) (X root) i j))
  else (padListToThree [], padListToThree [])

def directListTotal (X : c.RootArrays) : ℕ :=
  ∑ t : Fin k, ((c.directLists X t).1.length + (c.directLists X t).2.length)

def directMatrix {n₁ n₂ : ℕ} (root : Fin c.rootCount) (i j : Fin M) :
    Matrix (Fin n₁) (Fin n₂) ℤ :=
  fun x y => if x.val = 0 ∧ y.val = root.val * M ^ 2 + i.val * M + j.val then 1 else 0

def nodeSelectorCharges (ν : Step k) (a : Addresses k M m) (sh : Shape M) : SelectorCharges :=
  selectorCharges c.encodingLength₁ c.encodingLength₂ (c.schedule.r M ν)
    (gridCount c.schedule ν a sh) (matchingCount c.schedule ν M)

def nodeListCost (node : c.Node) : ℕ :=
  let s := c.schedule
  let sh := node.state.shape
  let tables := tableCount sh node.round m (s.B M node.round)
  if h : node.round.val < k - 1 then
    let ν : Step k := ⟨node.round.val, h⟩
    let a := c.rootAddresses node.address.root
    2 + tables + leftoverCount s ν a sh + exceptionalCount s ν a sh +
      (c.nodeSelectorCharges ν a sh).total
  else 2 + tables + sh.rowBucketCount

def recursiveListTotal (F : List c.Node) : ℕ :=
  6 * k + (F.map c.nodeListCost).sum

def listLengthBound : ℝ :=
  6 * (k : ℝ) + (totalLengthConstant k : ℝ) * listFactor c.encodingLength₁ c.encodingLength₂ *
    c.rootCount * (forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits : ℝ) ^ (k - 1) *
    (M : ℝ) ^ (2 - c.schedule.gamma)

end ConstructionInputs

end Obfuscation.Bilinear

end
