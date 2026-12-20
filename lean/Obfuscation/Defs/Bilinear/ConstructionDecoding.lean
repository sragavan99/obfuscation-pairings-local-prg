module

public import Obfuscation.Defs.Bilinear.ConstructionLists
public import Obfuscation.Defs.Bilinear.Layer

/-!
Provenance: new-here — `cor:descents`.

Matching is an identity over the integers and every prime modulus. Delegation
reads a child at its weighted edge address and the cell given by the public
chunk and offset map. The resulting integer is below the paper's 2^(2Pₚ)rν
and the modular identity uses the order at the next level. Both branches read
root products at their own maps. Matching and delegation use the parent node's
root maps.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

namespace ConstructionInputs

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)

def directDecodes (X : c.RootArrays) : Prop :=
  let l := c.directLists X (firstRound c.setup.rounds_pos)
  ∀ (root : Fin c.rootCount) (i j : Fin M),
    arrayProduct (c.rootAddresses root) (X root) i j =
      bilinearValue l.1.get (c.directMatrix root i j) l.2.get

def directLengthBound (X : c.RootArrays) : Prop :=
  let intermediate := c.rootCount * M ^ 2 + 6 * k
  c.directListTotal X ≤ intermediate ∧
    (intermediate : ℝ) <
      (2 * (k : ℝ)) ^ (1 / (3 : ℝ) ^ (k - 1)) * c.rootCount *
        (M : ℝ) ^ (2 - c.schedule.gamma) + 6 * (k : ℝ)

/-- Matchings give exact equalities over the integers and modulo every prime. -/
def matchingDecodes (F : List c.Node) : Prop :=
  let s := c.schedule
  ∀ node ∈ F, ∀ (ν : Step k) (h : node.round = ν.round),
    let a := c.rootAddresses node.address.root
    let S : State M m ν.round (s.B M ν.round) :=
      Eq.rec (motive := fun r _ => State M m r (s.B M r)) node.state h
    let P := roundPartition (M := M) s ν
    ∀ (g : Grid S.shape (a ν.round) (s.B M ν.round)) (C : ↥P.matchings),
      let Z := privateSum (ν := ν) S a g C.val
      0 ≤ Z ∧ Z ≤ (s.r M ν : ℤ) ∧ s.r M ν ≤ M ∧
      ∀ p ∈ C.val,
        let lhs := S.value a (g.cell p.1 p.2)
        let rhs := matchingValue (ν := ν) S a g C.val p
        lhs = rhs ∧ ∀ q : ℕ, q.Prime → (lhs : ZMod q) = (rhs : ZMod q)

/-- A level readout evaluates the matrix at the node address and its public cell code. -/
abbrev LevelReader :=
  ℕ → ForestAddress c.rootCount c.pBits → List ℕ → ℤ

/-- At a rebucketed root, the sole history has one bucket per column segment. -/
def recursiveRootDecodes (X : c.RootArrays) (read : c.LevelReader) : Prop :=
  let B := c.schedule.B M (firstRound c.setup.rounds_pos)
  ∀ (root : Fin c.rootCount) (i j : Fin M),
    arrayProduct (c.rootAddresses root) (X root) i j =
      read 0 ⟨root, []⟩ [0, j.val / B, i.val, j.val % B]

/-- Each invocation expands in the next level's lists and holds modulo its group order. -/
def weightedDecodes (hA : c.schedule.Admissible) (F : List c.Node)
    (weights : c.Weights) (read : c.LevelReader) : Prop :=
  let s := c.schedule
  ∀ node ∈ F, ∀ (ν : Step k) (h : node.round = ν.round),
    let a := c.rootAddresses node.address.root
    let S : State M m ν.round (s.B M ν.round) :=
      Eq.rec (motive := fun r _ => State M m r (s.B M r)) node.state h
    let P := roundPartition (M := M) s ν
    let hdiv := s.B_dvd_of_admissible M c.setup.rows_pos hA ν
    ∀ (invocation : Fin (invocationCount s a c.invocationRule ν S.shape))
      (g : Grid S.shape (a ν.round) (s.B M ν.round)) (C : ↥P.matchings),
      let W := weights node.address ν S.shape invocation
      let next := node.level + 1
      let lhs := (W.grid g).val * (W.matching C).val * privateSum (ν := ν) S a g C.val
      let rhs :=
        ∑ s₁ : Fin c.pBits, ∑ s₂ : Fin c.pBits,
          (2 : ℤ) ^ (s₁.val + s₂.val) * ∑ p ∈ C.val,
            (weightedCell s ν a S.shape hdiv g p).elim 0 fun target =>
              read next (node.address.child (.weighted invocation.val s₁ s₂))
                target.code
      (∀ s₁ s₂ : Fin c.pBits,
        ForestNode.weighted s ν a node.address S hdiv invocation.val W s₁ s₂
          ∈ levelNodes F next) ∧
      (∀ p ∈ C.val, (weightedCell s ν a S.shape hdiv g p).isSome) ∧
      lhs = rhs ∧ 0 ≤ lhs ∧ lhs < (2 : ℤ) ^ (2 * c.pBits) * (s.r M ν : ℤ) ∧
      ∃ t : Fin k, t.val = next ∧
        (lhs : ZMod (c.groupOrder t)) = (rhs : ZMod (c.groupOrder t))

end ConstructionInputs

end Obfuscation.Bilinear

end
