module

public import Obfuscation.Defs.Bilinear.Forest
public import Obfuscation.Defs.Bilinear.Layer

/-!
Provenance: new-here — `lem:descent-terminates` and `cor:descents`.

The statement applies to any descent forest with an admissible schedule.
Node addresses give the whole path from the root and count level increases
only on weighted edges. The statement omits empty children and bounds path
length from above. Each round's
grids, matching terms, cross map and weighted indices are functions of the
public node shape, the fixed schedule and the maps of its root. The statement
requires the same shape and index sets for all root arrays and invocation
weights. A weighted address records its invocation and both bit positions.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- The nodes at a level contain each of their nonempty subtraction children. -/
def LevelClosedUnderSubtraction {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (F : List (ForestNode s M m roots n)) (t : ℕ) : Prop :=
  ∀ node ∈ levelNodes F t, ∀ (ν : Step k) (h : node.round = ν.round),
    let sub := ForestNode.subtraction s ν (a node.address.root) node.address
      (Eq.rec (motive := fun r _ => State M m r (s.B M r)) node.state h)
    0 < sub.state.cellCount → sub ∈ levelNodes F t

/-- The public round data at every nonfinal node consists of the matching,
cross and weighted index sets and the associated cell maps. -/
def forestRoundIndices {k M m roots n : ℕ} (s : Schedule k) (a : Fin roots → Addresses k M m)
    (hM : 0 < M) (hA : s.Admissible) (layout : List (ForestNodeShape k M roots n)) :
    List (ForestAddress roots n × RoundPublicOutput) :=
  layout.filterMap fun node =>
    if h : node.round.val < k - 1 then
      let ν : Step k := ⟨node.round.val, h⟩
      some (node.address, roundPublicData node.shape (a node.address.root ν.round)
        (s.B M ν.round) (s.B M ν.next) (s.r M ν) (s.B_dvd_of_admissible M hM hA ν))
    else none

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Bilinear

/-- `lem:descent-terminates` bounds rounds, levels and path lengths and states public shape. -/
def lem_descent_terminates : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (δ : Setup k M m α) (s : Schedule k) (hA : s.Admissible)
    (roots n : ℕ) (a : Fin roots → Addresses k M m), 0 < n →
  ∀ (W : ForestRule k M) (weights : ForestWeights s a W n)
    (X : Fin roots → Arrays k M m), (∀ i, BitArrays (X i)) →
    let F := descentForest s a W weights δ.rounds_pos δ.rows_pos hA X
    let shape := descentForestShape s a W n δ.rounds_pos δ.rows_pos hA
    (∀ node ∈ F, node.state.Reduced ∧ node.state.Bit ∧ node.state.Pop s ∧
      node.level ≤ node.round.val ∧ node.level < k ∧ node.address.path.length ≤ k - 1) ∧
    (∀ parent ∈ F, ∀ child ∈ F, parent.Follows child →
      child.round.val = parent.round.val + 1) ∧
    (∀ t : ℕ, LevelClosedUnderSubtraction a F t) ∧
    forestPublicShape F = shape ∧
    forestRoundIndices s a δ.rows_pos hA (forestPublicShape F) =
      forestRoundIndices s a δ.rows_pos hA shape

end Obfuscation.Statements

end
