module

public import Obfuscation.Defs.Bilinear.Forest

/-!
Provenance: new-here — `def:descent-forest`, `lem:descent-terminates` and `cor:descents`.
The description includes an explicit condition for weighted children.

The paper's general schedule and rule W are parameters. Leaves can occur before
the last round when all child states are empty.
The public address maps are indexed by root. A child retains its parent's
root number and uses that root's maps at every subsequent round.
For each invocation and bit pair, the clause names the constructed
weighted child and requires its membership exactly when it is nonempty.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear

/-- `def:descent-forest` specifies the roots, children and leaves of the canonical forest. -/
def def_descent_forest : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (δ : Setup k M m α) (s : Schedule k) (hA : s.Admissible)
    (roots n : ℕ) (a : Fin roots → Addresses k M m), 0 < n →
  ∀ (W : ForestRule k M) (weights : ForestWeights s a W n)
    (X : Fin roots → Arrays k M m), (∀ i, BitArrays (X i)) →
    let F := descentForest s a W weights δ.rounds_pos δ.rows_pos hA X
    (F.map ForestNode.address).Nodup ∧
    (F.filter fun node => node.address.path.isEmpty) =
      List.ofFn (fun i => ForestNode.root s δ.rounds_pos δ.rows_pos i (X i)) ∧
    (∀ node ∈ F, node.state.Reduced ∧ node.state.Bit ∧ 0 < node.state.cellCount) ∧
    (∀ node ∈ F, node.address.path ≠ [] →
      ∃ parent ∈ F, node ∈ parent.children a W weights δ.rows_pos hA) ∧
    (∀ parent ∈ F, ∀ child : ForestNode s M m roots n,
      (child ∈ F ∧ parent.Follows child) ↔
        child ∈ parent.children a W weights δ.rows_pos hA) ∧
    (∀ parent ∈ F, ∀ h : parent.round.val < k - 1,
      let ν : Step k := ⟨parent.round.val, h⟩
      let maps := a parent.address.root
      let hdiv := s.B_dvd_of_admissible M δ.rows_pos hA ν
      ∀ (i : Fin (invocationCount s maps W ν parent.state.shape)) (gridBit matchingBit : Fin n),
        let child := ForestNode.weighted s ν maps parent.address parent.state hdiv i.val
          (weights parent.address ν parent.state.shape i) gridBit matchingBit
        child ∈ F ↔ 0 < child.state.cellCount) ∧
    (∀ node ∈ F, node.round = lastRound δ.rounds_pos →
      node.children a W weights δ.rows_pos hA = []) ∧
    ∀ root ν shape, privateSumCount s ν (a root) shape = 0 →
      invocationCount s (a root) W ν shape = 0

end Obfuscation.Statements

end
