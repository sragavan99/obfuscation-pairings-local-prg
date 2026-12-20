module

public import Obfuscation.Defs.Bilinear.ConstructionLevels
public import Obfuscation.Statements.lem_count
public import Obfuscation.Statements.lem_descent_terminates
public import Obfuscation.Statements.lem_history_rows
public import Obfuscation.Statements.lem_node_costs

/-!
Provenance: new-here — `cor:descents`.
The list bound follows the list count in `sec:bd-descents`.

The public branch is the paper's test on M, k and α. The integer threshold
at α = 1/(b+1) is in `lem:direct-test` for integral 1/α. The public layout and signed coefficient plans precede
the private arrays and weights. The level lists concatenate each node's
entries, including a 1 on each side. The second-side constants have zero
coefficients. Clause (3) includes the level-zero readout of each root product
at its template's maps. Clause (4) names the actual child cell of
each bit pair, uses the next level's plan and states equality modulo that
level's order. The public data in clause (5) use the two source groups'
encoding length bounds and the tuple of address maps along with the dimensions.
Clause (c) bounds the total length of the two lists over all k levels by the
recursive list total and refers to the paper's separate count bounds.
It uses the printed Kₖ.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear
open scoped BigOperators

/-- `cor:descents` assembles both branches, the public decoding identities and their charges. -/
def cor_descents : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α),
    (c.direct →
      ∀ X : c.RootArrays, c.BitRoots X →
        c.directDecodes X ∧ c.directLengthBound X ∧
        (c.directListTotal X : ℝ) ≤ c.listLengthBound) ∧
    (¬ c.direct →
      ∃ hA : c.schedule.Admissible,
      ∃ plan : ∀ t : ℕ, RealisationPlan (c.levelLayout hA t) c.schedule (c.levelAddresses hA t),
        (∀ t, (plan t).Valid) ∧
        ∀ (X : c.RootArrays) (weights : c.Weights), c.BitRoots X →
          let F := c.forest hA X weights
          (∀ node ∈ F,
            node.state.Reduced ∧ node.state.Bit ∧
            node.level ≤ node.round.val ∧ node.address.path.length ≤ k - 1) ∧
          c.matchingDecodes F ∧
          (∃ E : ∀ t, (c.levelLayout hA t).States m,
            (∀ t, levelNodes F t = c.levelFamily hA t (E t)) ∧
            (∀ t, (plan t).Realises (E t)) ∧
            let read := c.levelReader hA plan E
            c.recursiveRootDecodes X read ∧ c.weightedDecodes hA F weights read) ∧
          forestPublicShape F = c.forestShape hA ∧
          forestRoundIndices c.schedule c.rootAddresses c.setup.rows_pos hA (forestPublicShape F) =
            forestRoundIndices c.schedule c.rootAddresses c.setup.rows_pos hA (c.forestShape hA) ∧
          (∑ t ∈ Finset.range k, ((c.levelLayout hA t).firstCount m +
            (c.levelLayout hA t).secondCount c.schedule (c.levelAddresses hA t))) ≤
            c.recursiveListTotal F ∧
          (c.recursiveListTotal F : ℝ) ≤ c.listLengthBound ∧
          ConstructionCountBounds c F ∧ ConstructionHistoryBounds c F ∧
          ConstructionNodeCostBounds c F)

end Obfuscation.Statements

end
