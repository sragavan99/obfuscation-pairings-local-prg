module

public import Obfuscation.Statements.def_connector_trees
import Obfuscation.Lib.TrackC.ConnectorIncidence

/-!
Outside Lean: `Mathlib.Combinatorics.SimpleGraph.Acyclic`
(`SimpleGraph.isTree_iff_connected_and_card`) and
`Mathlib.Data.List.Sort` (`List.pairwise_insertionSort`) via `ConnectorIncidence`.
-/

@[expose] public section

namespace Obfuscation

theorem def_connector_trees : Statements.def_connector_trees := by
  intro n h j
  exact ⟨Sharing.treeGraph_isTree _ (Sharing.connectorLeafCount_pos n h j),
    fun u => ⟨Sharing.treeVertex_injective u, Sharing.treeVertex_range u,
      fun _ _ lt => Sharing.connectorTerm_strict u lt⟩,
    Sharing.scalarDegree_le_three⟩

end Obfuscation

end
