module

public import Obfuscation.Defs.Sharing.ConnectorTrees
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
Provenance: new-here — `def:connector-trees`.

Each share's ordered leaves are exactly the distinct terms that mention it.
Each leaf is attached to a fresh connector, and the connector sequence is joined
in a path. The graph on those leaves and connectors is a tree. Its embedding
identifies the leaves with the listed terms and keeps per-share connectors
distinct. Every scalar vertex has at most three incident edges, including a term
that mentions up to three distinct shares.
-/

@[expose] public section

namespace Obfuscation.Statements

/-- `def:connector-trees` with the common lexicographic order and degree bound. -/
def def_connector_trees : Prop :=
  ∀ n h j : ℕ,
    let m := Sharing.connectorLeafCount n h j
    (Sharing.treeGraph m).IsTree ∧
    (∀ u : Fin (h + 1),
      Function.Injective (Sharing.treeVertex (n := n) (j := j) u) ∧
      (∀ v : Sharing.ScalarVertex n h j,
        (∃ i : Sharing.TreeVertex m, Sharing.treeVertex u i = v) ↔ Sharing.inTree u v = true) ∧
      ∀ i i' : Fin m, i < i' →
        Sharing.termIndex n h j (Sharing.connectorTerm u i) <
          Sharing.termIndex n h j (Sharing.connectorTerm u i')) ∧
    ∀ v : Sharing.ScalarVertex n h j, Sharing.scalarDegree v ≤ 3

end Obfuscation.Statements

end
