module

public import Obfuscation.Defs.Formula

/-!
Provenance: standard — `lem:formula-encoding`.

One formula of size at most `S₀` gives one ordered two-terminal graph with at
most `2*S₀` vertices and no parallel edges. Padding places isolated vertices
before its sink to give exactly `l = 2*S₀` vertices. The path sums are the unique
solution of the `(l - 1)`-by-`l` augmented binary system whose left block is unit
upper triangular and whose entries use at most one variable each. In particular
the first solution coordinate is the value of the formula. Fitting the common
padding is a conclusion of the Lean statement.
The depth bounds for the graph and the system assertions for every fitting
padding width also hold.
The paper credits [IK00] for this type of encoding.
-/

@[expose] public section

namespace Obfuscation.Statements

open scoped Matrix

/-- `lem:formula-encoding` at the common order `2*S₀` and at every fitting width. -/
def lem_formula_encoding : Prop :=
  (∀ {N : ℕ} (φ : def_formula N) (S₀ : ℕ), φ.size ≤ S₀ →
    let G := def_formula_graph φ
    let n := formulaPaddingIndex S₀
    2 ≤ G.vertexCount ∧ G.vertexCount ≤ 2 * φ.size ∧ G.vertexCount ≤ 2 * S₀ ∧
    (∀ e ∈ G.edges, e.source < e.target ∧ e.target < G.vertexCount) ∧
    G.Acyclic ∧ (G.edges.map FormulaEdge.endpoints).Nodup ∧
    (∀ X : Fin N → ZMod 2, G.pathSum X G.source = φ.eval X) ∧
    ∃ fits : φ.vertexCount ≤ n + 2,
      let padded := paddedFormulaGraph φ S₀ fits
      padded.vertexCount = 2 * S₀ ∧
      (∀ e ∈ padded.edges, e.source < e.target ∧ e.target < padded.vertexCount) ∧
      padded.Acyclic ∧ (padded.edges.map FormulaEdge.endpoints).Nodup ∧
      padded.topologicalOrder.head? = some padded.source ∧
      padded.topologicalOrder.getLast? = some padded.sink ∧
      ∀ X : Fin N → ZMod 2,
        let H := def_formula_system φ n fits X
        let Λ := formulaSystemLeft H
        let θ := formulaSystemRight H
        FormulaUpperUnitriangular Λ ∧
        (∀ r : FormulaVector n, Λ *ᵥ r = θ ↔ r = formulaSolve H) ∧
        (∀ i : Fin (n + 1), formulaSolve H i = padded.pathSum X i.val) ∧
        formulaSolve H 0 = φ.eval X) ∧
  (∀ {N : ℕ} (φ : def_formula N) (D : ℕ), φ.depth ≤ D →
    let G := def_formula_graph φ
    φ.size ≤ 2 ^ (D + 1) - 1 ∧
    2 ≤ G.vertexCount ∧ G.vertexCount ≤ 2 * φ.size ∧ G.vertexCount < 2 ^ (D + 2) ∧
    (∀ e ∈ G.edges, e.source < e.target ∧ e.target < G.vertexCount) ∧
    G.Acyclic ∧ (G.edges.map FormulaEdge.endpoints).Nodup ∧
    G.topologicalOrder.head? = some G.source ∧ G.topologicalOrder.getLast? = some G.sink ∧
    (∀ X : Fin N → ZMod 2, G.pathSum X G.source = φ.eval X)) ∧
  ∀ {N : ℕ} (φ : def_formula N) (n : ℕ) (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2),
    let padded := (def_formula_graph φ).pad (n + 2) fits
    let H := def_formula_system φ n fits X
    let Λ := formulaSystemLeft H
    let θ := formulaSystemRight H
    FormulaUpperUnitriangular Λ ∧
    (∀ r : FormulaVector n, Λ *ᵥ r = θ ↔ r = formulaSolve H) ∧
    (∀ i : Fin (n + 1), formulaSolve H i = padded.pathSum X i.val) ∧
    formulaSolve H 0 = φ.eval X

end Obfuscation.Statements

end
