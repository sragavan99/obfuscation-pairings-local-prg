module

public import Obfuscation.Statements.Assumptions.asm_lfn

/-!
Provenance: new-here — `rem:lfn-mono`.
Lean states the comparisons at a fixed length in the finite description space,
with a circuit-size cap and gap for deterministic tests.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:lfn-mono` allows a smaller test cap, larger gap or smaller positive good mass. The
mixture clause is equivalent to a Good law for which µ Good ≤ Λ pointwise, with the same
test bound. At mass one this tests Λ itself. The law, dimensions and noise rate stay fixed. -/
def lem_lfn_mono : Prop :=
  ∀ {n m d : ℕ} (hn : 0 < n) (Λ : PMF (LocalDesc n m d)) (eta mu : unitInterval)
    (t : ℕ) (eps : ℝ≥0),
    (∀ (t' : ℕ) (eps' : ℝ≥0), t' ≤ t → eps ≤ eps' →
      lfn_secure hn Λ eta mu t eps → lfn_secure hn Λ eta mu t' eps') ∧
    (∀ (mu' : unitInterval), 0 < (mu' : ℝ) → (mu' : ℝ) ≤ (mu : ℝ) →
      lfn_secure hn Λ eta mu t eps → lfn_secure hn Λ eta mu' t eps) ∧
    (lfn_secure hn Λ eta mu t eps ↔
      0 < m ∧ 0 < d ∧ 0 < (mu : ℝ) ∧
        ∃ G : PMF (LocalDesc n m d),
          (∀ F : LocalDesc n m d, (mu : ℝ) * (G F).toReal ≤ (Λ F).toReal) ∧
          def_indist t eps (lfnPlanted hn eta G) (lfnRand (n := n) (m := m) (d := d) G)) ∧
    (lfn_secure hn Λ eta 1 t eps ↔ 0 < m ∧ 0 < d ∧
      def_indist t eps (lfnPlanted hn eta Λ) (lfnRand (n := n) (m := m) (d := d) Λ))

end Obfuscation.Statements

end
