module

public import Obfuscation.Defs.Bilinear.State

/-!
Provenance: new-here — `def:arith-node` and `eq:bd-value`.

The state shape carries the disjointness of the row sets and tags buckets
with their histories. Quantification over all cells uses their dependent type.
Reduction deletes empty histories. The paper works over ℤ and takes exactly
one entry of each earlier array in a monomial multiplier.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear
open scoped BigOperators

/-- `def:arith-node` specifies cells, values, population and reduction. -/
def def_arith_node : Prop :=
  ∀ (k M m w : ℕ) (ν : Fin k) (S : State M m ν w) (a : Addresses k M m) (s : Schedule k),
    0 < w ∧ Pairwise (fun h h' : S.shape.History => Disjoint (S.shape.rows h) (S.shape.rows h')) ∧
    S.cellCount = w * ∑ h : S.shape.History, (S.shape.rows h).card * S.shape.buckets h ∧
    (∀ c : S.Cell,
      S.value a c = S.multiplier c.bucket c.row *
        ∏ q : Remaining ν, S.table q c.bucket c.column (a q.val c.row.val)) ∧
    (S.Reduced ↔ ∀ h : S.shape.History, (S.shape.rows h).Nonempty ∧ 0 < S.shape.buckets h) ∧
    (S.Bit ↔ (∀ b i, S.multiplier b i = 0 ∨ S.multiplier b i = 1) ∧
      (∀ q b y z, S.table q b y z = 0 ∨ S.table q b y z = 1)) ∧
    (∀ X : Arrays k M m,
      (S.ColumnLabelled X ↔ ∃ J : S.shape.Bucket → Fin w → Fin M,
        ∀ q b y z, S.table q b y z = X q.val z (J b y)) ∧
      (S.Monomial X ↔ S.ColumnLabelled X ∧ ∀ b i,
        ∃ entry : Past ν → Fin m × Fin M,
          S.multiplier b i = ∏ q : Past ν, X q.val (entry q).1 (entry q).2)) ∧
    (S.Pop s ↔ ∀ h : S.shape.History,
      (M : ℤ) - ∑ u ∈ Finset.univ.filter (fun u : Step k => u.round < ν),
          (m : ℤ) * s.pi M u.next ≤ (S.shape.rows h).card * (s.pi M ν : ℤ)) ∧
    S.reduce.Reduced ∧ Function.Bijective S.liftCell ∧
    (∀ c : S.reduce.Cell, S.reduce.value a c = S.value a (S.liftCell c))

end Obfuscation.Statements

end
