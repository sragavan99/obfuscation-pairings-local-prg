module

public import Obfuscation.Defs.Bilinear.RowGroups

/-!
Provenance: new-here — `def:row-groups`, `eq:bd-grid`, `def:arith-node` and `lem:matching-identity`.

The Lean address-class rank starts at zero. Each full group is an interval
of ranks of length B. The lookup returns the group and the position for a
row in a full group. A leftover row has no such position. The grid identity
uses the common address in the current table.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `def:row-groups` specifies row groups, leftover rows, grids and their factors. -/
def def_row_groups : Prop :=
  ∀ {k M m : ℕ} {α : ℝ}, Setup k M m α →
    ∀ (s : Schedule k) (ν : Step k) (a : Addresses k M m)
      (S : State M m ν.round (s.B M ν.round)),
      let B := s.B M ν.round
      let address := a ν.round
      (∀ (h : S.shape.History) (b : Fin m),
        (∀ i : Fin M, i ∈ rowClass S.shape address h b ↔ i ∈ S.shape.rows h ∧ address i = b) ∧
        (leftoverClass S.shape address B h b).card < B) ∧
      (∀ (h : S.shape.History) (R : RowGroup S.shape address B h),
        StrictMono (fun x : Fin B => (R.row x).val) ∧
        ∀ x : Fin B, address (R.row x).val = R.address ∧
          (R.row x).val = (rowClass S.shape address h R.address).orderEmbOfFin rfl (R.rank x) ∧
          (R.rank x).val = R.2.val * B + x.val ∧
          rowGroupAt S.shape address B h (R.row x) = some (R, x)) ∧
      (∀ (h : S.shape.History) (i : S.shape.Row h),
        (i.val ∈ leftoverRows S.shape address B h ↔ rowGroupAt S.shape address B h i = none) ∧
        ∀ (R : RowGroup S.shape address B h) (x : Fin B),
          rowGroupAt S.shape address B h i = some (R, x) → R.row x = i) ∧
      ∀ (g : Grid S.shape address B) (x y : Fin B),
        S.value a (g.cell x y) = columnFactor S a g y * remainder S a g x y

end Obfuscation.Statements

end
