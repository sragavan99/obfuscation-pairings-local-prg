module

public import Obfuscation.Defs.Bilinear.Realisation

/-!
Provenance: new-here — `cor:layer-realise` and `lem:layer`.

The public layout assigns each member its own coordinates and identifies
the list segment for each nonempty subtraction child, which inherits the
member's addresses. The shapes, addresses and links are fixed before
choosing the matrices, and private entries are quantified afterward.
The matrix law preserves one coefficient-one entry pair and subtracts
each cross-child matrix, with depth bounded by k − ν and branching
bounded by rν. Each member contributes a 1 to each list. The matrix
columns for the second-side constants are zero. The paper permits a family
to omit empty subtraction children.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear

/-- `cor:layer-realise` gives the integer matrices for a finite family
closed under its nonempty subtraction children. -/
def cor_layer_realise : Prop :=
  ∀ k M m : ℕ, ∀ α : ℝ, Setup k M m α →
  ∀ (s : Schedule k) (L : RealisationLayout k M) (a : Fin L.count → Addresses k M m),
    L.WellShaped s → L.PublicClosed s a →
    ∃ P : RealisationPlan L s a, P.Valid ∧
      ∀ E : L.States m, L.Closed s a E → P.Realises E

end Obfuscation.Statements

end
