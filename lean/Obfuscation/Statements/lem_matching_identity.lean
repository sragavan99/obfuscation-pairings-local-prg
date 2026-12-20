module

public import Obfuscation.Defs.Bilinear.RowGroups

/-!
Provenance: new-here — `lem:matching-identity` and `eq:bd-matching`, adapted from [STD17] §2.

The paper states the integer identity for any grid matching, before choosing
the partition. The bit-state bound is by the actual matching cardinality.
The uniform cap r and the bound M for the canonical partition appear in
`lem:layer` (ii). A monomial private
sum has one term per matching cell and k − 1 factors per term. The proof
can use one factor from each array other than the current one.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `lem:matching-identity` gives the signed expansion of every cell in a grid matching. -/
def lem_matching_identity : Prop :=
  ∀ {k M m : ℕ} {α : ℝ}, Setup k M m α →
    ∀ (s : Schedule k) (ν : Step k) (a : Addresses k M m)
      (S : State M m ν.round (s.B M ν.round)),
      let B := s.B M ν.round
      ∀ (g : Grid S.shape (a ν.round) B) (C : Finset (GridCell B)), IsMatching C →
        (∀ c ∈ C, S.value a (g.cell c.1 c.2) = matchingValue S a g C c) ∧
        (S.Bit → 0 ≤ privateSum S a g C ∧ privateSum S a g C ≤ (C.card : ℤ)) ∧
        ∀ X : Arrays k M m, S.Monomial X → PrivateSumMonomial S a g C X

end Obfuscation.Statements

end
