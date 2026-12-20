module

public import Obfuscation.Defs.Bilinear.Children

/-!
Provenance: new-here — `lem:weighted-descent` and `eq:bd-weighted`.

The bits are indexed from the least significant end. The paper assumes width
divisibility and gives the cell count `|G| B² ≤ |S|`. The difference counts
the leftover cells. The construction's separate bound by `2^(2P_p) rν` and
the identity after reduction modulo the next group order are in `cor:descents`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} (s : Schedule k) (ν : Step k) (a : Addresses k M m)

/-- The common grid-to-cell index map for every pair of weight bits. -/
def WeightedMap (sh : Shape M) (hdiv : s.B M ν.next ∣ s.B M ν.round) : Prop :=
  ∀ (g : Grid sh (a ν.round) (s.B M ν.round)) (c : GridCell (s.B M ν.round)),
    ∃ target, weightedCell s ν a sh hdiv g c = some target

/-- An instance of eq:bd-weighted at a particular grid and matching. -/
def weightedSum (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) {n : ℕ}
    (W : WeightInvocation s ν a S.shape n)
    (g : Grid S.shape (a ν.round) (s.B M ν.round))
    (C : ↥(roundPartition (M := M) s ν).matchings) : ℤ :=
  ∑ j₁ : Fin n, ∑ j₂ : Fin n, (2 : ℤ) ^ (j₁.val + j₂.val) *
    (∑ c ∈ C.val,
      (weightedCell s ν a S.shape hdiv g c).elim 0
        ((weightedChild s ν a S hdiv W j₁ j₂).value a))

def WeightedEquation (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) {n : ℕ}
    (W : WeightInvocation s ν a S.shape n) : Prop :=
  ∀ (g : Grid S.shape (a ν.round) (s.B M ν.round))
    (C : ↥(roundPartition (M := M) s ν).matchings),
    weightedSum s ν a S hdiv W g C =
      ((W.grid g).val : ℤ) * ((W.matching C).val : ℤ) * privateSum (ν := ν) S a g C.val

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Bilinear

/-- `lem:weighted-descent` gives reduced bit children of one public shape
and the exact integer identity for each grid and matching. -/
def lem_weighted_descent : Prop :=
  ∀ k M m : ℕ, ∀ α : ℝ, Setup k M m α →
  ∀ (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round (s.B M ν.round)), S.Reduced → S.Bit →
  ∀ hdiv : s.B M ν.next ∣ s.B M ν.round, ∀ n : ℕ, 0 < n →
  ∀ W : WeightInvocation s ν a S.shape n,
    WeightedMap s ν a S.shape hdiv ∧
    (∀ j₁ j₂ : Fin n,
      let C := weightedChild s ν a S hdiv W j₁ j₂
      let B := s.B M ν.round
      let G := (grids S.shape (a ν.round) B).card
      C.Reduced ∧ C.Bit ∧ (S.Pop s → C.Pop s) ∧
      C.shape = weightedShape s ν a S.shape ∧
      C.cellCount = G * B ^ 2 ∧ C.cellCount ≤ S.cellCount) ∧
    WeightedEquation s ν a S hdiv W

end Obfuscation.Statements

end
