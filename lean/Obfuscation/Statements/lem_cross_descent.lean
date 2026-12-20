module

public import Obfuscation.Defs.Bilinear.Children

/-!
Provenance: new-here — `lem:cross-descent`, `eq:bd-cross` and `lem:layer`.

The named child reduces the split histories. The graph of the canonical cross
map is total on ordered pairs of distinct cells of one partition matching.
Unique preimages express its bijection onto the nonpadding cells. The count
uses the paper's (P5) bound and includes the intermediate `(B' − 1) |E⁺|` term.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} (s : Schedule k) (ν : Step k) (a : Addresses k M m)

/-- Graph of Φ on ordered cross terms and nonpadding child cells. -/
def CrossMap (S : State M m ν.round (s.B M ν.round)) : Prop :=
  let P := roundPartition (M := M) s ν
  let C := crossChild s ν a S
  let G := Grid S.shape (a ν.round) (s.B M ν.round)
  let Q := GridCell (s.B M ν.round)
  (∀ (g : G) (c c' : Q), (c, c') ∈ P.crossTerms →
    ∃ target : C.Cell,
      crossCell s ν a S.shape g c c' = some target ∧
      ¬crossPadding s ν a S.shape target ∧
      columnFactor S a g c.2 * remainder (ν := ν) S a g c'.1 c'.2 = C.value a target) ∧
  (∀ target : C.Cell, ¬crossPadding s ν a S.shape target →
    ∃! source : G × Q × Q,
      (source.2.1, source.2.2) ∈ P.crossTerms ∧
      crossCell s ν a S.shape source.1 source.2.1 source.2.2 = some target)

/-- The exact cross-child size and both upper bounds of part (c). -/
def CrossCounts (S : State M m ν.round (s.B M ν.round)) : Prop :=
  let P := roundPartition (M := M) s ν
  let C := crossChild s ν a S
  let B := s.B M ν.round
  let B' := s.B M ν.next
  let G := (grids S.shape (a ν.round) B).card
  let intermediate := G * ((s.r M ν - 1) * B ^ 2 + (B' - 1) * P.crossPairs.card)
  C.cellCount = G * B' * (∑ c ∈ P.exceptional, P.segmentCount c B') ∧
  C.cellCount ≤ intermediate ∧
  (intermediate : ℝ) ≤
    ((s.r M ν : ℝ) - 1 + (B' : ℝ) * (B : ℝ) ^ (-(1 : ℝ) / 64)) * S.cellCount

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Bilinear

/-- `lem:cross-descent` gives preservation, the exact subtrahend map and its size bounds. -/
def lem_cross_descent : Prop :=
  ∀ k M m : ℕ, ∀ α : ℝ, Setup k M m α →
  ∀ (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round (s.B M ν.round)), S.Reduced →
    let C := crossChild s ν a S
    C.Reduced ∧
    (S.Bit → C.Bit) ∧
    (∀ X : Arrays k M m, S.ColumnLabelled X → C.ColumnLabelled X) ∧
    (∀ X : Arrays k M m, S.Monomial X → C.Monomial X) ∧
    (S.Pop s → C.Pop s) ∧
    CrossMap s ν a S ∧ CrossCounts s ν a S

end Obfuscation.Statements

end
