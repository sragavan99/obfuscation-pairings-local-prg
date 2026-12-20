module

public import Obfuscation.Defs.Bilinear.Partition

/-!
Provenance: new-here — `lem:cross-lists`, `lem:matching-partition` and `lem:cross-descent`.

The target of the explicit bijection is the exceptional pair together
with a list entry. The statement includes the (P3) bound on ordered pairs
after the equality.
-/

@[expose] public section

namespace Obfuscation.Statements

open Obfuscation.Bilinear
open scoped BigOperators

/-- `lem:cross-lists` counts the lists by a bijection with the ordered cross terms. -/
def lem_cross_lists : Prop :=
  ∀ B r : ℕ, (∃ s : ℕ, B = 2 ^ s) → 0 < r →
    let P := partition B r
    Set.BijOn (fun (p : GridCell B × GridCell B) => (p.2.1, p.1.2, p.2.2))
      (P.crossTerms : Set (GridCell B × GridCell B))
      { t : Fin B × Fin B × Fin B |
        (t.1, t.2.1) ∈ P.exceptional ∧ t.2.2 ∈ P.crossList (t.1, t.2.1) } ∧
    (∑ c ∈ P.exceptional, (P.crossList c).length) =
      (∑ C ∈ P.matchings, C.card * (C.card - 1)) ∧
    (∑ C ∈ P.matchings, C.card * (C.card - 1)) ≤ (r - 1) * B ^ 2 ∧
    ∀ c : GridCell B, c ∈ P.crossPairs ↔ c ∈ P.exceptional ∧ P.crossList c ≠ []

end Obfuscation.Statements

end
