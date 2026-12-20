module

public import Obfuscation.Defs.Bilinear.Layer
public import Obfuscation.Statements.lem_cross_descent
public import Obfuscation.Statements.lem_weighted_descent

/-!
Provenance: new-here — `lem:layer`, with the matching identity adapted from [STD17] §2.

The last-round equation holds at every positive width. Conditions (A) and
(R) appear only in the clauses that use them. The paper gives separate labels
to the realization, forest growth and charge estimates. The unweighted states
use integers. For (vi), public bucket names and table recipes are fixed before
reduction. Reduction can change the bucket set when a history loses its last
row group.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

section Clauses

variable {k M m : ℕ} (s : Schedule k) (a : Addresses k M m)

def LayerLast (ν : Fin k) {w : ℕ} (S : State M m ν w) : Prop :=
  (∀ c : S.Cell,
    S.value a c = S.table ⟨ν, le_rfl⟩ c.bucket c.column (a ν c.row.val) *
      S.multiplier c.bucket c.row) ∧
  S.shape.rowBuckets.length = S.cellCount / w

def LayerDirect (ν : Step k) (S : State M m ν.round (s.B M ν.round)) : Prop :=
  let P := roundPartition (M := M) s ν
  let D := directCells S.shape (a ν.round) P
  (∀ c : S.Cell,
    (gridAt S.shape (a ν.round) c).isNone ↔
      c.row.val ∈ leftoverRows S.shape (a ν.round) (s.B M ν.round) c.bucket.1) ∧
  (∀ c : S.Cell,
    c ∈ D ↔ c.row.val ∈ leftoverRows S.shape (a ν.round) (s.B M ν.round) c.bucket.1 ∨
      ∃ (g : Grid S.shape (a ν.round) (s.B M ν.round))
        (p : GridCell (s.B M ν.round)), p ∈ P.exceptional ∧ c = g.cell p.1 p.2) ∧
  (∀ j : Fin D.length, S.value a (D.get j) =
    1 * (D.map (S.value a))[j.val]'(by simpa only [List.length_map] using j.isLt))

def LayerMatching (ν : Step k) (S : State M m ν.round (s.B M ν.round)) : Prop :=
  let P := roundPartition (M := M) s ν
  (∀ c : S.Cell, isDirectCell S.shape (a ν.round) P c = false →
    ∃ (g : Grid S.shape (a ν.round) (s.B M ν.round))
      (p : GridCell (s.B M ν.round)) (C : ↥P.matchings),
      p ∈ C.val ∧ c = g.cell p.1 p.2 ∧
      matchingAtCell S.shape (a ν.round) P c = some (g, p, C)) ∧
  (∀ (g : Grid S.shape (a ν.round) (s.B M ν.round)) (C : ↥P.matchings),
    (∀ p ∈ C.val, S.value a (g.cell p.1 p.2) = matchingValue S a g C.val p) ∧
    (S.Bit → 0 ≤ privateSum S a g C.val ∧ privateSum S a g C.val ≤ (s.r M ν : ℤ)) ∧
    (∀ X : Arrays k M m, S.Monomial X → C.val.card ≤ s.r M ν ∧ PrivateSumMonomial S a g C.val X)) ∧
  Fintype.card (Grid S.shape (a ν.round) (s.B M ν.round) × ↥P.matchings) =
    privateSumCount s ν a S.shape ∧
  (s.Admissible → s.r M ν ≤ M)

def LayerWeighted (ν : Step k) (S : State M m ν.round (s.B M ν.round)) : Prop :=
  ∀ hd : s.B M ν.next ∣ s.B M ν.round, S.Bit →
  ∀ n : ℕ, 0 < n → ∀ W : WeightInvocation s ν a S.shape n,
    WeightedEquation s ν a S hd W ∧
    ∀ j₁ j₂ : Fin n, (weightedChild s ν a S hd W j₁ j₂).shape = weightedShape s ν a S.shape

def LayerGridCounts (ν : Step k) (S : State M m ν.round (s.B M ν.round)) : Prop :=
  let B : ℝ := s.B M ν.round
  let r : ℝ := s.r M ν
  let N : ℝ := S.cellCount
  exceptionalCount s ν a S.shape ≤ 2 * B ^ (-(1 : ℝ) / 128) * N ∧
  privateSumCount s ν a S.shape ≤ (B ^ (-(7 : ℝ) / 128) + 1 / r) * N ∧
  gridCount s ν a S.shape ≤ N / B ^ (2 : ℕ) ∧
  S.shape.rowBucketCount = S.cellCount / s.B M ν.round

def LayerHistoryCounts (ν : Fin k) (S : State M m ν (s.B M ν)) : Prop :=
  (∀ h : S.shape.History, ((S.shape.rows h).card : ℝ) * s.pi M ν ≥ (M : ℝ) / 2) ∧
  (tableCount S.shape ν m (s.B M ν) : ℝ) ≤
    (2 * (k - ν.val : ℕ) * m * s.pi M ν / (M : ℝ)) * S.cellCount

def LayerStoredCounts (ν : Step k) (S : State M m ν.round (s.B M ν.round)) : Prop :=
  let B : ℝ := s.B M ν.round
  let r : ℝ := s.r M ν
  let N : ℝ := S.cellCount
  let p : ℝ := 2 * m * s.pi M ν.next / (M : ℝ)
  (∀ h : S.shape.History, (rowGroups S.shape (a ν.round) (s.B M ν.round) h).Nonempty) ∧
  leftoverCount s ν a S.shape ≤ p * N ∧
  (directCells S.shape (a ν.round) (roundPartition (M := M) s ν)).length +
      privateSumCount s ν a S.shape ≤
    (p + 2 * B ^ (-(1 : ℝ) / 128) + B ^ (-(7 : ℝ) / 128) + 1 / r) * N

end Clauses

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Bilinear

/-- `lem:layer` collects terminal evaluation, direct and matching
positions, both descendants, explicit counts and the public layout. -/
def lem_layer : Prop :=
  (∀ k M m : ℕ, ∀ α : ℝ, ∀ H : Setup k M m α,
    ∀ (s : Schedule k) (a : Addresses k M m),
      (∀ (ν : Fin k) (w : ℕ) (S : State M m ν w), S.Reduced →
        ν.val + 1 = k → LayerLast a ν S) ∧
      (∀ (ν : Step k) (S : State M m ν.round (s.B M ν.round)), S.Reduced →
        LayerDirect s a ν S ∧ LayerMatching s a ν S ∧
        CrossMap s ν a S ∧
        ((crossChild s ν a S).cellCount : ℝ) ≤
          ((s.r M ν : ℝ) - 1 + (s.B M ν.next : ℝ) *
            (s.B M ν.round : ℝ) ^ (-(1 : ℝ) / 64)) * S.cellCount ∧
        LayerWeighted s a ν S ∧ LayerGridCounts s a ν S ∧
        (S.Pop s → s.Populated M m H.rounds_pos → LayerStoredCounts s a ν S)) ∧
      (∀ (ν : Fin k) (S : State M m ν (s.B M ν)), S.Reduced → S.Pop s →
        s.Populated M m H.rounds_pos → LayerHistoryCounts s ν S) ∧
      (∀ S : State M m (lastRound H.rounds_pos) (s.B M (lastRound H.rounds_pos)),
        S.Reduced → 0 < S.cellCount →
        (S.cellCount : ℝ) / s.B M (lastRound H.rounds_pos) <
          2 * (M : ℝ) ^ (-s.beta (lastRound H.rounds_pos)) * S.cellCount)) ∧
  LayerBucketRecipesPublic ∧ LayerPublicUniform

end Obfuscation.Statements

end
