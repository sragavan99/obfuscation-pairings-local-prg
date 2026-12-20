module

public import Obfuscation.Statements.lem_cross_descent
public import Obfuscation.Lib.Bilinear.CrossMapLaw
public import Obfuscation.Lib.Bilinear.CrossSizeLaw

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.prod_subtype`,
`Finset.prod_insert`, `Finset.prod_congr`, `Finset.sum_insert`).

Checks `lem_cross_descent`, including preservation of the column labels and
past-factor products, the population bound, the cross map and its size.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} (s : Schedule k) (ν : Step k) (a : Addresses k M m)
  (S : State M m ν.round (s.B M ν.round))

private theorem mul_bit {x y : ℤ} (hx : IsBit x) (hy : IsBit y) : IsBit (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [IsBit]

theorem crossChild_bit (hbit : S.Bit) : (crossChild s ν a S).Bit := by
  constructor
  · intro b i
    change IsBit (S.multiplier _ _ * S.table _ _ _ _)
    exact mul_bit (hbit.1 _ _) (hbit.2 _ _ _ _)
  · intro q b y j
    exact hbit.2 _ _ _ _

private theorem past_product_extension (X : Arrays k M m) (e : Past ν.round → Fin m × Fin M)
    (last : Fin m × Fin M) :
    let E := fun q : Fin k => if h : q < ν.round then e ⟨q, h⟩ else last
    (∏ q : Past ν.next, X q.val (E q.val).1 (E q.val).2) =
      (∏ q : Past ν.round, X q.val (e q).1 (e q).2) * X ν.round last.1 last.2 := by
  dsimp only
  let F := fun q : Fin k =>
    let E := if h : q < ν.round then e ⟨q, h⟩ else last
    X q E.1 E.2
  change (∏ q : Past ν.next, F q.val) = _
  rw [← Finset.prod_subtype (s := Finset.univ.filter (· < ν.next)) (by simp) F,
    Schedule.prefix_next ν, Finset.prod_insert (by simp)]
  have hF : F ν.round = X ν.round last.1 last.2 := by simp [F]
  rw [hF, mul_comm]
  congr 1
  rw [Finset.prod_subtype (p := (· < ν.round)) _ (by simp) F]
  apply Finset.prod_congr rfl
  intro q _
  simp only [F, dite_eq_left q.property]

theorem crossChild_columnLabelled (X : Arrays k M m) (hS : S.ColumnLabelled X) :
    (crossChild s ν a S).ColumnLabelled X := by
  obtain ⟨J, hJ⟩ := hS
  let P := roundPartition (M := M) s ν
  let raw := crossRawShape S.shape (a ν.round) P (s.B M ν.next)
  refine ⟨fun b y => J (crossTableRecipe S.shape (a ν.round) P (s.B M ν.next)
    (raw.liftBucket b) y).1 (crossTableRecipe S.shape (a ν.round) P (s.B M ν.next)
    (raw.liftBucket b) y).2, ?_⟩
  intro q b y j
  exact hJ (ν.remaining q) _ _ j

theorem crossChild_monomial (X : Arrays k M m) (hS : S.Monomial X) :
    (crossChild s ν a S).Monomial X := by
  obtain ⟨⟨J, hJ⟩, hm⟩ := hS
  refine ⟨crossChild_columnLabelled s ν a S X ⟨J, hJ⟩, ?_⟩
  intro b i
  let P := roundPartition (M := M) s ν
  let raw := crossRawShape S.shape (a ν.round) P (s.B M ν.next)
  let d := crossRawBucket (raw.liftBucket b)
  let row := originalRow (buckets := fun h => S.shape.buckets h.1 *
    crossBucketsPerOriginal P (s.B M ν.next) h.2)
    (show raw.Row (raw.liftBucket b).1 from i)
  let parent : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
  let last : Fin m × Fin M := (a ν.round row.val, J parent d.2.2.1)
  obtain ⟨entry, he⟩ := hm parent row
  refine ⟨fun q => if h : q.val < ν.round then entry ⟨q.val, h⟩ else last, ?_⟩
  change S.multiplier parent row * S.table ⟨ν.round, le_rfl⟩ parent d.2.2.1 last.1 = _
  rw [he, hJ]
  exact (past_product_extension ν X entry last).symm

theorem crossChild_pop (hPop : S.Pop s) : (crossChild s ν a S).Pop s := by
  have hloss : s.populationLoss M m ν.next = s.populationLoss M m ν.round + m * s.pi M ν.next := by
    have hpref : (Finset.univ : Finset (Step k)).filter (fun u => u.round < ν.next) =
        insert ν (Finset.univ.filter (fun u : Step k => u.round < ν.round)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff, Step.next, Step.round]
      omega
    unfold Schedule.populationLoss
    rw [hpref, Finset.sum_insert, Nat.add_comm]
    simp
  intro h
  let p := crossHistoryParent s ν a S.shape h
  change M - s.populationLoss M m ν.next ≤
    (splitRows S.shape (a ν.round) (s.B M ν.round) p).card * s.pi M ν.next
  rw [hloss, splitRows_card]
  change M - (s.populationLoss M m ν.round + m * s.pi M ν.next) ≤
    (rowGroups S.shape (a ν.round) (s.B M ν.round) p.1).card * s.pi M ν.next
  have hlower := rowGroups_card_lower S.shape (a ν.round) (s.B_pos M ν.round) p.1
  have hscaled := Nat.mul_le_mul_right (s.pi M ν.round) hlower
  rw [Nat.mul_assoc, Nat.mul_comm (s.B M ν.round), ← s.pi_next ν, Nat.add_mul] at hscaled
  have hold := Nat.sub_le_iff_le_add.mp (hPop p.1)
  exact Nat.sub_le_iff_le_add.mpr (by omega)

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem lem_cross_descent : Statements.lem_cross_descent := by
  intro k M m α _ s ν a S _
  exact ⟨Shape.reduced_reduce _, crossChild_bit s ν a S, crossChild_columnLabelled s ν a S,
    crossChild_monomial s ν a S, crossChild_pop s ν a S, crossMap_actual s ν a S,
    crossCounts_actual s ν a S⟩

end Obfuscation

end
