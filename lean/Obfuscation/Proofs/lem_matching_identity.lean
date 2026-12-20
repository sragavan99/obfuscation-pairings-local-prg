module

public import Obfuscation.Statements.lem_matching_identity
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Outside Lean: Mathlib.Data.Fintype.BigOperators (`Fintype.prod_eq_mul_prod_subtype_ne`,
`Fintype.prod_sum_type`), Mathlib.Algebra.BigOperators.Group.Finset.Defs
(`Equiv.prod_comp`), Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`Finset.sum_erase_add`, `Finset.sum_attach`), Mathlib.Algebra.BigOperators.Ring.Finset
(`Finset.mul_sum`), Mathlib.Algebra.Order.BigOperators.Group.Finset
(`Finset.sum_nonneg`, `Finset.sum_le_sum`), Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
(`Finset.prod_nonneg`, `Finset.prod_le_one₀`) and Mathlib.Logic.Equiv.Fin.Basic
(`finSuccAboveEquiv`).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

/-- The later rounds are the remaining rounds with the current round removed. -/
private def tailRounds {k : ℕ} (ν : Step k) :
    Remaining ν.next ≃ {q : Remaining ν.round // q ≠ ⟨ν.round, le_rfl⟩} where
  toFun q := ⟨ν.remaining q, fun h => (ne_of_gt (show ν.round < q.val from q.property))
    (congrArg Subtype.val h)⟩
  invFun q := ⟨q.val.val,
    (lt_of_le_of_ne q.val.property (fun h => q.property (Subtype.ext h.symm)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The factors before and after the current round enumerate its complement. -/
private def otherRounds {k : ℕ} (ν : Step k) :
    Past ν.round ⊕ Remaining ν.next ≃ {q : Fin k // q ≠ ν.round} where
  toFun := Sum.elim (fun q => ⟨q.val, ne_of_lt q.property⟩)
    (fun q => ⟨q.val, ne_of_gt (show ν.round < q.val from q.property)⟩)
  invFun q :=
    if h : q.val < ν.round then Sum.inl ⟨q.val, h⟩
    else Sum.inr ⟨q.val, (lt_of_le_of_ne (le_of_not_gt h) q.property.symm)⟩
  left_inv := by
    intro q
    rcases q with before | after
    · simp [before.property]
    · have h : ν.round ≤ after.val := le_of_lt (show ν.round < after.val from after.property)
      simp [not_lt_of_ge h]
  right_inv := by
    intro q
    dsimp only
    split <;> rfl

private def skipRound {k : ℕ} (ν : Step k) :
    Fin (k - 1) ≃ {q : Fin k // q ≠ ν.round} := by
  cases k with
  | zero => exact Fin.elim0 ν
  | succ k => exact finSuccAboveEquiv ν.round

variable {k M m B : ℕ} {ν : Step k}
  (S : State M m ν.round B) (a : Addresses k M m) (g : Grid S.shape (a ν.round) B)

private theorem gridValueFactor (x y : Fin B) :
    S.value a (g.cell x y) = columnFactor S a g y * remainder S a g x y := by
  let factor (q : Remaining ν.round) :=
    S.table q g.bucket y (a q.val (g.group.row x).val)
  let current : Remaining ν.round := ⟨ν.round, le_rfl⟩
  have htail := (tailRounds ν).prod_comp (fun q => factor q.val)
  change (∏ q : Remaining ν.next, factor (ν.remaining q)) =
    (∏ q : {q : Remaining ν.round // q ≠ current}, factor q.val) at htail
  have hprod : (∏ q, factor q) = factor current * ∏ q : Remaining ν.next, factor (ν.remaining q) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne factor current, ← htail]
  change S.multiplier g.bucket (g.group.row x) * (∏ q, factor q) = _
  rw [hprod, mul_left_comm]
  simp only [factor, current, RowGroup.row_address, columnFactor, remainder, Step.remaining]

private theorem privateSumBit (C : Finset (GridCell B)) (hbit : S.Bit) :
    0 ≤ privateSum S a g C ∧ privateSum S a g C ≤ (C.card : ℤ) := by
  have hterm (c : GridCell B) : 0 ≤ remainder S a g c.1 c.2 ∧ remainder S a g c.1 c.2 ≤ 1 := by
    let factor (q : Remaining ν.next) :=
      S.table (ν.remaining q) g.bucket c.2 (a q.val (g.group.row c.1).val)
    have hf (q : Remaining ν.next) : 0 ≤ factor q ∧ factor q ≤ 1 := by
      rcases hbit.2 (ν.remaining q) g.bucket c.2 (a q.val (g.group.row c.1).val) with h | h
      · simp [factor, h]
      · simp [factor, h]
    have hprod : 0 ≤ ∏ q, factor q := Finset.prod_nonneg fun q _ => (hf q).1
    have hone : (∏ q, factor q) ≤ 1 :=
      Finset.prod_le_one₀ (fun q _ => (hf q).1) (fun q _ => (hf q).2)
    change 0 ≤ S.multiplier g.bucket (g.group.row c.1) * (∏ q, factor q) ∧
      S.multiplier g.bucket (g.group.row c.1) * (∏ q, factor q) ≤ 1
    rcases hbit.1 g.bucket (g.group.row c.1) with h | h
    · simp [h]
    · simpa only [h, one_mul] using And.intro hprod hone
  refine ⟨Finset.sum_nonneg fun c _ => (hterm c).1, ?_⟩
  calc
    privateSum S a g C ≤ ∑ c ∈ C, (1 : ℤ) := Finset.sum_le_sum fun c _ => (hterm c).2
    _ = (C.card : ℤ) := by simp

private theorem privateSumProducts (C : Finset (GridCell B)) (X : Arrays k M m)
    (hmono : S.Monomial X) : PrivateSumMonomial S a g C X := by
  obtain ⟨column, hcolumn⟩ := hmono.1
  let rowFactors (c : ↥C) := hmono.2 g.bucket (g.group.row c.val.1)
  let earlier (c : ↥C) : Past ν.round → Fin m × Fin M := (rowFactors c).choose
  let entry (c : ↥C) : Past ν.round ⊕ Remaining ν.next → Fin k × Fin m × Fin M :=
    Sum.elim (fun q => (q.val, earlier c q))
      (fun q => (q.val, a q.val (g.group.row c.val.1).val, column g.bucket c.val.2))
  let index := (skipRound ν).trans (otherRounds ν).symm
  refine ⟨fun c i => entry c (index i), ?_⟩
  rw [privateSum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro c _
  let factor (q : Past ν.round ⊕ Remaining ν.next) :=
    X (entry c q).1 (entry c q).2.1 (entry c q).2.2
  change remainder S a g c.val.1 c.val.2 = ∏ i, factor (index i)
  rw [index.prod_comp, Fintype.prod_sum_type]
  unfold remainder
  rw [(rowFactors c).choose_spec]
  simp only [hcolumn, factor, entry, earlier, Sum.elim_inl, Sum.elim_inr, Step.remaining]

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear
open scoped BigOperators

theorem lem_matching_identity : Statements.lem_matching_identity := by
  intro k M m α _ s ν a S
  dsimp only
  intro g C _
  refine ⟨?_, privateSumBit S a g C, privateSumProducts S a g C⟩
  intro c hc
  rw [gridValueFactor, matchingValue, privateSum, ← Finset.mul_sum,
    ← Finset.sum_erase_add C (fun d => remainder S a g d.1 d.2) hc,
    mul_add, add_sub_cancel_left]

end Obfuscation

end
