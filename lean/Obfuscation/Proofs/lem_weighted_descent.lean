module

public import Obfuscation.Statements.lem_weighted_descent
public import Obfuscation.Lib.Bilinear.WeightedCellFacts
public import Obfuscation.Lib.Bilinear.ForestPopulation
public import Obfuscation.Lib.Bilinear.PartitionStructure
public import Obfuscation.Lib.Bilinear.LayerCounting

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Fin (`Fin.sum_univ_succ`),
Mathlib.Algebra.BigOperators.Ring.Finset
(`Fintype.sum_mul_sum`), and Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`Finset.sum_mul`, `Finset.mul_sum`).

Checks `lem_weighted_descent`. The common shape retains precisely one cell
per grid position. The weighted identity sums the bits in each of the two
weights independently.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem intBit_isBit' (x j : ℕ) : IsBit (intBit x j) := by
  unfold intBit IsBit
  split <;> simp

private theorem mul_isBit {x y : ℤ} (hx : IsBit x) (hy : IsBit y) : IsBit (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [IsBit]

private theorem weighted_child_bit {k M m n : ℕ} (s : Schedule k) (ν : Step k)
    (a : Addresses k M m) (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) (W : WeightInvocation s ν a S.shape n)
    (i j : Fin n) (hbit : S.Bit) : (weightedChild s ν a S hdiv W i j).Bit := by
  constructor
  · intro b row
    exact mul_isBit (hbit.1 _ _) (intBit_isBit' _ _)
  · intro q b y addr
    change IsBit (if q.val = ν.next then _ * _ else _)
    split
    · exact mul_isBit (hbit.2 _ _ _ _) (intBit_isBit' _ _)
    · exact hbit.2 _ _ _ _

theorem intBit_expansion {n : ℕ} (x : Fin (2 ^ n)) :
    (∑ j : Fin n, (2 : ℤ) ^ j.val * intBit x.val j.val) = x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y : Fin (2 ^ n) := ⟨x.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by simpa only [pow_succ] using x.isLt)⟩
    rw [Fin.sum_univ_succ]
    change (2 : ℤ)^0 * intBit x.val 0 + (∑ j : Fin n, (2 : ℤ)^j.succ.val *
      intBit x.val j.succ.val) = _
    have ht : intBit x.val 0 = (x.val % 2 : ℕ) := by
      rcases Nat.mod_two_eq_zero_or_one x.val with h | h
      · simp [intBit, Nat.testBit_zero, h]
      · simp [intBit, Nat.testBit_zero, h]
    have hshift (j : Fin n) : (2 : ℤ)^j.succ.val * intBit x.val j.succ.val =
        ((2 : ℤ)^j.val * intBit y.val j.val) * 2 := by
      have hb : intBit x.val j.succ.val = intBit y.val j.val :=
        congrArg (fun b : Bool => if b then (1 : ℤ) else 0) (Nat.testBit_succ x.val j.val)
      rw [hb, Fin.val_succ, pow_succ]
      ac_rfl
    simp_rw [pow_zero, one_mul, ht, hshift, ← Finset.sum_mul, ih y]
    have hd := Nat.mod_add_div x.val 2
    change (↑(x.val % 2) : ℤ) + ↑(x.val / 2) * 2 = x.val
    exact_mod_cast (by simpa only [Nat.mul_comm] using hd : x.val % 2 + x.val / 2 * 2 = x.val)

theorem weightedEquation_actual {k M m n : ℕ} (s : Schedule k) (ν : Step k)
    (a : Addresses k M m) (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) (W : WeightInvocation s ν a S.shape n) :
    WeightedEquation s ν a S hdiv W := by
  intro g C
  unfold weightedSum
  let φ := W.grid g
  let ψ := W.matching C
  let v := privateSum S a g C.val
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) ^ (i.val + j.val) *
        (intBit φ.val i.val * intBit ψ.val j.val * v) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      change _ = _ * (∑ c ∈ C.val, remainder S a g c.1 c.2)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨target, htarget⟩ := weightedCell_total hdiv g c
      change (weightedCellUsing S.shape (a ν.round) hdiv g c).elim 0
        ((weightedChildUsing ν a S (roundPartition s ν) (s.B_pos M ν.next) hdiv W i j).value a) = _
      rw [htarget]
      change (weightedChildUsing ν a S (roundPartition s ν) (s.B_pos M ν.next) hdiv W i j).value a
        target = _
      rw [weightedCell_value ν a S _ _ hdiv W i j g c target htarget]
      rw [Weights.cellWeight, partition_matchingAt_of_mem hc]
      rfl
    _ = (∑ i : Fin n, (2 : ℤ) ^ i.val * intBit φ.val i.val) *
        (∑ j : Fin n, (2 : ℤ) ^ j.val * intBit ψ.val j.val) * v := by
      rw [Fintype.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ac_rfl
    _ = _ := by rw [intBit_expansion, intBit_expansion]

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem lem_weighted_descent : Statements.lem_weighted_descent := by
  intro k M m α _ s ν a S _ hbit hdiv n _ W
  refine ⟨weightedCell_total hdiv, ?_, weightedEquation_actual s ν a S hdiv W⟩
  intro i j
  refine ⟨Shape.reduced_reduce _, weighted_child_bit s ν a S hdiv W i j hbit,
    fun hPop => (weightedChild_invariants s ν a S hdiv W i j hbit hPop).2.2, rfl, ?_, ?_⟩
  · exact weightedShape_cellCount S.shape (a ν.round) hdiv
  · exact (weightedShape_cellCount S.shape (a ν.round) hdiv).trans_le
      (gridCount_mul_sq_le s ν a S.shape)

end Obfuscation

end
