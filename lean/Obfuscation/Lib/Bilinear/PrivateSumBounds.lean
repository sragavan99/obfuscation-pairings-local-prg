module

public import Obfuscation.Lib.Bilinear.PartitionStructure
public import Obfuscation.Defs.Bilinear.RowGroups

/-!
Outside Lean: Mathlib's ordered finite sum and finite product lemmas (`Finset.sum_nonneg`,
`Finset.sum_le_sum`, `Finset.prod_nonneg`, `Finset.prod_le_one₀`).

Checks that each private sum of bit-valued remainders lies in the matching's cardinality bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m B : ℕ} {ν : Step k}

private theorem bit_bounds {x : ℤ} (hx : IsBit x) : 0 ≤ x ∧ x ≤ 1 := by
  rcases hx with rfl | rfl <;> decide

theorem privateSum_bounds (S : State M m ν.round B) (hBit : S.Bit) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (C : Finset (GridCell B)) :
    0 ≤ privateSum S a g C ∧ privateSum S a g C ≤ (C.card : ℤ) := by
  have term (x y : Fin B) : 0 ≤ remainder S a g x y ∧ remainder S a g x y ≤ 1 := by
    let table (q : Remaining ν.next) := S.table (ν.remaining q) g.bucket y (a q.val (g.group.row x).val)
    have hTable (q : Remaining ν.next) := bit_bounds (hBit.2 (ν.remaining q) g.bucket y (a q.val (g.group.row x).val))
    have hProd : 0 ≤ ∏ q, table q := Finset.prod_nonneg fun q _ => (hTable q).1
    have hOne : (∏ q, table q) ≤ 1 := Finset.prod_le_one₀ (fun q _ => (hTable q).1) fun q _ => (hTable q).2
    have hMul := bit_bounds (hBit.1 g.bucket (g.group.row x))
    change 0 ≤ S.multiplier g.bucket (g.group.row x) * (∏ q, table q) ∧
      S.multiplier g.bucket (g.group.row x) * (∏ q, table q) ≤ 1
    exact ⟨mul_nonneg hMul.1 hProd, by simpa using mul_le_mul hMul.2 hOne hProd (show (0 : ℤ) ≤ 1 by decide)⟩
  refine ⟨Finset.sum_nonneg (fun c _ => (term c.1 c.2).1), ?_⟩
  calc
    _ ≤ ∑ _c ∈ C, (1 : ℤ) := Finset.sum_le_sum fun c _ => (term c.1 c.2).2
    _ = (C.card : ℤ) := by simp

theorem privateSum_matching_bounds {r : ℕ} (hr : 0 < r) (S : State M m ν.round B) (hBit : S.Bit)
    (a : Addresses k M m) (g : Grid S.shape (a ν.round) B) (C : ↥(partition B r).matchings) :
    0 ≤ privateSum S a g C.val ∧ privateSum S a g C.val ≤ (r : ℤ) := by
  have hb := privateSum_bounds S hBit a g C.val
  exact ⟨hb.1, hb.2.trans (Int.ofNat_le.mpr (partition_matching_card_le hr C.property))⟩

end Obfuscation.Bilinear

end
