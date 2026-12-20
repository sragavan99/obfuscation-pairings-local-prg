module

public import Obfuscation.Defs.Bilinear.Rebucket
public import Obfuscation.Lib.Bilinear.StateReduction
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Outside Lean: Mathlib.Algebra.Order.Floor.Div (`Nat.ceilDiv_eq_add_pred_div`,
`ceilDiv_le_iff_le_mul`), Mathlib.Logic.Equiv.Fin.Basic (`finProdFinEquiv`),
and Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_mul`).

Checks the segment count and the inverse of the nonpadding rebucket map.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

theorem ceilDiv_mul_le_add_pred (n B : ℕ) : (n ⌈/⌉ B) * B ≤ n + (B - 1) := by
  by_cases hB : B = 0
  · simp [hB]
  rw [Nat.ceilDiv_eq_add_pred_div, show n + B - 1 = n + (B - 1) by omega]
  exact Nat.div_mul_le_self _ _

namespace State

variable {k M m w B : ℕ} {ν : Fin k} (S : State M m ν w)

theorem rebucket_count (hB : 0 < B) :
    (S.rebucket hB).cellCount = B * (w ⌈/⌉ B) * S.shape.rowBucketCount := by
  change B * (∑ h : S.shape.History, (S.shape.rows h).card *
    (S.shape.buckets h * (w ⌈/⌉ B))) = _
  simp only [← Nat.mul_assoc, ← Finset.sum_mul, Shape.rowBucketCount]
  ac_rfl

theorem rebucket_value (hB : 0 < B) (a : Addresses k M m) (c : (S.rebucket hB).Cell) :
    (S.rebucket hB).value a c = S.value a (S.rebucketCell hB c) := rfl

theorem rebucketColumn_val_of_not_padding (hB : 0 < B) (c : (S.rebucket hB).Cell)
    (hc : ¬ S.rebucketPadding hB c) :
    (S.rebucketCell hB c).column.val = c.bucket.2.modNat.val * B + c.column.val := by
  have hc' : c.bucket.2.modNat.val * B + c.column.val < w := Nat.lt_of_not_ge hc
  simp [State.rebucketCell, rebucketColumn, hc']

theorem rebucketCell_bijective (hB : 0 < B) :
    Function.Bijective (fun c : {c : (S.rebucket hB).Cell // ¬ S.rebucketPadding hB c} =>
      S.rebucketCell hB c.val) := by
  constructor
  · intro c d h
    have hc := S.rebucketColumn_val_of_not_padding hB c.val c.property
    have hd := S.rebucketColumn_val_of_not_padding hB d.val d.property
    have hcol := congrArg (fun y : S.Cell => y.column.val) h
    rw [hc, hd] at hcol
    have hmod : c.val.bucket.2.modNat.val = d.val.bucket.2.modNat.val := by
      have he := congrArg (· / B) hcol
      rwa [Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt c.val.column.isLt,
        Nat.add_zero, Nat.mul_comm _ B, Nat.mul_add_div hB,
        Nat.div_eq_of_lt d.val.column.isLt, Nat.add_zero] at he
    have hdiv : c.val.bucket.2.divNat.val = d.val.bucket.2.divNat.val :=
      congrArg (fun y : S.Cell => y.bucket.2.val) h
    have hplace : c.val.column.val = d.val.column.val := by
      rw [hmod, Nat.add_left_cancel_iff] at hcol
      exact hcol
    apply Subtype.ext
    exact Shape.cell_eq_of_coordinates (congrArg (fun y : S.Cell => y.bucket.1.val) h)
      (by simpa only [Fin.divNat, Fin.modNat, Nat.div_add_mod] using
        congrArg₂ (fun q r => (w ⌈/⌉ B) * q + r) hdiv hmod)
      (congrArg (fun y : S.Cell => y.row.val) h) hplace
  · intro c
    have hwidth : w ≤ B * (w ⌈/⌉ B) := (ceilDiv_le_iff_le_mul hB).mp le_rfl
    let z : Fin (w ⌈/⌉ B) :=
      ⟨c.column.val / B, (Nat.div_lt_iff_lt_mul hB).mpr
        (c.column.isLt.trans_le (by simpa [Nat.mul_comm] using hwidth))⟩
    let x : Fin B := ⟨c.column.val % B, Nat.mod_lt _ hB⟩
    let e : Fin (S.shape.buckets c.bucket.1) × Fin (w ⌈/⌉ B) ≃
        Fin ((S.shape.buckets c.bucket.1) * (w ⌈/⌉ B)) := finProdFinEquiv
    let d : (S.rebucket hB).Cell := ⟨⟨c.bucket.1, e (c.bucket.2, z)⟩, c.row, x⟩
    have hz : d.bucket.2.modNat = z := congrArg Prod.snd (e.symm_apply_apply (c.bucket.2, z))
    have hb : d.bucket.2.divNat = c.bucket.2 :=
      congrArg Prod.fst (e.symm_apply_apply (c.bucket.2, z))
    have hval : d.bucket.2.modNat.val * B + d.column.val = c.column.val := by
      rw [hz]
      exact (Nat.mul_comm _ _).symm ▸ Nat.div_add_mod c.column.val B
    have hpad : ¬ S.rebucketPadding hB d := by
      change ¬ w ≤ d.bucket.2.modNat.val * B + d.column.val
      rw [hval]
      exact Nat.not_le_of_lt c.column.isLt
    refine ⟨⟨d, hpad⟩, Shape.cell_eq_of_coordinates rfl (congrArg Fin.val hb) rfl ?_⟩
    exact (S.rebucketColumn_val_of_not_padding hB d hpad).trans hval

theorem root_count (hk : 0 < k) (hM : 0 < M) (X : Arrays k M m) :
    (State.root hk hM X).cellCount = M ^ 2 := by
  simp [State.root, Shape.cellCount, Shape.rowBucketCount, pow_two]

theorem root_value (hk : 0 < k) (hM : 0 < M) (X : Arrays k M m)
    (a : Addresses k M m) (c : (State.root hk hM X).Cell) :
    (State.root hk hM X).value a c = arrayProduct a X c.row.val c.column := by
  simp only [State.value, State.root, one_mul, arrayProduct]
  exact Fintype.prod_equiv
    (Equiv.subtypeUnivEquiv fun q : Fin k => Fin.le_iff_val_le_val.mpr (Nat.zero_le q.val))
    _ _ (fun _ => rfl)

end State

end Obfuscation.Bilinear

end
