module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Fin (`Fin.sum_univ_succ`),
Mathlib.Algebra.Order.BigOperators.Group.Finset (`Finset.single_le_sum`).

The frozen list recursion yields the weight inequalities and the schedule's
admissibility independently of the branch test and population bounds.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem weightAt_eq_head (k len i : ℕ) (hi : i < len) :
    ((Theorem.descentWeights k len)[i]?).getD 0 =
      (Theorem.descentWeights k (len - i)).headD 0 := by
  match len, i with
  | 0, _ => omega
  | 1, 0 => rfl
  | len + 2, 0 => rfl
  | 1, i + 1 => omega
  | len + 2, i + 1 =>
    rw [Theorem.descentWeights, List.getElem?_cons_succ,
      weightAt_eq_head k (len + 1) i (by omega)]
    rw [show len + 1 - i = len + 2 - (i + 1) by omega]

private theorem constructionWeight_eq_head {k : ℕ} (ν : Fin k) :
    constructionWeight ν = (Theorem.descentWeights k (k - ν.val)).headD 0 :=
  weightAt_eq_head k k ν.val ν.isLt

private theorem headWeight_lower (k len : ℕ) (h : 0 < len) :
    3 ^ (k - len) ≤ (Theorem.descentWeights k len).headD 0 := by
  match len with
  | 0 => omega
  | 1 => exact le_rfl
  | len + 2 =>
    rw [Theorem.descentWeights, List.headD_cons]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans (le_max_left _ _)

theorem constructionWeight_lower {k : ℕ} (ν : Fin k) :
    3 ^ ν.val ≤ constructionWeight ν := by
  rw [constructionWeight_eq_head]
  have h := headWeight_lower k (k - ν.val) (by have := ν.isLt; omega)
  simpa [Nat.sub_sub_self (Nat.le_of_lt ν.isLt)] using h

theorem constructionWeight_last {k : ℕ} (hk : 0 < k) :
    constructionWeight (lastRound hk) = 3 ^ (k - 1) := by
  rw [constructionWeight_eq_head]
  have h : k - (lastRound hk).val = 1 := by
    change k - (k - 1) = 1
    omega
  rw [h]
  rfl

theorem constructionWeight_step {k : ℕ} (ν : Step k) :
    constructionWeight ν.round =
      max (128 * 3 ^ ν.val) (64 * (constructionWeight ν.next - 2 * 3 ^ ν.val)) := by
  rw [constructionWeight_eq_head, constructionWeight_eq_head]
  have h : 2 ≤ k - ν.val := by have := ν.isLt; omega
  obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le h
  change (Theorem.descentWeights k (k - ν.val)).headD 0 =
    max (128 * 3 ^ ν.val) (64 * ((Theorem.descentWeights k (k - (ν.val + 1))).headD 0 - 2 * 3 ^ ν.val))
  rw [show k - ν.val = len + 2 by omega, show k - (ν.val + 1) = len + 1 by omega,
    Theorem.descentWeights, List.headD_cons, show k - (len + 2) = ν.val by
      have := ν.isLt
      omega]

theorem constructionWeight_step_lower {k : ℕ} (ν : Step k) :
    128 * 3 ^ ν.val ≤ constructionWeight ν.round :=
  (le_max_left _ _).trans_eq (constructionWeight_step ν).symm

theorem constructionWeight_step_difference {k : ℕ} (ν : Step k) :
    (64 : ℝ) * ((constructionWeight ν.next : ℝ) - 2 * (3 : ℝ) ^ ν.val) ≤
      constructionWeight ν.round := by
  have hnext := constructionWeight_lower ν.next
  change 3 ^ (ν.val + 1) ≤ constructionWeight ν.next at hnext
  rw [pow_succ] at hnext
  have hsub : 2 * 3 ^ ν.val ≤ constructionWeight ν.next := by omega
  have h : 64 * (constructionWeight ν.next - 2 * 3 ^ ν.val) ≤ constructionWeight ν.round :=
    (le_max_right _ _).trans_eq (constructionWeight_step ν).symm
  have hcast : (↑(64 * (constructionWeight ν.next - 2 * 3 ^ ν.val) : ℕ) : ℝ) ≤
      constructionWeight ν.round := by exact_mod_cast h
  push_cast [Nat.cast_sub hsub] at hcast
  exact hcast

theorem constructionWeight_step_ratio {k : ℕ} (ν : Step k) :
    (64 / 3 : ℝ) * constructionWeight ν.next ≤ (constructionWeight ν.round : ℝ) := by
  have hnext : (3 : ℝ) ^ (ν.val + 1) ≤ constructionWeight ν.next := by
    exact_mod_cast (show 3 ^ (ν.val + 1) ≤ constructionWeight ν.next from constructionWeight_lower ν.next)
  rw [pow_succ] at hnext
  linarith [constructionWeight_step_difference ν]

private theorem weightList_sum (k len : ℕ) :
    (∑ i : Fin len, ((Theorem.descentWeights k len)[i.val]?).getD 0) =
      (Theorem.descentWeights k len).sum := by
  match len with
  | 0 => simp [Theorem.descentWeights]
  | 1 => simp [Theorem.descentWeights]
  | len + 2 =>
    rw [Theorem.descentWeights, Fin.sum_univ_succ, List.sum_cons]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some, Fin.val_succ,
      List.getElem?_cons_succ]
    rw [weightList_sum k (len + 1)]

theorem constructionWeight_sum (k : ℕ) :
    (∑ ν : Fin k, constructionWeight ν) = constructionWeightTotal k :=
  weightList_sum k k

variable {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α)

theorem constructionBeta_sum : (∑ ν : Fin k, (constructionSchedule hk hα).beta ν) = α := by
  change (∑ ν : Fin k, (α / (constructionWeightTotal k : ℝ)) * (constructionWeight ν : ℝ)) = α
  rw [← Finset.mul_sum, ← Nat.cast_sum, constructionWeight_sum, div_mul_cancel₀]
  exact_mod_cast (constructionWeightTotal_pos hk).ne'

theorem constructionBeta_le (ν : Fin k) : (constructionSchedule hk hα).beta ν ≤ α := by
  exact (Finset.single_le_sum
    (fun i _ => (constructionSchedule hk hα).beta_nonneg i) (Finset.mem_univ ν)).trans_eq
    (constructionBeta_sum hk hα)

theorem constructionBeta_step (ν : Step k) :
    (constructionSchedule hk hα).beta ν.next < (constructionSchedule hk hα).beta ν.round := by
  have hnext : (0 : ℝ) < constructionWeight ν.next := by
    exact_mod_cast (pow_pos (by decide : (0 : ℕ) < 3) (ν.val + 1)).trans_le
      (constructionWeight_lower ν.next)
  have h : (constructionWeight ν.next : ℝ) < constructionWeight ν.round := by
    linarith [constructionWeight_step_ratio ν]
  exact mul_lt_mul_of_pos_left h (constructionSchedule hk hα).gamma_pos

theorem constructionRho_le (ν : Step k) :
    (constructionSchedule hk hα).rho ν ≤ (constructionSchedule hk hα).beta ν.round / 64 := by
  have h : (128 : ℝ) * (3 : ℝ) ^ ν.val ≤ constructionWeight ν.round := by
    exact_mod_cast constructionWeight_step_lower ν
  let s := constructionSchedule hk hα
  change 2 * s.gamma * (3 : ℝ) ^ ν.val ≤ s.gamma * constructionWeight ν.round / 64
  linarith [mul_le_mul_of_nonneg_left h s.gamma_pos.le]

theorem constructionAdmissible (hα₁ : α < 1) : (constructionSchedule hk hα).Admissible := by
  refine ⟨fun ν _ => (constructionBeta_le hk hα ν).trans hα₁.le, fun ν => ⟨?_, ?_⟩⟩
  · exact (constructionBeta_step hk hα ν).le
  · have h := constructionBeta_le hk hα ν.round
    exact (constructionRho_le hk hα ν).trans (by linarith)

theorem constructionBeta_tail (ν : Fin k) :
    α - (constructionSchedule hk hα).betaBefore ν =
      ∑ q ∈ Finset.univ.filter (fun q : Fin k => ν ≤ q), (constructionSchedule hk hα).beta q := by
  let s := constructionSchedule hk hα
  have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun q => q < ν) s.beta
  rw [constructionBeta_sum hk hα] at h
  simp only [not_lt] at h
  unfold Schedule.betaBefore
  linarith

theorem constructionBeta_last :
    (constructionSchedule hk hα).beta (lastRound hk) =
      (3 : ℝ) ^ (k - 1) * (constructionSchedule hk hα).gamma := by
  let s := constructionSchedule hk hα
  change s.gamma * (constructionWeight (lastRound hk) : ℝ) = (3 : ℝ) ^ (k - 1) * s.gamma
  rw [constructionWeight_last, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

theorem constructionBeta_tail_last :
    α - (constructionSchedule hk hα).betaBefore (lastRound hk) =
      (constructionSchedule hk hα).beta (lastRound hk) := by
  have hfilter : Finset.univ.filter (fun q : Fin k => lastRound hk ≤ q) = {lastRound hk} := by
    ext q
    simp [Fin.le_def, Fin.ext_iff, lastRound]
    have := q.isLt
    omega
  rw [constructionBeta_tail, hfilter, Finset.sum_singleton]

theorem construction_notDirect_iff {M : ℕ} (hM : 0 < M) :
    ¬ Direct M hk hα ↔
      (2 : ℝ) * k ≤ (M : ℝ) ^ ((3 : ℝ) ^ (k - 1) * (constructionSchedule hk hα).gamma) := by
  let x := (3 : ℝ) ^ (k - 1) * (constructionSchedule hk hα).gamma
  have hbase : (0 : ℝ) < M := by exact_mod_cast hM
  unfold Direct
  rw [not_lt, constructionBeta_tail_last, constructionBeta_last, Real.rpow_neg hbase.le,
    ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hbase _)]
  change (k : ℝ) ≤ 1 / 2 * (M : ℝ) ^ x ↔ 2 * k ≤ (M : ℝ) ^ x
  constructor <;> intro h <;> linarith

end Obfuscation.Bilinear

end
