module

public import Obfuscation.Defs.QuadSimulation
public import CslibFrontier.Crypto.Game.CloseTo
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability Cslib.Crypto
open scoped NNReal

private theorem card_nonsingular_matrix_three (K : Type) [Field K] [Fintype K] :
    Nat.card { A : Matrix (Fin 3) (Fin 3) K // A.det ≠ 0 } =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) *
        (Fintype.card K ^ 3 - Fintype.card K ^ 2) := by
  let e : { A : Matrix (Fin 3) (Fin 3) K // A.det ≠ 0 } ≃ GL (Fin 3) K :=
    { toFun := fun A => Matrix.GeneralLinearGroup.mkOfDetNeZero A.val A.property
      invFun := fun A => ⟨A.val, (Matrix.isUnit_det_of_invertible A.val).ne_zero⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Units.ext rfl }
  rw [Nat.card_congr e, Matrix.card_GL_field, Fin.prod_univ_three]
  simp

/-- The proportion of singular three-by-three matrices over a finite field is at most
the reciprocal of the field size minus one. -/
theorem uniformMatrixThree_singular_ratio (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    let bad := (Finset.univ : Finset (Matrix (Fin 3) (Fin 3) K)).filter (fun A => A.det = 0)
    (bad.card : ℝ≥0) / Fintype.card (Matrix (Fin 3) (Fin 3) K) ≤
      1 / ((Fintype.card K : ℝ≥0) - 1) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hmat : Fintype.card (Matrix (Fin 3) (Fin 3) K) = q ^ 9 := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
    simp [q, Nat.card_eq_fintype_card]
  let bad := (Finset.univ : Finset (Matrix (Fin 3) (Fin 3) K)).filter (fun A => A.det = 0)
  have hcount : bad.card + (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) = q ^ 9 := by
    rw [← hmat, ← card_nonsingular_matrix_three K, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not (fun A : Matrix (Fin 3) (Fin 3) K => A.det = 0)
  have hq₃ : q ^ 3 = q ^ 2 * q := pow_succ _ _
  have hq₁ : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hq₂ : q ≤ q ^ 3 := by
    rw [hq₃]
    exact Nat.le_mul_of_pos_left q (by positivity)
  have hq₂' : q ^ 2 ≤ q ^ 3 := by
    rw [hq₃]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hcountR : (bad.card : ℝ) + ((q : ℝ) ^ 3 - 1) * ((q : ℝ) ^ 3 - q) *
      ((q : ℝ) ^ 3 - (q : ℝ) ^ 2) = (q : ℝ) ^ 9 := by
    exact_mod_cast hcount
  have hpos : (1 : ℝ) < q := by exact_mod_cast hq
  have hnonneg : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
  have hbound : (bad.card : ℝ) ≤ (q : ℝ) ^ 8 + (q : ℝ) ^ 7 + (q : ℝ) ^ 6 := by
    have h := mul_nonneg (pow_nonneg hnonneg 3)
      (sub_nonneg.mpr (show (1 : ℝ) ≤ (q : ℝ) ^ 3 by exact_mod_cast hq₁))
    nlinarith only [hcountR, h, pow_nonneg hnonneg 5, pow_nonneg hnonneg 4]
  change (bad.card : ℝ≥0) / Fintype.card (Matrix (Fin 3) (Fin 3) K) ≤ 1 / ((q : ℝ≥0) - 1)
  apply NNReal.coe_le_coe.mp
  rw [hmat, NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub (by exact_mod_cast hq.le)]
  push_cast
  refine (div_le_div_of_nonneg_right hbound (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith only [pow_nonneg hnonneg 6]

/-- Averaging two games over a common uniform square matrix costs at most one
singularity charge if their continuations agree for every invertible matrix. -/
theorem uniformMatrixThree_advantage_le {K : Type} [Field K] [Fintype K]
    (g₁ g₂ : Matrix (Fin 3) (Fin 3) K → Game)
    (hagree : ∀ A, A.det ≠ 0 → g₁ A = g₂ A) :
    Game.advantage ((PMF.uniformOfFintype _).bind g₁) ((PMF.uniformOfFintype _).bind g₂) ≤
      1 / ((Fintype.card K : ℝ≥0) - 1) := by
  classical
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le
    (Finset.univ.filter (fun A : Matrix (Fin 3) (Fin 3) K => A.det = 0)) g₁ g₂ ?_).trans ?_
  · intro A hA
    apply hagree
    simpa using hA
  · exact uniformMatrixThree_singular_ratio K

/-- The least order among the descriptions actually sampled by setup. -/
theorem quadMinOrder_exists (P : def_pairing) (κ : ℕ) :
    ∃ d ∈ (P.setup κ).support, P.order κ d = quadMinOrder P κ := by
  classical
  unfold quadMinOrder
  exact Nat.find_spec (p := fun q => ∃ d ∈ (P.setup κ).support, P.order κ d = q) _

theorem quadMinOrder_le (P : def_pairing) (κ : ℕ) {d : P.Desc κ}
    (hd : d ∈ (P.setup κ).support) : quadMinOrder P κ ≤ P.order κ d := by
  classical
  unfold quadMinOrder
  exact Nat.find_min' _ ⟨d, hd, rfl⟩

theorem quadMinOrder_ge_two (P : def_pairing) (κ : ℕ) : 2 ≤ quadMinOrder P κ := by
  obtain ⟨d, _, hd⟩ := quadMinOrder_exists P κ
  rw [← hd]
  exact (P.orderFloor_ge_two κ).trans (P.orderFloor_le κ d)

theorem quadSingularSlack_ge_supported (P : def_pairing) (κ : ℕ) {d : P.Desc κ}
    (hd : d ∈ (P.setup κ).support) :
    1 / ((P.order κ d : ℝ≥0) - 1) ≤ quadSingularSlack P κ := by
  unfold quadSingularSlack
  apply one_div_le_one_div_of_le
  · exact tsub_pos_of_lt (by exact_mod_cast Nat.lt_of_succ_le (quadMinOrder_ge_two P κ))
  · exact tsub_le_tsub_right (by exact_mod_cast quadMinOrder_le P κ hd) _

end Obfuscation

end
