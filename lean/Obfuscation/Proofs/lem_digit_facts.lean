module

public import Obfuscation.Statements.lem_digit_facts
public import Obfuscation.Lib.Bilinear.ConstructionWeights
public import Obfuscation.Lib.Bilinear.Floors

/-!
Outside Lean: Mathlib.Data.Nat.Log (`Nat.clog_pos`, `Nat.pow_lt_of_lt_clog`,
`Nat.clog_mono`) and Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_mul`).

Proof of `lem_digit_facts`. The group-order bounds compare powers of two
to obtain the strict lower bound on the first encoding length.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

theorem lem_digit_facts : Statements.lem_digit_facts := by
  intro k M m α c _
  have hA := constructionAdmissible c.setup.rounds_pos c.setup.alpha_pos c.setup.alpha_lt_one
  refine ⟨hA, fun _ _ _ _ _ ν _ _ => ?_⟩
  let r := c.schedule.r M ν
  let e := digitExponent r
  let D := digitBase r
  let L := payloadLength c.encodingLength₁ c.encodingLength₂
  change 2 ≤ D ∧ D ^ 2 ≤ 4 * r ∧ (D : ℝ) ≤ 2 * (M : ℝ) ^ (c.schedule.rho ν / 2) ∧
    2 * e < L ∧ L ≤ listFactor c.encodingLength₁ c.encodingLength₂
  have hr := c.schedule.r_pos M ν
  have hM := c.setup.rows_pos
  have he : 0 < e := Nat.clog_pos (by decide) (by omega)
  have hD : 2 ≤ D := by
    change 2 ^ 1 ≤ 2 ^ e
    exact Nat.pow_le_pow_right (by decide) he
  have hpow : 4 ^ (e - 1) ≤ r := by
    have h := Nat.pow_lt_of_lt_clog (b := 4) (x := r + 1) (show e - 1 < e by omega)
    omega
  have hsq : D ^ 2 ≤ 4 * r := calc
    D ^ 2 = 4 ^ e := by
      change (2 ^ e) ^ 2 = 4 ^ e
      rw [← pow_mul, mul_comm e 2, pow_mul]
      rfl
    _ = 4 * 4 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
    _ ≤ 4 * r := Nat.mul_le_mul_left _ hpow
  have hreal : (D : ℝ) ≤ 2 * (M : ℝ) ^ (c.schedule.rho ν / 2) := by
    have hsq' : (D : ℝ) ^ 2 ≤ 4 * (r : ℝ) := by exact_mod_cast hsq
    have hp : ((M : ℝ) ^ (c.schedule.rho ν / 2)) ^ 2 = (M : ℝ) ^ c.schedule.rho ν := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hbound := (c.schedule.r_bounds hM ν).2
    have hnonneg : 0 ≤ 2 * (M : ℝ) ^ (c.schedule.rho ν / 2) := by positivity
    refine (sq_le_sq₀ (Nat.cast_nonneg D) hnonneg).1 ?_
    rw [mul_pow, hp]
    linarith
  have hecap : e ≤ Nat.clog 2 (2 * M + 2) :=
    Nat.clog_mono (by decide) (by decide)
      (show r + 1 ≤ 2 * M + 2 by have := c.schedule.r_le hM hA ν; omega)
  have horder := c.groupOrder_payload_bounds (firstRound c.setup.rounds_pos)
  have hencoding : Nat.clog 2 (2 * M + 2) < c.encodingLength₁ := by
    have hexponents :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).1 (horder.1.trans_lt horder.2)
    omega
  have hdigitEncoding := hecap.trans_lt hencoding
  refine ⟨hD, hsq, hreal, ?_, le_rfl⟩
  change 2 * e < 1 + 2 * (c.encodingLength₂ + 2 * c.encodingLength₁ + 3)
  omega

end Obfuscation

end
