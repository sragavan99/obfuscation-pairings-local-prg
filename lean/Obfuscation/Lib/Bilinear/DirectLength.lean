module

public import Obfuscation.Defs.Bilinear.ConstructionDecoding
import Obfuscation.Proofs.lem_schedule

/-!
Outside Lean: Mathlib's `Finset.sum_ite_eq`, `Real.rpow_mul`,
`Real.rpow_add`, `Real.rpow_lt_rpow_iff`, and `Real.rpow_le_rpow_of_exponent_le`.
Uses Lean's `List.length_flatMap` and `List.length_ofFn`.

Checks the actual padded direct-list total and its bound in lem:list-length
and cor:descents.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)

theorem totalLengthConstant_le (k : ℕ) : totalLengthConstant k ≤ 2 * k * (k + 250) := by
  have base : 2 * k ^ 2 + 500 * k = 2 * k * (k + 250) := by ring
  unfold totalLengthConstant
  omega

private theorem twoMul_le_totalLengthConstant (hk : 0 < k) : 2 * k ≤ totalLengthConstant k := by
  have lower : 498 ≤ 498 * k := by simpa using Nat.mul_le_mul_left 498 hk
  unfold totalLengthConstant
  omega

theorem ConstructionInputs.directListTotal_le (X : c.RootArrays) :
    c.directListTotal X ≤ c.rootCount * M ^ 2 + 6 * k := by
  let first := firstRound c.setup.rounds_pos
  have unpaddedLength :
      ((List.finRange c.rootCount).flatMap fun root =>
        (List.finRange M).flatMap fun i =>
          List.ofFn fun j : Fin M => arrayProduct (c.rootAddresses root) (X root) i j).length =
        c.rootCount * M ^ 2 := by
    simp [List.length_flatMap, pow_two]
  have perLevel (t : Fin k) : (c.directLists X t).1.length + (c.directLists X t).2.length ≤
      (if t = first then c.rootCount * M ^ 2 else 0) + 6 := by
    by_cases choose : t = first
    · subst t
      have hfirst : first.val = 0 := rfl
      simp only [ConstructionInputs.directLists, hfirst, ↓reduceIte, padListToThree,
        List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        unpaddedLength]
      omega
    · have ht : t.val ≠ 0 := fun hz => choose (Fin.ext hz)
      simp [ConstructionInputs.directLists, ht, choose, padListToThree]
  calc
    _ ≤ ∑ t : Fin k, ((if t = first then c.rootCount * M ^ 2 else 0) + 6) :=
      Finset.sum_le_sum fun t _ => perLevel t
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Nat.mul_comm]

theorem ConstructionInputs.directLengthBound_of_direct (X : c.RootArrays) (direct : c.direct) :
    c.directLengthBound X := by
  refine ⟨c.directListTotal_le X, ?_⟩
  let power : ℝ := (3 : ℝ) ^ (k - 1)
  have hp : 0 < power := by dsimp [power]; positivity
  have hM : (0 : ℝ) < M := by exact_mod_cast c.setup.rows_pos
  have hroot : (0 : ℝ) < c.rootCount := by
    exact_mod_cast Nat.mul_pos c.templateCount_pos (pow_pos (by decide : 0 < (2 : ℕ)) k)
  have small : (M : ℝ) ^ (power * c.schedule.gamma) < 2 * k := by
    apply lt_of_not_ge
    intro large
    exact (Obfuscation.lem_schedule k M m α c.setup).2.2.2.2.1.mpr large direct
  have smallRoot : (M : ℝ) ^ c.schedule.gamma < (2 * (k : ℝ)) ^ (1 / power) := by
    have he : 0 < 1 / power := one_div_pos.mpr hp
    have h := (Real.rpow_lt_rpow_iff (by positivity) (by positivity) he).2 small
    rw [← Real.rpow_mul hM.le] at h
    convert h using 2
    field_simp
  have eqM : (M : ℝ) ^ c.schedule.gamma * (M : ℝ) ^ (2 - c.schedule.gamma) =
      (M : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_add hM, show c.schedule.gamma + (2 - c.schedule.gamma) = 2 by ring, Real.rpow_two]
  push_cast
  apply add_lt_add_left
  rw [← eqM]
  calc
    _ < (c.rootCount : ℝ) * ((2 * (k : ℝ)) ^ (1 / power) * (M : ℝ) ^ (2 - c.schedule.gamma)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right smallRoot (Real.rpow_pos_of_pos hM _)) hroot
    _ = _ := by ring

theorem ConstructionInputs.directListTotal_le_bound (X : c.RootArrays) (direct : c.direct) :
    (c.directListTotal X : ℝ) ≤ c.listLengthBound := by
  let power : ℝ := (3 : ℝ) ^ (k - 1)
  have onePower : 1 ≤ power := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast c.setup.rounds_pos
  have base : (1 : ℝ) ≤ 2 * k := by linarith
  have hcoef : (2 * (k : ℝ)) ^ (1 / power) ≤ (totalLengthConstant k : ℝ) := by
    calc
      _ ≤ (2 * (k : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le base (one_div_le_one_div_of_le zero_lt_one onePower |>.trans_eq (div_one 1))
      _ = 2 * k := Real.rpow_one _
      _ ≤ _ := by exact_mod_cast twoMul_le_totalLengthConstant c.setup.rounds_pos
  have A : (1 : ℝ) ≤ listFactor c.encodingLength₁ c.encodingLength₂ := by
    exact_mod_cast (show 1 ≤ listFactor c.encodingLength₁ c.encodingLength₂ by
      unfold listFactor payloadLength
      omega)
  have F : (1 : ℝ) ≤ forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits := by
    exact_mod_cast (show 1 ≤ forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits by
      unfold forestFactor
      omega)
  have h := c.directLengthBound_of_direct X direct
  have hM : (0 : ℝ) < M := by exact_mod_cast c.setup.rows_pos
  calc
    _ ≤ ((c.rootCount * M ^ 2 + 6 * k : ℕ) : ℝ) := by exact_mod_cast h.1
    _ ≤ (2 * (k : ℝ)) ^ (1 / power) * c.rootCount * (M : ℝ) ^ (2 - c.schedule.gamma) + 6 * (k : ℝ) :=
      h.2.le
    _ ≤ _ := by
      unfold ConstructionInputs.listLengthBound
      have factor : (1 : ℝ) ≤ listFactor c.encodingLength₁ c.encodingLength₂ *
          (forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits : ℝ) ^ (k - 1) :=
        one_le_mul_of_one_le_of_one_le A (one_le_pow₀ F)
      have coef := hcoef.trans (le_mul_of_one_le_right (by positivity) factor)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef
        (show (0 : ℝ) ≤ c.rootCount by positivity)) (Real.rpow_nonneg hM.le (2 - c.schedule.gamma))
      linarith only [this]

end Obfuscation.Bilinear

end
