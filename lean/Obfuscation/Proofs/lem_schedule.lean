module

public import Obfuscation.Statements.lem_schedule
public import Obfuscation.Lib.Bilinear.ConstructionWeights
public import Obfuscation.Lib.Bilinear.Floors
public import Mathlib.Algebra.Ring.GeomSum

/-!
Outside Lean: Mathlib.Algebra.Ring.GeomSum (`geom_sum_mul`),
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`).

Proof of `lem_schedule`.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem constructionCrossing {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (ν : Step k) :
    (constructionSchedule hk hα).rhoBar ν = (constructionSchedule hk hα).rho ν := by
  apply max_eq_left
  let s := constructionSchedule hk hα
  change s.gamma * constructionWeight ν.next - s.gamma * constructionWeight ν.round / 64 ≤
    2 * s.gamma * (3 : ℝ) ^ ν.val
  linarith [mul_le_mul_of_nonneg_left (constructionWeight_step_difference ν) s.gamma_pos.le]

private theorem constructionCrossingPrefix {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (ν : Fin k) :
    (constructionSchedule hk hα).rhoBarBefore ν =
      (constructionSchedule hk hα).gamma * ((3 : ℝ) ^ ν.val - 1) := by
  let s := constructionSchedule hk hα
  let prefixSteps := Finset.univ.filter (fun q : Step k => q.round < ν)
  have himage : prefixSteps.image Fin.val = Finset.range ν.val := by
    ext i
    simp only [prefixSteps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.lt_def, Step.round]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hi
      exact ⟨⟨i, by have := ν.isLt; omega⟩, hi, rfl⟩
  have hsum := Finset.sum_image (s := prefixSteps) (f := fun i : ℕ => (3 : ℝ) ^ i)
    (g := Fin.val) (fun _ _ _ _ h => Fin.ext h)
  rw [himage] at hsum
  have hgeom : 2 * (∑ i ∈ Finset.range ν.val, (3 : ℝ) ^ i) = (3 : ℝ) ^ ν.val - 1 := by
    have h := geom_sum_mul (3 : ℝ) ν.val
    norm_num at h
    rwa [mul_comm] at h
  calc
    s.rhoBarBefore ν = ∑ q ∈ prefixSteps, 2 * s.gamma * (3 : ℝ) ^ q.val := by
      exact Finset.sum_congr rfl fun q _ => constructionCrossing hk hα q
    _ = s.gamma * (2 * ∑ i ∈ Finset.range ν.val, (3 : ℝ) ^ i) := by
      rw [hsum, ← Finset.mul_sum]
      ring
    _ = _ := by rw [hgeom]

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear
open scoped BigOperators

theorem lem_schedule : Statements.lem_schedule := by
  intro k M m α h
  let s := constructionSchedule h.rounds_pos h.alpha_pos
  let final := lastRound h.rounds_pos
  change
    (∀ ν : Step k, 3 ^ (ν.val + 1) ≤ constructionWeight ν.next ∧
      128 * 3 ^ ν.val ≤ constructionWeight ν.round ∧
      (64 / 3 : ℝ) * constructionWeight ν.next ≤ (constructionWeight ν.round : ℝ) ∧
      s.beta ν.next < s.beta ν.round ∧ s.rho ν ≤ s.beta ν.round / 64 ∧
      s.B M ν.next ∣ s.B M ν.round) ∧ _
  have hA : s.Admissible := constructionAdmissible h.rounds_pos h.alpha_pos h.alpha_lt_one
  have hremaining (ν : Fin k) : s.beta ν ≤ α - s.betaBefore ν := by
    rw [constructionBeta_tail h.rounds_pos h.alpha_pos]
    exact Finset.single_le_sum (fun q _ => s.beta_nonneg q) (by simp)
  have hβLower (ν : Fin k) : (3 : ℝ) ^ ν.val * s.gamma ≤ s.beta ν := by
    change (3 : ℝ) ^ ν.val * s.gamma ≤ s.gamma * constructionWeight ν
    rw [mul_comm ((3 : ℝ) ^ ν.val)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast constructionWeight_lower ν) s.gamma_pos.le
  have htailFinal := constructionBeta_tail_last h.rounds_pos h.alpha_pos
  have hβFinal := constructionBeta_last h.rounds_pos h.alpha_pos
  have hcross := constructionCrossing h.rounds_pos h.alpha_pos
  have hprefix := constructionCrossingPrefix h.rounds_pos h.alpha_pos
  have hγ (ν : Fin k) : s.gammaAt ν = (3 : ℝ) ^ ν.val * s.gamma := by
    change s.gamma + s.rhoBarBefore ν = _
    rw [hprefix]
    ring
  have hγFinal : s.gammaAt final = s.beta final := (hγ final).trans hβFinal.symm
  have hcharge (ν : Step k) :
      s.gammaAt ν.round = s.rho ν / 2 ∧
      s.gammaAt ν.round ≤ s.beta ν.round / 128 ∧
      6 * s.gammaAt ν.round ≤ 7 * s.beta ν.round / 128 - s.rho ν / 2 ∧
      3 * s.gammaAt ν.round ≤ α - s.betaBefore ν.next := by
    have hhalf : s.gammaAt ν.round = s.rho ν / 2 := by
      rw [hγ]
      change (3 : ℝ) ^ ν.val * s.gamma = 2 * s.gamma * (3 : ℝ) ^ ν.val / 2
      ring
    have hweight : (128 : ℝ) * (3 : ℝ) ^ ν.val ≤ constructionWeight ν.round := by
      exact_mod_cast constructionWeight_step_lower ν
    have hβ : s.gammaAt ν.round ≤ s.beta ν.round / 128 := by
      rw [hγ]
      change (3 : ℝ) ^ ν.val * s.gamma ≤ s.gamma * constructionWeight ν.round / 128
      linarith [mul_le_mul_of_nonneg_left hweight s.gamma_pos.le]
    have hnext := (hβLower ν.next).trans (hremaining ν.next)
    change (3 : ℝ) ^ (ν.val + 1) * s.gamma ≤ α - s.betaBefore ν.next at hnext
    rw [pow_succ] at hnext
    refine ⟨hhalf, hβ, by linarith, ?_⟩
    rw [hγ]
    change 3 * ((3 : ℝ) ^ ν.val * s.gamma) ≤ α - s.betaBefore ν.next
    linarith
  have hbound : s.ChargeBound α h.rounds_pos := by
    constructor
    · intro ν
      obtain ⟨hhalf, hβ, hmargin, hremaining⟩ := hcharge ν
      have hnonneg : 0 ≤ s.gammaAt ν.round := by
        rw [hγ]
        exact mul_nonneg (by positivity) s.gamma_pos.le
      exact le_min (by linarith) (le_min hβ (le_min (by linarith) hhalf.le))
    · exact le_min (hγFinal.trans htailFinal.symm).le hγFinal.le
  refine ⟨?_, ?_, ⟨hA, hcross, fun ν => ⟨hprefix ν, hγ ν⟩⟩,
    ⟨hbound, hcharge, hγFinal, htailFinal.symm⟩, ?_, ?_⟩
  · intro ν
    exact ⟨constructionWeight_lower ν.next, constructionWeight_step_lower ν,
      constructionWeight_step_ratio ν, constructionBeta_step h.rounds_pos h.alpha_pos ν,
      constructionRho_le h.rounds_pos h.alpha_pos ν, s.B_dvd_of_admissible M h.rows_pos hA ν⟩
  · exact ⟨constructionBeta_sum h.rounds_pos h.alpha_pos,
      fun ν => ⟨hremaining ν.next, hβLower ν.next⟩, htailFinal, hβFinal⟩
  · exact construction_notDirect_iff h.rounds_pos h.alpha_pos h.rows_pos
  · intro hrec
    have hM : (0 : ℝ) < M := by exact_mod_cast h.rows_pos
    have htest : (k : ℝ) * (M : ℝ) ^ (-(α - s.betaBefore final)) ≤ 1 / 2 := not_lt.mp hrec
    have hcount : (m : ℝ) * s.pi M final ≤ (M : ℝ) ^ (1 + -(α - s.betaBefore final)) := calc
      _ ≤ (M : ℝ) ^ (1 - α) * (M : ℝ) ^ s.betaBefore final :=
        mul_le_mul h.density (s.pi_le h.rows_pos final) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hM]; congr 1; ring
    calc
      (k : ℝ) * m * s.pi M final ≤ (k : ℝ) * (M : ℝ) ^ (1 + -(α - s.betaBefore final)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _)
      _ = ((k : ℝ) * (M : ℝ) ^ (-(α - s.betaBefore final))) * M := by
        rw [Real.rpow_add hM, Real.rpow_one]
        ring
      _ ≤ (M : ℝ) / 2 := by linarith [mul_le_mul_of_nonneg_right htest hM.le]

end Obfuscation

end
