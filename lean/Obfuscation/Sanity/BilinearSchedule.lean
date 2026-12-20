module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule
public import Obfuscation.Defs.Bilinear.Digits

/-! Checks of the general schedule and the construction's weights, threshold and digit exponent. -/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

example : constructionWeight (0 : Fin 2) = 128 := by decide

example : constructionWeight (1 : Fin 2) = 3 := by decide

example : constructionWeightTotal 8 = 6480029755539211 := by decide

example : directThresholdPowerOfTwo 8 3 4 = 35555718823260 := by decide

-- At the tie, the first excluded logarithm is exactly 4U.
example : directThresholdPowerOfTwo 8 2187 4 + 1 = (4 * constructionWeightTotal 8 : ℕ) := by decide

example : digitExponent 3 = 1 ∧ digitExponent 4 = 2 := by decide

example : digitBase 1 ^ 2 = 4 ∧ payloadLength 3 5 = 29 := by decide

private def twoRound : Schedule 2 where
  beta := fun ν => if ν.val = 0 then 1 else 1 / 2
  rho _ := 0
  gamma := 1 / 64
  beta_nonneg _ := by split <;> norm_num
  rho_nonneg _ := le_rfl
  gamma_pos := by norm_num

-- The grid exponents give different nontrivial widths.
example : twoRound.B 1024 0 = 1024 ∧ twoRound.B 1024 1 = 32 := by
  have hlog : Real.logb 2 (1024 : ℝ) = 10 := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  norm_num [Schedule.B, twoRound, hlog]

-- Here the crossing exponent comes from the second argument of max.
example : twoRound.rhoBar 0 = (31 / 64 : ℝ) ∧
    twoRound.rhoBarBefore 1 = 31 / 64 ∧ twoRound.gammaAt 1 = 1 / 2 := by
  norm_num [Schedule.rhoBar, Schedule.rhoBarBefore, Schedule.gammaAt,
    twoRound, Step.round, Step.next, Finset.sum_filter, Fin.sum_univ_one, max_def]

private def chargeSchedule (rho : ℕ) (lastBeta : ℕ := 64) (extraSaving : ℕ := 0) :
    Schedule 2 where
  beta ν := if ν.val = 0 then 1 / 8 else (lastBeta : ℝ) / 2048
  rho _ := (rho : ℝ) / 2048
  gamma := ((extraSaving : ℝ) + 1) / 2048
  beta_nonneg _ := by split <;> positivity
  rho_nonneg _ := by positivity
  gamma_pos := by positivity

-- In order, these negative cases fail on β/128, 7β/128 − ρ/2, ρ/2,
-- the final α bound, and the final β bound, each in isolation.
example :
    (chargeSchedule 4).ChargeBound (1 / 2) (by decide) ∧
    ¬ (chargeSchedule 6 64 2).ChargeBound (1 / 2) (by decide) ∧
    ¬ (chargeSchedule 28).ChargeBound (1 / 2) (by decide) ∧
    ¬ (chargeSchedule 0).ChargeBound (1 / 2) (by decide) ∧
    ¬ (chargeSchedule 4).ChargeBound (9 / 64) (by decide) ∧
    ¬ (chargeSchedule 4 4).ChargeBound (1 / 2) (by decide) := by
  norm_num [Schedule.ChargeBound, Schedule.betaBefore, Schedule.gammaAt,
    Schedule.rhoBarBefore, Schedule.rhoBar, chargeSchedule, Step.round, Step.next,
    lastRound, Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_one,
    max_def, min_def]

-- The terminal α bound implies the local one. Read the local term to test it directly.
example : ¬ (chargeSchedule 4).ChargeBound (1 / 8) (by decide) := by
  intro h
  have hlocal := (le_min_iff.mp (h.1 (0 : Step 2))).1
  norm_num [Schedule.betaBefore, Schedule.gammaAt, Schedule.rhoBarBefore, chargeSchedule,
    Step.round, Step.next, Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_two] at hlocal

private def admissibilitySchedule (firstBeta lastBeta rho : ℕ) : Schedule 2 where
  beta ν := if ν.val = 0 then firstBeta else lastBeta
  rho _ := rho
  gamma := 1
  beta_nonneg _ := by split <;> positivity
  rho_nonneg _ := by positivity
  gamma_pos := by norm_num

-- Check the boundary and then exceed each cap or increase β at the second round.
example :
    (admissibilitySchedule 1 1 1).Admissible ∧
    ¬ (admissibilitySchedule 2 1 1).Admissible ∧
    ¬ (admissibilitySchedule 0 1 1).Admissible ∧
    ¬ (admissibilitySchedule 1 1 2).Admissible := by
  norm_num [Schedule.Admissible, admissibilitySchedule, Step.round, Step.next,
    Fin.forall_fin_one, Fin.forall_fin_two]

private def quarter : Schedule 2 where
  beta ν := if ν.val = 0 then 1 / 4 else 0
  rho _ := 0
  gamma := 1
  beta_nonneg _ := by split <;> norm_num
  rho_nonneg _ := le_rfl
  gamma_pos := by norm_num

-- The last prefix is 2, so m = 2 is at the M/2 boundary and m = 3 exceeds it.
example : quarter.Populated 16 2 (by decide) ∧ ¬ quarter.Populated 16 3 (by decide) := by
  have hlog : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hwidth : quarter.B 16 0 = 2 := by norm_num [Schedule.B, quarter, hlog]
  have hpi : quarter.pi 16 1 = 2 := by
    norm_num [Schedule.pi, Finset.prod_filter, Fin.prod_univ_two, hwidth]
  have hlast : lastRound (k := 2) (by decide) = 1 := by decide
  constructor <;> norm_num [Schedule.Populated, hlast, hpi]

private def threeRound : Schedule 3 where
  beta := fun ν => if ν.val = 0 then 1 / 4 else if ν.val = 1 then 1 / 2 else 0
  rho _ := 0
  gamma := 1 / 64
  beta_nonneg _ := by
    split
    · norm_num
    · split <;> norm_num
  rho_nonneg _ := le_rfl
  gamma_pos := by norm_num

private theorem threeWidths : threeRound.B 16 0 = 2 ∧
    threeRound.B 16 1 = 4 ∧ threeRound.B 16 2 = 1 := by
  have hlog : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  norm_num [Schedule.B, threeRound, hlog]

private theorem threeProducts : threeRound.pi 16 0 = 1 ∧
    threeRound.pi 16 1 = 2 ∧ threeRound.pi 16 2 = 8 := by
  norm_num [Schedule.pi, Finset.prod_filter, Fin.prod_univ_three, threeWidths.1, threeWidths.2.1]

-- Loss uses the next-round prefix at both nonfinal rounds.
example : threeRound.populationLoss 16 3 2 = 30 := by
  have hs : (0 : Step 3).next = 1 ∧ (1 : Step 3).next = 2 := by decide
  unfold Schedule.populationLoss
  rw [Finset.sum_filter, Fin.sum_univ_two]
  norm_num [Step.round, hs.1, hs.2, threeProducts.2.1, threeProducts.2.2]

-- The last prefix exceeds the population budget even at m = 1.
example : ¬ threeRound.Populated 16 1 (by decide) := by
  have hlast : lastRound (k := 3) (by decide) = 2 := by decide
  norm_num [Schedule.Populated, hlast, threeProducts.2.2]

private def construction : Schedule 2 :=
  constructionSchedule (by decide) (by norm_num : 0 < (1 / 2 : ℝ))

example : construction.rho 0 = 1 / 131 ∧ construction.gammaAt 1 = 3 * construction.gamma := by
  have hweights : constructionWeightTotal 2 = 131 ∧
      constructionWeight (0 : Fin 2) = 128 ∧ constructionWeight (1 : Fin 2) = 3 := by decide
  norm_num [construction, constructionSchedule, Schedule.gammaAt, Schedule.rhoBarBefore,
    Schedule.rhoBar, Step.round, Step.next, Finset.sum_filter, Fin.sum_univ_one,
    hweights.1, hweights.2.1, hweights.2.2, max_def]

example :
    (constructionSchedule (by decide : 0 < 3) (by norm_num : 0 < (1 / 2 : ℝ))).rho 1 =
      3 / 24841 := by
  have hweight : constructionWeightTotal 3 = 24841 := by decide
  norm_num [constructionSchedule, hweight]

-- For k = 1 and α = 1/2 the threshold is reached at M = 4.
example : Direct 1 (by decide : 0 < 1) (by norm_num : 0 < (1 / 2 : ℝ)) ∧
    ¬ Direct 4 (by decide : 0 < 1) (by norm_num : 0 < (1 / 2 : ℝ)) := by
  have hsqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [Direct, Schedule.betaBefore, lastRound, Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)),
    hsqrt]

end Obfuscation.Bilinear

end
