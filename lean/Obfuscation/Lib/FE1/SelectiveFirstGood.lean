module

public import Obfuscation.Defs.FE1.ShareSwitch
import Obfuscation.Lib.Trees.ProductExpect
import Obfuscation.Proofs.lem_first_good
import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith

/-!
Outside Lean: cslib-frontier's `Game.coe_advantage`, `Game.coe_succProbability`,
`PMF.bind_apply_toReal`, `PMF.sum_map_mul`, `PMF.expect_sub`, `PMF.expect_sum`,
and `PMF.expect_const`, and Mathlib's `Finset.abs_sum_le_sum_abs` and
`Finset.prod_nonneg`.

Checks that uniform bounds on the conditioned switched laws enter the
first-good weighted sum of lem:fe-selective with total weight at most one.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto Cslib.Probability.PMF
open scoped NNReal

def ShareTerminal.conditionalGame {indexWidth shares types grid : ℕ}
    (A : ShareTerminal indexWidth shares types grid) (indices : MatrixIndices shares indexWidth)
    (columns : PMF (MatrixSlots shares types grid)) : Game :=
  columns.bind fun slots => A.coinLaw.map (A.accept indices slots)

theorem shareAcceptance_eq_conditional {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A : ShareTerminal B.indexWidth shares types grid) (replace : Option (Fin shares × ℕ))
    (weight : MatrixIndices shares B.indexWidth → ℝ) :
    shareAcceptance A (matrixSlotLaw B fits tapeFits replace) weight =
      expect (pi fun _ : Fin shares => B.indexLaw) (fun indices => weight indices *
        ((A.conditionalGame indices (matrixSlotLawGiven B fits tapeFits indices replace)) true).toReal) := by
  unfold shareAcceptance matrixSlotLaw
  rw [SPRG.expect_bind]
  apply congrArg (expect (pi fun _ : Fin shares => B.indexLaw))
  funext indices
  simp only [expect, sum_map_mul, ShareTerminal.conditionalGame, bind_apply_toReal]
  symm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  exact fun _ _ => mul_left_comm _ _ _

private theorem firstGoodDensity_nonneg {shares w : ℕ} (g : def_bits w → unitInterval)
    (u : Fin shares) (indices : MatrixIndices shares w) : 0 ≤ firstGoodDensity g u indices := by
  unfold firstGoodDensity Trees.firstGoodWeight
  exact mul_nonneg (g (indices u)).property.1
    (Finset.prod_nonneg fun v _ => sub_nonneg.mpr (g (indices v)).property.2)

/-- A bounded gap for every supported index tuple and switched share survives weighting. -/
theorem shareAcceptance_firstGood_le {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A₀ A₁ : ShareTerminal B.indexWidth shares types grid)
    (g : def_bits B.indexWidth → unitInterval) (theta : unitInterval) (hmean : (theta : ℝ) ≤ B.weightMean g)
    (eps : ℝ≥0) (conditioned : ∀ (indices : MatrixIndices shares B.indexWidth),
      indices ∈ (pi fun _ : Fin shares => B.indexLaw).support → ∀ (v : Fin shares),
      let columns := matrixSlotLawGiven B fits tapeFits indices (some (v, types * grid))
      Game.advantage (A₀.conditionalGame indices columns) (A₁.conditionalGame indices columns) ≤ eps) :
    |∑ v : Fin shares, (shareAcceptance A₀ (shareSwitchedLaw B fits tapeFits v) (firstGoodDensity g v) -
      shareAcceptance A₁ (shareSwitchedLaw B fits tapeFits v) (firstGoodDensity g v))| ≤ (eps : ℝ) := by
  let law := pi fun _ : Fin shares => B.indexLaw
  let gap (indices : MatrixIndices shares B.indexWidth) (v : Fin shares) : ℝ :=
    let columns := matrixSlotLawGiven B fits tapeFits indices (some (v, types * grid))
    ((A₀.conditionalGame indices columns) true).toReal - ((A₁.conditionalGame indices columns) true).toReal
  let score (indices : MatrixIndices shares B.indexWidth) := ∑ v, firstGoodDensity g v indices * gap indices v
  have first := lem_first_good.1 shares (fun _ => def_bits B.indexWidth) Unit (fun _ => B.indexLaw)
    (PMF.pure ()) theta (fun _ => g) (fun _ => 1) (fun _ => hmean)
  have sumWeight (indices : MatrixIndices shares B.indexWidth) : ∑ v, firstGoodDensity g v indices ≤ 1 := by
    have h := first.1 indices
    have residual : 0 ≤ Trees.noGoodWeight (fun u => g (indices u)) :=
      Finset.prod_nonneg fun u _ => sub_nonneg.mpr (g (indices u)).property.2
    change (∑ v, firstGoodDensity g v indices) + Trees.noGoodWeight (fun u => g (indices u)) = 1 at h
    linarith
  have hcond (indices : MatrixIndices shares B.indexWidth) (hindices : indices ∈ law.support) (v : Fin shares) :
      |gap indices v| ≤ (eps : ℝ) := by
    have h := NNReal.coe_le_coe.mpr (conditioned indices hindices v)
    simpa only [gap, Game.coe_advantage, Game.coe_succProbability] using h
  have hscore (indices : MatrixIndices shares B.indexWidth) (hindices : indices ∈ law.support) :
      |score indices| ≤ (eps : ℝ) := calc
    _ ≤ ∑ v, |firstGoodDensity g v indices * gap indices v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, firstGoodDensity g v indices * (eps : ℝ) := Finset.sum_le_sum fun v _ => by
      rw [abs_mul, abs_of_nonneg (firstGoodDensity_nonneg g v indices)]
      exact mul_le_mul_of_nonneg_left (hcond indices hindices v) (firstGoodDensity_nonneg g v indices)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sumWeight indices) (NNReal.coe_nonneg eps)
  have weighted (v : Fin shares) :
      shareAcceptance A₀ (shareSwitchedLaw B fits tapeFits v) (firstGoodDensity g v) -
        shareAcceptance A₁ (shareSwitchedLaw B fits tapeFits v) (firstGoodDensity g v) =
          expect law (fun indices => firstGoodDensity g v indices * gap indices v) := by
    simp only [shareSwitchedLaw, shareAcceptance_eq_conditional, ← expect_sub, gap, mul_sub, law]
  simp only [weighted, ← expect_sum (p := law)]
  change |expect law score| ≤ (eps : ℝ)
  calc
    |expect law score| ≤ expect law (fun indices => |score indices|) := Trees.abs_expect_le law (fun _ => le_rfl)
    _ ≤ expect law (fun _ => (eps : ℝ)) := by
      apply Finset.sum_le_sum
      intro indices _
      by_cases h : indices ∈ law.support
      · exact mul_le_mul_of_nonneg_left (hscore indices h) ENNReal.toReal_nonneg
      · have hz : law indices = 0 := by simpa only [PMF.mem_support_iff, not_not] using h
        simp only [hz, ENNReal.toReal_zero, zero_mul, le_refl]
    _ = _ := expect_const _ _

end Obfuscation.FE1

end
