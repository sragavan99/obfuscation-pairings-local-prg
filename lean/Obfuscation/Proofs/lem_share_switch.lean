module

public import Obfuscation.Statements.lem_share_switch
import Obfuscation.Lib.FE1.ShareSwitchExpectations
import Obfuscation.Proofs.lem_first_good
import Obfuscation.Lib.SPRG.Acceptance
import Obfuscation.Lib.Trees.ProductExpect
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Expect` (`sum_map_mul`),
`CslibFrontier.Probability.PMF.Variance` (`expect_add`, `expect_sum`, `expect_const`),
and Mathlib's `Finset.abs_sum_le_sum_abs`, `Finset.prod_nonneg` and `abs_add_le`,
and `CslibFrontier.Probability.PMF.ToReal` (`toReal_apply_le_one`).

Checks lem:share-switch by telescoping the weighted column switches, then bounding
both residual acceptances by the same no-good mass.
-/

public section

namespace Obfuscation

open FE1 Cslib.Probability.PMF
open scoped BigOperators

theorem lem_share_switch : Statements.lem_share_switch := by
  classical
  unfold Statements.lem_share_switch
  intro native out shares types grid tape block fits tapeFits A₀ A₁ terminalSize seedSize cap
    theta eps g _ _ _ hmean secure hsize₀ hsize₁ hprepare hcap
  dsimp only
  let real := shareRealLaw (shares := shares) (types := types) block fits tapeFits
  let switched := shareSwitchedLaw (shares := shares) (types := types) block fits tapeFits
  let density := firstGoodDensity (shares := shares) g
  let residual := fun indices : MatrixIndices shares block.indexWidth =>
    Trees.noGoodWeight (fun u => g (indices u))
  let bound := (1 - (theta : ℝ)) ^ shares
  have first := lem_first_good.1 shares (fun _ => def_bits block.indexWidth) Unit (fun _ => block.indexLaw)
    (PMF.pure ()) theta (fun _ => g) (fun _ => 1) (fun _ => hmean)
  have splitAcceptance (A : ShareTerminal block.indexWidth shares types grid) :
      shareAcceptance A real (fun _ => 1) =
        (∑ v, shareAcceptance A real (density v)) + shareAcceptance A real residual := by
    unfold shareAcceptance
    rw [← expect_sum, ← expect_add]
    congr 1
    funext pair
    rw [← Finset.sum_mul, ← add_mul]
    have partition := first.1 pair.1
    change (∑ v, density v pair.1) + residual pair.1 = 1 at partition
    rw [partition]
  have residual_nonneg (indices : MatrixIndices shares block.indexWidth) : 0 ≤ residual indices :=
    Finset.prod_nonneg fun u _ => sub_nonneg.mpr (g (indices u)).property.2
  have residualMass : expect real (fun pair => residual pair.1) ≤ bound := by
    unfold real shareRealLaw matrixSlotLaw
    rw [SPRG.expect_bind]
    have projected (indices : MatrixIndices shares block.indexWidth) :
        expect ((matrixSlotLawGiven (types := types) block fits tapeFits indices none).map
          (indices, ·)) (fun pair => residual pair.1) = residual indices := by
      calc
        _ = expect (matrixSlotLawGiven (types := types) block fits tapeFits indices none)
            (fun _ => residual indices) :=
          sum_map_mul (matrixSlotLawGiven (types := types) block fits tapeFits indices none)
            (fun slots => (indices, slots)) (fun pair => residual pair.1)
        _ = _ := expect_const _ _
    simpa only [projected] using first.2.1
  have residualRange (A : ShareTerminal block.indexWidth shares types grid) :
      0 ≤ shareAcceptance A real residual ∧ shareAcceptance A real residual ≤ bound := by
    constructor
    · exact Finset.sum_nonneg fun pair _ => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (residual_nonneg pair.1) ENNReal.toReal_nonneg)
    · apply le_trans _ residualMass
      apply Trees.expect_le real
      intro pair
      have probability : ((A.coinLaw.map (A.accept pair.1 pair.2)) true).toReal ≤ 1 := by
        exact toReal_apply_le_one _ _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left probability (residual_nonneg pair.1)
  let err := fun A : ShareTerminal block.indexWidth shares types grid =>
    ∑ v, (shareAcceptance A real (density v) - shareAcceptance A (switched v) (density v))
  have errBound (A : ShareTerminal block.indexWidth shares types grid) (hA : A.HasSize terminalSize) :
      |err A| ≤ (shares : ℝ) * ((types * grid : ℕ) * (eps : ℝ)) := by
    unfold err
    calc
      _ ≤ ∑ v, |shareAcceptance A real (density v) - shareAcceptance A (switched v) (density v)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin shares, (types * grid : ℕ) * (eps : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        exact shareAcceptance_switch block fits tapeFits A g v terminalSize seedSize cap eps
          secure hA hprepare hcap
      _ = _ := by simp
  let remaining := ∑ v, (shareAcceptance A₀ (switched v) (density v) -
    shareAcceptance A₁ (switched v) (density v))
  have residualGap : |shareAcceptance A₀ real residual - shareAcceptance A₁ real residual| ≤ bound :=
    abs_le.mpr ⟨by linarith [(residualRange A₀).1, (residualRange A₁).2],
      by linarith [(residualRange A₀).2, (residualRange A₁).1]⟩
  have switchGap : |err A₀ - err A₁| ≤ (2 * shares * types * grid : ℕ) * (eps : ℝ) := by
    calc
      _ ≤ |err A₀| + |err A₁| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (err A₀) (-err A₁)
      _ ≤ _ := by
        have sumBound := add_le_add (errBound A₀ hsize₀) (errBound A₁ hsize₁)
        convert sumBound using 1
        push_cast
        ring
  change |shareAcceptance A₀ real (fun _ => 1) - shareAcceptance A₁ real (fun _ => 1)| ≤
    (2 * shares * types * grid : ℕ) * (eps : ℝ) + bound + |remaining|
  rw [splitAcceptance A₀, splitAcceptance A₁]
  calc
    _ = |(err A₀ - err A₁) + (shareAcceptance A₀ real residual - shareAcceptance A₁ real residual) +
        remaining| := by
      congr 1
      simp only [err, remaining, Finset.sum_sub_distrib]
      ring
    _ ≤ |err A₀ - err A₁| + |shareAcceptance A₀ real residual - shareAcceptance A₁ real residual| +
        |remaining| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith [switchGap, residualGap]

end Obfuscation

end
