module

public import Obfuscation.Statements.rem_sprg_strength
import Obfuscation.Lib.SPRG.ProjectedWeight

/-!
Outside Lean: `CslibFrontier.Probability.PMF` (`sum_toReal`),
`CslibFrontier.Probability.PMF.Variance` (`expect`, `expect_sum`), and Mathlib's
finite sums (`Finset.sum_ite_eq'`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`Finset.abs_sum_le_sum_abs`).

Summing the conditional bounds uses the mask probabilities. The indicator combines
the signed contributions inside one expectation. The mixture clause uses the
density of the projected Good law.
-/

@[expose] public section

namespace Obfuscation

open Cslib.Probability.PMF (expect expect_sum sum_toReal)

namespace SPRG

private theorem sum_maskIntegral {α β : Type} [Fintype α] [DecidableEq β]
    (P : PMF α) (mask : α → β) (good : Finset β) (f : α → ℝ) :
    ∑ a ∈ good, maskIntegral P mask a f =
      expect P (fun i => (eventWeight good (mask i) : ℝ) * f i) := by
  unfold maskIntegral
  rw [← expect_sum]
  congr 1
  funext i
  simp only [@eq_comm _ (mask i), Finset.sum_ite_eq']
  by_cases hi : mask i ∈ good <;> simp [eventWeight, hi]

end SPRG

theorem rem_sprg_strength : Statements.rem_sprg_strength := by
  classical
  refine ⟨?_, ?_⟩
  · intro m out B theta t eps Mask _ _ mask good
    dsimp only
    intro hWeight
    have hmass : ∑ a ∈ good, ((B.indexLaw.map mask) a).toReal ≤ 1 := by
      calc
        _ ≤ ∑ a : Mask, ((B.indexLaw.map mask) a).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => ENNReal.toReal_nonneg)
        _ = 1 := sum_toReal _
    refine ⟨?_, ?_, ?_⟩
    · intro h D hD
      calc
        _ ≤ ∑ a ∈ good, ((B.indexLaw.map mask) a).toReal * (eps : ℝ) :=
          Finset.sum_le_sum (h D hD)
        _ = (∑ a ∈ good, ((B.indexLaw.map mask) a).toReal) * (eps : ℝ) := by
          rw [Finset.sum_mul]
        _ ≤ 1 * (eps : ℝ) := mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = (eps : ℝ) := one_mul _
    · intro h D hD
      exact (Finset.abs_sum_le_sum_abs _ _).trans (h D hD)
    · intro h
      refine ⟨fun I => SPRG.eventWeight good (mask I), hWeight, ?_⟩
      intro D hD
      unfold SPRG.AtLength.weightedGap
      rw [← SPRG.sum_maskIntegral]
      exact h D hD
  · exact SPRG.projectedMixtureWeight

end Obfuscation

end
