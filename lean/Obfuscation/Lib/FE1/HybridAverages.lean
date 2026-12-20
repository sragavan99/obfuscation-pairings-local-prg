module

public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
Outside Lean: `CslibFrontier.Probability.StatisticalDistance`
(`PMF.dist_eq_toOuterMeasure_toReal_sub`), its `TotalVariation` and `CloseTo` modules
(`closeTo_of_dist_le_ofReal`, `CloseTo.abs_toReal_sub_le`),
`CslibFrontier.Probability.PMF.RealExpect` (`PMF.tsum_toReal_mul_mono_support`),
and Mathlib's `PMF.toOuterMeasure_bind_apply`, `ENNReal.tsum_toReal_eq`, and
convergence of nonnegative series by comparison.
Checks the statistical distance bound for two continuations of a common first sample.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

/-- Nonnegative bounded scores are summable under any discrete probability law. -/
theorem summable_pmf_score {α : Type*} (p : PMF α) (score : α → ℝ) {cap : ℝ}
    (h₀ : ∀ a, 0 ≤ score a) (hcap : ∀ a, score a ≤ cap) :
    Summable (fun a => (p a).toReal * score a) :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (h₀ a))
    (fun a => mul_le_mul_of_nonneg_left (hcap a) ENNReal.toReal_nonneg)
    ((PMF.summable_toReal p).mul_right cap)

/-- A mixture of two continuations is within the weighted mean of their pointwise charges. -/
theorem bind_dist_le_average {α β : Type*} [Fintype β] (p : PMF α) (f g : α → PMF β)
    (charge : α → ℝ) (hsum : Summable (fun a => (p a).toReal * charge a))
    (h : ∀ a ∈ p.support, dist (f a) (g a) ≤ charge a) :
    dist (p.bind f) (p.bind g) ≤ ∑' a, (p a).toReal * charge a := by
  classical
  let event : Set β := {b | ((p.bind g) b).toReal < ((p.bind f) b).toReal}
  let chance := fun (k : α → PMF β) a => ((k a).toOuterMeasure event).toReal
  have probability_sum (k : α → PMF β) :
      ((p.bind k).toOuterMeasure event).toReal =
        ∑' a, (p a).toReal * chance k a := by
    rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
    · simp only [chance, ENNReal.toReal_mul]
    · exact fun a => ENNReal.mul_ne_top (p.apply_ne_top _) (PMF.toOuterMeasure_ne_top _ _)
  have chance_sum (k : α → PMF β) : Summable (fun a => (p a).toReal * chance k a) :=
    summable_pmf_score p (chance k) (fun _ => ENNReal.toReal_nonneg)
      (fun a => PMF.toOuterMeasure_toReal_le_one (k a) event)
  calc
    _ = ((p.bind f).toOuterMeasure event).toReal - ((p.bind g).toOuterMeasure event).toReal :=
      PMF.dist_eq_toOuterMeasure_toReal_sub _ _
    _ = ∑' a, (p a).toReal * (chance f a - chance g a) := by
      rw [probability_sum, probability_sum, ← (chance_sum f).tsum_sub (chance_sum g)]
      exact tsum_congr fun a => (mul_sub _ _ _).symm
    _ ≤ _ := by
      refine PMF.tsum_toReal_mul_mono_support p ?_ hsum ?_
      · simpa only [mul_sub] using (chance_sum f).sub (chance_sum g)
      · intro a ha
        exact (le_abs_self _).trans
          ((closeTo_of_dist_le_ofReal (h a ha)).abs_toReal_sub_le
            (dist_nonneg.trans (h a ha)) event)

end Obfuscation.FE1

end
