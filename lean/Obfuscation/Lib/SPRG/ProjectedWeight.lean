module

public import CslibFrontier.GameTheory.VonNeumannMorgenstern
public import CslibFrontier.Probability.PMF.Map
public import CslibFrontier.Probability.PMF.Variance

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Map` (`map_apply_toReal`),
`CslibFrontier.Probability.PMF.Variance` (`expect`, `expect_const`),
`CslibFrontier.GameTheory.VonNeumannMorgenstern` (`mix_eq_coin_bind`, `mix_apply_toReal`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_bind`),
`Mathlib.Probability.ProbabilityMassFunction.Basic` (`PMF.apply_ne_top`),
`Mathlib.Basic.ENNReal.Real` (`ENNReal.toReal_pos`), and Mathlib's finite sums
(`Finset.sum_mul`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_ite_eq'`,
`Finset.mul_sum`).

After a deterministic projection the Good part
of a mixture gives a density bounded by one. This density preserves the Good mass
and gives the weighted expectation under the sampler law.
-/

@[expose] public section

namespace Obfuscation.SPRG

open Cslib.Probability.PMF (expect expect_const map_apply_toReal)
open Cslib.GameTheory.VonNeumannMorgenstern (mix mix_eq_coin_bind mix_apply_toReal)

/-- A test's expectation under a pushforward equals its expectation after composing with the map. -/
theorem expect_pushforward {α β : Type} [Fintype α] [Fintype β]
    (P : PMF α) (f : α → β) (g : β → ℝ) :
    expect (P.map f) g = expect P (fun x => g (f x)) := by
  classical
  simp only [expect, map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem mix_pushforward {α β : Type} (G Bad : PMF α)
    (mu : unitInterval) (f : α → β) :
    (mix mu G Bad).map f = mix mu (G.map f) (Bad.map f) := by
  simp only [mix_eq_coin_bind, PMF.map_bind]
  congr 1
  funext b
  cases b <;> rfl

/-- The Good density after projection, with its exact mass and weighted expectation. -/
theorem projectedMixtureWeight {α β : Type} [Fintype α] [Fintype β]
    (P G Bad : PMF α) (mu : unitInterval) (project : α → β) (hP : P = mix mu G Bad) :
    ∃ g : β → unitInterval,
      (∀ j, (g j : ℝ) =
        if (P.map project) j = 0 then 0
        else (mu : ℝ) * ((G.map project) j).toReal / ((P.map project) j).toReal) ∧
      expect (P.map project) (fun j => (g j : ℝ)) = (mu : ℝ) ∧
      ∀ f : β → ℝ,
        expect (P.map project) (fun j => (g j : ℝ) * f j) =
          (mu : ℝ) * expect G (fun i => f (project i)) := by
  classical
  let law := P.map project
  let good := G.map project
  have hdom (j : β) : (mu : ℝ) * (good j).toReal ≤ (law j).toReal := by
    have : law = mix mu good (Bad.map project) := by
      dsimp [law, good]
      rw [hP, mix_pushforward]
    rw [this, mix_apply_toReal]
    exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one mu)) ENNReal.toReal_nonneg)
  let weight (j : β) : ℝ :=
    if law j = 0 then 0 else (mu : ℝ) * (good j).toReal / (law j).toReal
  have hpos (j : β) (h : law j ≠ 0) : 0 < (law j).toReal :=
    ENNReal.toReal_pos h (law.apply_ne_top j)
  have hlo (j : β) : 0 ≤ (mu : ℝ) * (good j).toReal :=
    mul_nonneg (unitInterval.nonneg mu) ENNReal.toReal_nonneg
  let g (j : β) : unitInterval := ⟨weight j, by
    by_cases h : law j = 0
    · simp [weight, h]
    · simp only [weight, ite_eq_right h]
      exact ⟨div_nonneg (hlo j) (hpos j h).le, (div_le_one (hpos j h)).2 (hdom j)⟩⟩
  have hmul (j : β) : (law j).toReal * (g j : ℝ) = (mu : ℝ) * (good j).toReal := by
    change (law j).toReal * weight j = _
    by_cases h : law j = 0
    · have hz := le_antisymm (hdom j) (by simpa [h] using hlo j)
      simp [weight, h, hz]
    · rw [show weight j = _ from ite_eq_right h, mul_comm,
        div_mul_cancel₀ _ (hpos j h).ne']
  have hintegral (f : β → ℝ) :
      expect law (fun j => (g j : ℝ) * f j) = (mu : ℝ) * expect good f := by
    simp only [expect, Finset.mul_sum, ← mul_assoc, hmul]
  refine ⟨g, fun _ => rfl, ?_, ?_⟩
  · simpa only [mul_one, expect_const] using hintegral (fun _ => 1)
  · intro f
    exact (hintegral f).trans (congrArg ((mu : ℝ) * ·) (expect_pushforward G project f))

end Obfuscation.SPRG

end
