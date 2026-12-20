module

public import Obfuscation.Statements.lem_lfn_dominate
public import Obfuscation.Proofs.lem_lfn_mono

/-!
Outside Lean: `Mathlib.Algebra.Order.GroupWithZero.Defs` (`mul_le_mul_of_nonneg_left`),
`CslibFrontier.GameTheory.VonNeumannMorgenstern` (`mix_zero`, `mix_one`, `support_mix`).
The third clause of `lem_lfn_mono` supplies the pointwise characterization of a good component.
-/

@[expose] public section

namespace Obfuscation

open scoped unitInterval
open Cslib.GameTheory.VonNeumannMorgenstern

theorem lem_lfn_dominate : Statements.lem_lfn_dominate := by
  intro n m d hn law law' eta mu lambda0 t eps hlambda hdom
  let mu' := lambda0 * mu
  have scale (G : PMF (LocalDesc n m d))
      (hG : ∀ F, (mu : ℝ) * (G F).toReal ≤ (law F).toReal) (F : LocalDesc n m d) :
      (mu' : ℝ) * (G F).toReal ≤ (law' F).toReal := by
    change ((lambda0 : ℝ) * (mu : ℝ)) * (G F).toReal ≤ (law' F).toReal
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hG F) hlambda.le).trans (hdom F)
  constructor
  · intro G B hMix
    have hG := (lfnMixture_exists_iff_domination law G mu).mp ⟨B, hMix⟩
    obtain ⟨B', hMix'⟩ := (lfnMixture_exists_iff_domination law' G mu').mpr (scale G hG)
    change law' = mix mu' G B' at hMix'
    by_cases hOne : mu' = 1
    · have hLaw : law' = G := by simpa only [hOne, mix_one] using hMix'
      refine ⟨G, ?_, ?_⟩
      · change law' = mix mu' G G
        simpa only [hOne, mix_one] using hLaw
      · rw [hLaw]
    · refine ⟨B', hMix', ?_⟩
      by_cases hZero : mu' = 0
      · rw [hMix', hZero, mix_zero]
      · have hPos : 0 < (mu' : ℝ) :=
          lt_of_le_of_ne mu'.property.1 fun hEq => hZero (Subtype.ext hEq.symm)
        have hLt : (mu' : ℝ) < 1 :=
          lt_of_le_of_ne mu'.property.2 fun hEq => hOne (Subtype.ext hEq)
        rw [hMix', support_mix hPos hLt]
        exact Set.subset_union_right
  · intro hSecure
    obtain ⟨hm, hd, hmu, G, hG, htest⟩ := (lem_lfn_mono hn law eta mu t eps).2.2.1.mp hSecure
    apply (lem_lfn_mono hn law' eta mu' t eps).2.2.1.mpr
    exact ⟨hm, hd, mul_pos hlambda hmu, G, scale G hG, htest⟩

end Obfuscation

end
