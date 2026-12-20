module

public import Obfuscation.Statements.lem_lfn_mono

/-!
Outside Lean: `CslibFrontier.GameTheory.VonNeumannMorgenstern` (`mix_apply_toReal`, `mix_one`),
`CslibFrontier.Probability.PMF` (`PMF.sum_toReal`), and Mathlib's finite PMFs
(`PMF.ofFintype`, `PMF.apply_ne_top`).
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.GameTheory.VonNeumannMorgenstern
open scoped ENNReal NNReal

/-- Pointwise domination by the effective law characterizes the good component of a mixture. -/
theorem lfnMixture_exists_iff_domination {α : Type} [Fintype α] (Λ G : PMF α)
    (mu : unitInterval) :
    (∃ B : PMF α, Λ = lfnMixture mu G B) ↔
      ∀ a, (mu : ℝ) * (G a).toReal ≤ (Λ a).toReal := by
  constructor
  · rintro ⟨B, rfl⟩ a
    change (mu : ℝ) * (G a).toReal ≤ (mix mu G B a).toReal
    rw [mix_apply_toReal]
    exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr mu.property.2) ENNReal.toReal_nonneg)
  · intro hdom
    have hres (a : α) : 0 ≤ (Λ a).toReal - (mu : ℝ) * (G a).toReal :=
      sub_nonneg.mpr (hdom a)
    have hsum : ∑ a, ((Λ a).toReal - (mu : ℝ) * (G a).toReal) = 1 - mu := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal, Cslib.Probability.PMF.sum_toReal, mul_one]
    by_cases hmu : (mu : ℝ) = 1
    · have hmu' : mu = 1 := Subtype.ext hmu
      have hz (a : α) : (Λ a).toReal - (mu : ℝ) * (G a).toReal = 0 := by
        have hsum0 : ∑ a, ((Λ a).toReal - (mu : ℝ) * (G a).toReal) = 0 :=
          hsum.trans (by rw [hmu, sub_self])
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hres a)).mp hsum0 a (Finset.mem_univ a)
      have heq : Λ = G := PMF.ext fun a =>
        (ENNReal.toReal_eq_toReal_iff' (Λ.apply_ne_top a) (G.apply_ne_top a)).mp
          (by simpa only [hmu, one_mul, sub_eq_zero] using hz a)
      exact ⟨G, heq.trans (by rw [hmu']; exact (mix_one G G).symm)⟩
    · have hden : 0 < 1 - (mu : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne mu.property.2 hmu)
      let q (a : α) : ℝ := ((Λ a).toReal - (mu : ℝ) * (G a).toReal) / (1 - mu)
      have hq (a : α) : 0 ≤ q a := div_nonneg (hres a) hden.le
      have hqsum : ∑ a, q a = 1 := by
        simp only [q]
        rw [← Finset.sum_div, hsum, div_self hden.ne']
      let B : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (q a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hq a), hqsum, ENNReal.ofReal_one])
      refine ⟨B, PMF.ext fun a => ?_⟩
      apply (ENNReal.toReal_eq_toReal_iff' (Λ.apply_ne_top a) ((mix mu G B).apply_ne_top a)).mp
      have hb : (B a).toReal = q a := ENNReal.toReal_ofReal (hq a)
      rw [mix_apply_toReal, hb]
      simp only [q, mul_div_cancel₀ _ hden.ne']
      ring

theorem lem_lfn_mono : Statements.lem_lfn_mono := by
  intro n m d hn Λ eta mu t eps
  have hdom : lfn_secure hn Λ eta mu t eps ↔
      0 < m ∧ 0 < d ∧ 0 < (mu : ℝ) ∧ ∃ G : PMF (LocalDesc n m d),
        (∀ F, (mu : ℝ) * (G F).toReal ≤ (Λ F).toReal) ∧
          def_indist t eps (lfnPlanted hn eta G) (lfnRand (n := n) (m := m) (d := d) G) := by
    constructor
    · rintro ⟨hm, hd, hmu, G, B, hmix, htest⟩
      exact ⟨hm, hd, hmu, G, (lfnMixture_exists_iff_domination Λ G mu).mp ⟨B, hmix⟩, htest⟩
    · rintro ⟨hm, hd, hmu, G, hG, htest⟩
      obtain ⟨B, hmix⟩ := (lfnMixture_exists_iff_domination Λ G mu).mpr hG
      exact ⟨hm, hd, hmu, G, B, hmix, htest⟩
  refine ⟨?_, ?_, hdom, ?_⟩
  · rintro t' eps' ht heps ⟨hm, hd, hmu, G, B, hmix, htest⟩
    exact ⟨hm, hd, hmu, G, B, hmix, fun D hD => (htest D (hD.trans ht)).trans heps⟩
  · intro mu' hpos hle h
    obtain ⟨hm, hd, _, G, hG, htest⟩ := hdom.mp h
    obtain ⟨B, hmix⟩ := (lfnMixture_exists_iff_domination Λ G mu').mpr fun F =>
      (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg).trans (hG F)
    exact ⟨hm, hd, hpos, G, B, hmix, htest⟩
  · constructor
    · rintro ⟨hm, hd, _, G, B, hmix, htest⟩
      have hG : Λ = G := hmix.trans (mix_one G B)
      exact ⟨hm, hd, hG.symm ▸ htest⟩
    · rintro ⟨hm, hd, htest⟩
      exact ⟨hm, hd, by norm_num, Λ, Λ, (mix_one Λ Λ).symm, htest⟩

end Obfuscation

end
