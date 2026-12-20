module

public import Obfuscation.Defs.SPRG.TapeForm
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform`
(`Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`),
`Mathlib.Data.Nat.Log` (`Nat.le_pow_clog`, `Nat.clog_pos`),
`Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb_le_iff_le_rpow`, `Real.logb_nonneg`),
`Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_natCast`), and
`Mathlib.Algebra.Order.GroupWithZero.Basic` (`pow_le_pow_left₀`, `pow_le_pow_right₀`).

This file checks the tape budget and the uniform padded tape law in
`lem:tape-wiring` and `def:tape-form`.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib.Probability.PMF (uniformOfFintype_pi_map_comp_embedding)

/-- Rounding the logarithm up and enlarging the exponent preserves all three tape bounds. -/
theorem AtLength.tapeFits_of_seedCosts {m out e₀ e : ℕ} (A : AtLength m out)
    (hCosts : A.SeedCosts e₀) (he : e₀ ≤ e) : A.TapeFits e := by
  have hNonneg : 0 ≤ Real.logb 2 ((m : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ ≤ (m : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hLog : Real.logb 2 ((m : ℝ) + 2) ≤ (logLength m : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).2
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.le_pow_clog (b := 2) (by decide) (m + 2))
  have hOne : 1 ≤ (logLength m : ℝ) := by
    have hOneNat : 1 ≤ logLength m := Nat.clog_pos (by decide) (by omega)
    exact_mod_cast hOneNat
  have hPow := (pow_le_pow_left₀ hNonneg hLog e₀).trans (pow_le_pow_right₀ hOne he)
  have hBound : (m : ℝ) * Real.logb 2 ((m : ℝ) + 2) ^ e₀ ≤ (tapeLength m e : ℝ) := by
    simpa only [tapeLength, Nat.cast_mul, Nat.cast_pow] using
      mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg m)
  refine ⟨fun I hI => ?_, ?_, ?_⟩
  · exact_mod_cast ((hCosts.1 I hI).2.trans hBound)
  · exact_mod_cast (hCosts.2.1.trans hBound)
  · exact_mod_cast (hCosts.2.2.trans hBound)

/-- The unused suffix of a fair padded tape has no effect on the output law. -/
theorem uniformBits_map_prefix {a out : ℕ} (fit : a ≤ out) :
    (uniformBits out).map (fun (word : def_bits out) j => word (Fin.castLE fit j)) = uniformBits a :=
  uniformOfFintype_pi_map_comp_embedding ⟨Fin.castLE fit, Fin.castLE_injective fit⟩

/-- Evaluating with a uniformly padded tape preserves the original conditional output law. -/
theorem AtLength.tapeLaw_eq {m out q : ℕ} (A : AtLength m out)
    (hq : A.seedSampler.coins ≤ q) (I : def_bits A.indexWidth) :
    A.tapeLaw hq I = (A.seedLaw I).map (A.evaluate I) := by
  let prefixMap : Fin A.seedSampler.coins ↪ Fin q := ⟨Fin.castLE hq, Fin.castLE_injective hq⟩
  have hPrefix : (uniformBits q).map (fun tape => tape ∘ prefixMap) = uniformBits A.seedSampler.coins :=
    uniformBits_map_prefix hq
  change (uniformBits q).map (A.evaluate I ∘ (A.seedSampler.run (A.publicInput I) ∘
    fun tape => tape ∘ prefixMap)) = ((uniformBits A.seedSampler.coins).map
      (A.seedSampler.run (A.publicInput I))).map (A.evaluate I)
  rw [← PMF.map_comp, ← PMF.map_comp, hPrefix]

end Obfuscation.SPRG

end
