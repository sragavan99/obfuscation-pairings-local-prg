module

public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Defs.Trees.FirstGood
import Obfuscation.Lib.SPRG.GeneratorXorLaw
import Obfuscation.Lib.SPRG.TapeWiringLaw
import Obfuscation.Lib.SPRG.Acceptance
import Obfuscation.Lib.SPRG.ProjectedWeight
import Obfuscation.Lib.Trees.XorCombination
import Obfuscation.Lib.CircuitSize
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: `Cslib.Computability.Circuit.Basic` (`Circuit.eval_mapInputs`),
`Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv`),
`CslibFrontier.Probability.PMF.Variance` (`expect_sub`),
`CslibFrontier.Crypto.Game` (`Game.coe_advantage`),
`Mathlib.Data.Fin.Tuple.Basic` (`Fin.append_left`, `Fin.append_right`), and
`Mathlib.Basic.NNReal.Defs` (`NNReal.coe_le_coe`, `Real.coe_toNNReal`).

This file checks the output prefix comparison for `rem:prg-from-hypothesis`.
The output prefix is read by wiring on the full challenge. Each coordinate comparison uses
the same signed security bound, and first-good averaging controls the XOR of all components.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Cslib.Crypto
open Cslib.Probability.PMF (expect expect_sub uniformOfFintype uniformOfFintype_map_equiv)
open SPRG Trees
open scoped NNReal

private def prefixTest {w a out : ℕ} (fit : a ≤ out) (D : def_circuit (w + a) 1) :
    def_circuit (w + out) 1 :=
  D.mapInputs (Fin.addCases (Fin.castAdd out) (fun j => Fin.natAdd w (Fin.castLE fit j)))

private theorem prefixTest_size {w a out : ℕ} (fit : a ≤ out) (D : def_circuit (w + a) 1) :
    circuitSize (prefixTest fit D) = circuitSize D + (out - a) := by
  simp only [prefixTest, circuitSize_eq_ports_add_gateCost, circuitGateCost_mapInputs]
  omega

private theorem prefixTest_accept {w a out : ℕ} (fit : a ≤ out)
    (D : def_circuit (w + a) 1) (I : def_bits w) (Y : def_bits out) :
    testAcceptance (prefixTest fit D) I Y = testAcceptance D I (fun j => Y (Fin.castLE fit j)) := by
  have hInput : bitsAppend I Y ∘
      Fin.addCases (Fin.castAdd out) (fun j => Fin.natAdd w (Fin.castLE fit j)) =
      bitsAppend I (fun j => Y (Fin.castLE fit j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.addCases_left, bitsAppend, Fin.append_left]
    · simp only [Function.comp_apply, Fin.addCases_right, bitsAppend, Fin.append_right]
  simp only [testAcceptance, prefixTest, Circuit.eval_mapInputs, hInput]

private abbrev tapePrefix {m out q a : ℕ} (A : AtLength m out)
    (hq : A.seedSampler.coins ≤ q) (fit : a ≤ out) (I : def_bits A.indexWidth)
    (tape : def_bits q) : def_bits a :=
  fun j => A.tapeEval hq I tape (Fin.castLE fit j)

private theorem conditionalOutputGap_tapePrefix {m out q a : ℕ} (A : AtLength m out)
    (hq : A.seedSampler.coins ≤ q) (fit : a ≤ out) (D : def_circuit (A.indexWidth + a) 1)
    (I : def_bits A.indexWidth) :
    conditionalOutputGap (tapePrefix A hq fit) D I = A.conditionalGap (prefixTest fit D) I := by
  let accept := testAcceptance (prefixTest fit D) I
  have hReal : expect (uniformBits q) (fun tape => testAcceptance D I (tapePrefix A hq fit I tape)) =
      expect (A.seedLaw I) (fun seed => accept (A.evaluate I seed)) := by
    simp only [← prefixTest_accept]
    have hLaw := congrArg (fun law => expect law accept) (A.tapeLaw_eq hq I)
    simpa only [AtLength.tapeLaw, expect_pushforward, accept] using hLaw
  have hIdeal : expect (uniformBits a) (testAcceptance D I) = expect (uniformBits out) accept := by
    rw [← uniformBits_map_prefix fit, expect_pushforward]
    congr 1
    funext Y
    exact (prefixTest_accept fit D I Y).symm
  exact congrArg₂ Sub.sub hReal hIdeal

/-- The raw XOR games have the first-good comparison's signed expectation as their gap. -/
private theorem def_adv_eq_xorBundleGap {m out h q a : ℕ} (A : AtLength m out)
    (hq : A.seedSampler.coins ≤ q) (fit : a ≤ out)
    (D : def_circuit (h * A.indexWidth + a) 1) :
    (def_adv D (xorReal A (h := h) hq fit) (xorIdeal A h a) : ℝ) =
      |expect (independentIndices A h) (xorBundleGap (tapePrefix A hq fit) D)| := by
  rw [def_adv, Game.coe_advantage, testSuccess_expect, testSuccess_expect]
  simp only [xorReal, xorIdeal, expect_bind, expect_pushforward]
  apply congrArg abs
  rw [← expect_sub]
  apply congrArg (expect (independentIndices A h))
  funext indices
  unfold xorBundleGap
  dsimp only
  congr 1
  let e : def_bits (h * q) ≃ (Fin h → def_bits q) := BitString.blocksEquiv
  have hUniform : (uniformBits (h * q)).map e = uniformOfFintype (Fin h → def_bits q) :=
    uniformOfFintype_map_equiv e
  rw [← hUniform, expect_pushforward]
  congr 1
  funext tapes
  rw [xorPrefix_eq_sum A hq fit]
  rfl

/-- One XOR step charges up to one NOT gate and one incidence per prefix bit,
plus the full challenge input width. -/
theorem xorPrefix_security {m out h q a : ℕ} (A : AtLength m out)
    (hq : A.seedSampler.coins ≤ q) (fit : a ≤ out)
    (theta : unitInterval) (t : ℕ) (eps : ℝ≥0)
    (hSecure : A.Secure theta (t + out + 2 * a) eps) :
    def_indist t (Real.toNNReal (geometricWeight h theta) * eps + MainConstruction.badMass theta h)
      (xorReal A (h := h) hq fit) (xorIdeal A h a) := by
  obtain ⟨g, hMass, hControls⟩ := hSecure
  intro D hD
  change circuitSize D ≤ t at hD
  have hSingle (T : def_circuit (A.indexWidth + a) 1)
      (hT : circuitSize T ≤ circuitSize D + 2 * a) :
      |expect A.indexLaw (fun I => (g I : ℝ) * conditionalOutputGap (tapePrefix A hq fit) T I)| ≤ (eps : ℝ) := by
    simp only [conditionalOutputGap_tapePrefix]
    apply hControls
    change circuitSize (prefixTest fit T) ≤ t + out + 2 * a
    rw [prefixTest_size]
    omega
  have hGap := xorBundleGap_bound (tapePrefix A hq fit) D A.indexLaw g theta eps hMass hSingle
  have hGeom : 0 ≤ geometricWeight h theta := by
    unfold geometricWeight
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr theta.property.2) _
  apply NNReal.coe_le_coe.mp
  rw [def_adv_eq_xorBundleGap A hq fit D, NNReal.coe_add, NNReal.coe_mul,
    MainConstruction.badMass, NNReal.coe_pow, Real.coe_toNNReal _ hGeom,
    Real.coe_toNNReal _ (sub_nonneg.mpr theta.property.2)]
  exact hGap

end Obfuscation.Theorem

end
