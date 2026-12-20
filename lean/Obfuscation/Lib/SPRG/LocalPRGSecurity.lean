module

public import Obfuscation.Lib.SPRG.LocalPRGBlock
public import Obfuscation.Lib.SPRG.Acceptance
public import Obfuscation.Lib.SPRG.ProjectedWeight
import Obfuscation.Lib.CompilerProof.SizeCircuits
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`, `Circuit.eval_append`),
`Cslib.Computability.Circuit.Basic` (`Circuit.eval_wiring`),
`CslibFrontier.Crypto.Game` (`Game.coe_advantage`),
`CslibFrontier.Foundations.Data.BitString.Sign` (`BitString.bitVal`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_pi_map_comp_embedding`),
`CslibFrontier.Probability.PMF.Variance` (`expect`, `expect_const`, `expect_sub`),
`CslibFrontier.Probability.BitString.BinarySymmetricChannel` (`bscNoise_eq_pi`),
`CslibFrontier.Probability.Product` (`pi_apply`),
`CslibFrontier.Probability.PMF.Coin` (`coin_apply`), and
Mathlib's `PMF.pure_map`, `PMF.pure_apply` and finite sums and products.

In `cor:local-prg`, the source test reinstates the index header and reads the
first ℓ labels. Each of the n+1 added constants replaces an input port, leaving
exactly ℓ_PRG−ℓ extra input ports. The good-law mixture gives the weight and
scales the signed advantage by its own mass.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Crypto
open Cslib.Probability.PMF (expect expect_const expect_sub)
open Obfuscation.Theorem (LocalPRGFamily headerIndex)
open scoped NNReal

private def prefixTest (n : ℕ) {w out full : ℕ} (fit : out ≤ full)
    (D : def_circuit (n + 1 + w + out) 1) : def_circuit (w + full) 1 :=
  let readIndex := Circuit.wiring Boolean.signature (Fin.castAdd full : Fin w → Fin (w + full))
  let readPrefix := Circuit.wiring Boolean.signature fun j : Fin out => Fin.natAdd w (Fin.castLE fit j)
  D.comp (((Compiler.literal (localPRGHeader n)).append readIndex).append readPrefix)

private theorem prefixTest_size (n : ℕ) {w out full : ℕ} (fit : out ≤ full)
    (D : def_circuit (n + 1 + w + out) 1) :
    circuitSize (prefixTest n fit D) = circuitSize D + (full - out) := by
  simp only [prefixTest, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_wiring, Compiler.gateCost_literal]
  omega

private theorem prefixTest_test (n : ℕ) {w out full t : ℕ} (fit : out ≤ full)
    (D : def_circuit (n + 1 + w + out) 1) (hD : def_test t D) :
    def_test (t + (full - out)) (prefixTest n fit D) := by
  unfold def_test
  rw [prefixTest_size]
  exact Nat.add_le_add_right hD _

private theorem prefixTest_eval (n : ℕ) {w out full : ℕ} (fit : out ≤ full)
    (D : def_circuit (n + 1 + w + out) 1) (I : def_bits w) (Y : def_bits full) :
    evalCircuit (prefixTest n fit D) (bitsAppend I Y) 0 =
      evalCircuit D (bitsAppend (headerIndex n I) (fun j => Y (Fin.castLE fit j))) 0 := by
  simp only [prefixTest, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring, Compiler.eval_literal]
  have hIndex : bitsAppend I Y ∘ Fin.castAdd full = I :=
    funext fun j => Fin.append_left I Y j
  have hLabels : (bitsAppend I Y ∘ fun j => Fin.natAdd w (Fin.castLE fit j)) =
      (fun j => Y (Fin.castLE fit j)) :=
    funext fun j => Fin.append_right I Y (Fin.castLE fit j)
  rw [hIndex, hLabels]
  rfl

private theorem uniformPrefix {out full : ℕ} (fit : out ≤ full) :
    (uniformBits full).map (fun (Y : def_bits full) j => Y (Fin.castLE fit j)) = uniformBits out :=
  Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding ⟨Fin.castLE fit, Fin.castLE_injective fit⟩

private theorem zeroPlanted {w n out : ℕ} (G : BitLaw w) (f : def_bits w → def_bits n → def_bits out) :
    lfnPlantedView id f 0 G = G.bind fun I => (uniformBits n).map fun seed => bitsAppend I (f I seed) := by
  have hNoise : lfnBernoulli out (0 : unitInterval) = PMF.pure (fun _ => false) := by
    classical
    ext z
    rw [lfnBernoulli, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
    simp only [Cslib.Probability.PMF.coin_apply, Set.Icc.coe_zero, ENNReal.ofReal_zero,
      sub_zero, ENNReal.ofReal_one]
    by_cases hz : z = fun _ => false
    · simp [hz]
    · rw [ite_eq_right hz]
      obtain ⟨j, hj⟩ : ∃ j, z j = true := by
        by_contra! h
        exact hz (funext fun j => Bool.eq_false_of_not_eq_true (h j))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp only [lfnPlantedView, hNoise, PMF.pure_map, id_eq]
  congr 1
  funext I
  rw [PMF.map]
  congr 1
  funext seed
  exact congrArg (fun Y => PMF.pure (bitsAppend I Y)) (funext fun j => Bool.xor_false (f I seed j))

private theorem expect_gap_eq_source {L : LocalPRGFamily} {d : ℕ} {tau : ℚ}
    {fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n}
    (n : ℕ) (hn : 0 < n) (G : BitLaw (L.indexWidth n))
    (D : def_circuit (n + 1 + L.indexWidth n + outputLength n (tau : ℝ)) 1) :
    |expect G (fun I => ((localPRGBlock L d tau fit).atLength n).conditionalGap D (headerIndex n I))| =
      (def_adv (prefixTest n (fit n hn) D)
        (G.bind fun I => (uniformBits n).map fun s => bitsAppend I (localPRGEval (L.evaluator n) I s))
        (lfnRandomView id (L.outputWidth n) G) : ℝ) := by
  rw [def_adv, Game.coe_advantage, testSuccess_expect, testSuccess_expect]
  simp only [lfnRandomView, id_eq, expect_bind, expect_pushforward]
  apply congrArg abs
  rw [← expect_sub]
  apply congrArg (expect G)
  funext I
  have real (s : def_bits n) :
      (fun j => localPRGEval (L.evaluator n) I s (Fin.castLE (fit n hn) j)) =
        ((localPRGBlock L d tau fit).atLength n).evaluate (headerIndex n I) s :=
    (funext (localPRGBlock_evaluate L d tau fit n hn I s)).symm
  change expect (((localPRGBlock L d tau fit).atLength n).seedLaw (headerIndex n I)) _ - _ = _
  erw [localPRGBlock_seedLaw]
  simp only [prefixTest_eval, real]
  congr 1
  let accept := fun y : def_bits (outputLength n (tau : ℝ)) =>
    BitString.bitVal ℝ (evalCircuit D (bitsAppend (headerIndex n I) y) 0)
  calc
    _ = expect ((uniformBits (L.outputWidth n)).map
        (fun Y j => Y (Fin.castLE (fit n hn) j))) accept :=
      congrArg (fun p => expect p accept) (uniformPrefix (fit n hn)).symm
    _ = _ := expect_pushforward _ _ _

theorem localPRGBlock_point {L : LocalPRGFamily} {d b : ℕ} {tau : ℚ} {mass : unitInterval}
    {fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n}
    (n : ℕ) (hn : 0 < n) (t : ℕ) (eps : ℝ≥0) (h : L.PointAt d b tau mass n t eps) :
    let D := (localPRGBlock L d tau fit).atLength n
    ∃ g : def_bits D.indexWidth → unitInterval,
      D.weightMean g = (mass : ℝ) ∧ (mass = 1 → ∀ I, g I = 1) ∧ D.WeightControls g t eps := by
  dsimp only
  let A : AtLength n (outputLength n (tau : ℝ)) := (localPRGBlock L d tau fit).atLength n
  change ∃ g : def_bits A.indexWidth → unitInterval, A.weightMean g = (mass : ℝ) ∧
    (mass = 1 → ∀ I, g I = 1) ∧ A.WeightControls g t eps
  have hLaw : A.indexLaw = (lfnSamplerLaw (L.sampler n)).map (headerIndex n) := localPRGBlock_law L d tau fit n
  unfold LocalPRGFamily.PointAt LocalPRGFamily.SourceAt at h
  by_cases hMass : mass = 1
  · rw [ite_eq_left hMass] at h
    obtain ⟨_, _, _, _, _, _, hHard⟩ := h
    refine ⟨fun _ => 1, ?_, fun _ _ => rfl, ?_⟩
    · simpa only [AtLength.weightMean, hMass, Set.Icc.coe_one] using expect_const A.indexLaw 1
    · intro D hD
      have hGap := NNReal.coe_le_coe.mpr (hHard _ (prefixTest_test n (fit n hn) D hD))
      change |expect A.indexLaw (fun I => (1 : ℝ) * A.conditionalGap D I)| ≤ (eps : ℝ)
      simp only [one_mul]
      calc
        _ = |expect ((lfnSamplerLaw (L.sampler n)).map (headerIndex n)) (A.conditionalGap D)| :=
          congrArg (fun p => |expect p (A.conditionalGap D)|) hLaw
        _ = |expect (lfnSamplerLaw (L.sampler n)) (fun I => A.conditionalGap D (headerIndex n I))| :=
          congrArg abs (expect_pushforward _ _ _)
        _ ≤ _ := (expect_gap_eq_source (d := d) (fit := fit) n hn _ D).trans_le hGap
  · rw [ite_eq_right hMass] at h
    obtain ⟨_, _, _, _, _, _, _, G, Bad, hMix, hHard⟩ := h
    obtain ⟨g, _, hMean, hProjection⟩ := projectedMixtureWeight
      (lfnSamplerLaw (L.sampler n)) G Bad mass (headerIndex n) hMix
    refine ⟨g, ?_, fun h => (hMass h).elim, ?_⟩
    · exact (congrArg (fun p => expect p (fun I => (g I : ℝ))) hLaw).trans hMean
    · intro D hD
      rw [zeroPlanted] at hHard
      have hGap := NNReal.coe_le_coe.mpr (hHard _ (prefixTest_test n (fit n hn) D hD))
      have hWeighted : A.weightedGap g D = (mass : ℝ) * expect G (fun I => A.conditionalGap D (headerIndex n I)) :=
        (congrArg (fun p => expect p (fun I => (g I : ℝ) * A.conditionalGap D I)) hLaw).trans (hProjection _)
      rw [hWeighted, abs_mul, abs_of_nonneg (unitInterval.nonneg mass)]
      calc
        _ ≤ 1 * |expect G (fun I => A.conditionalGap D (headerIndex n I))| :=
          mul_le_mul_of_nonneg_right (unitInterval.le_one mass) (abs_nonneg _)
        _ ≤ (eps : ℝ) := by
          exact (one_mul _).trans_le
            ((expect_gap_eq_source (d := d) (fit := fit) n hn G D).trans_le hGap)

end Obfuscation.SPRG

end
