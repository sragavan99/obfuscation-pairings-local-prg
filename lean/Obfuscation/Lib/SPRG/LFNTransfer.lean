module

public import Obfuscation.Defs.Theorem.LFNReduction
public import Obfuscation.Lib.SPRG.Acceptance
public import Obfuscation.Lib.SPRG.LFNBuckets
public import Obfuscation.Lib.SPRG.ProjectedWeight
import Obfuscation.Lib.LFNProcessing
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`, `Circuit.eval_append`),
`Cslib.Computability.Circuit.Basic` (`Circuit.eval_mapInputs`),
`CslibFrontier.Crypto.Game` (`Game.succProbability`, `Game.coe_advantage`),
`CslibFrontier.Probability.BitString.BinarySymmetricChannel` (`bscNoise_eq_pi`),
`CslibFrontier.Foundations.Data.BitString.Sign` (`BitString.bitVal`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv`),
`CslibFrontier.Probability.Product.Split` (`pi_map_comp_injective`),
`CslibFrontier.Probability.Product.Reindex` (`pi_map_comp_equiv`, `pi_map_finProdFinEquiv`),
`CslibFrontier.Probability.PMF.Map` (`map_equiv_apply`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_pi_map_comp_embedding`),
`CslibFrontier.Probability.PMF.Variance` (`expect`, `expect_sub`, `expect_sum`),
`CslibFrontier.Probability.PMF.SupportTsum` (`sum_toReal_mul_congr_support`),
`CslibFrontier.GameTheory.VonNeumannMorgenstern` (`mix_apply_toReal`),
`Mathlib.Probability.ProbabilityMassFunction.Basic` (`PMF.mem_support_iff`, `PMF.apply_ne_top`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`, `PMF.map_id`),
`Mathlib.Basic.ENNReal.Real` (`ENNReal.toReal_pos`, `ENNReal.toReal_nonneg`), and
Mathlib's finite sums and real exponentials (`Equiv.sum_comp`, `Real.exp_add`, `Real.exp_one_lt_three`).

A fixed shift gives a deterministic LFN
test using the index processor and at most one negation gate per retained
label. With the exact seed output law and a signed representation of the
noise, the projected weight identifies the block gap with the Good-law
sum of these source gaps, multiplied by the good mass.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Crypto
open Cslib.Probability.PMF (expect expect_sub expect_sum
  pi pi_map_comp_equiv pi_map_finProdFinEquiv pi_map_comp_injective coin map_equiv_apply
  uniformOfFintype_pi_map_comp_embedding sum_toReal_mul_congr_support)
open Cslib.GameTheory.VonNeumannMorgenstern (mix_apply_toReal)
open scoped NNReal

private theorem lfnBucketFlatten_bernoulli (A m : ℕ) (hA : 2 ≤ A) (eta : unitInterval) :
    (pi fun _ : Fin (LFNSeed.bucketCount A m) => BitString.bscNoise (ι := Fin (LFNSeed.bucketSize A m)) eta).map
      (lfnBucketFlatten A m hA) = lfnBernoulli (Theorem.lfnBucketWidth A m) eta := by
  let flatten := lfnBucketFlatten A m hA
  let index := finCongr (LFNSeed.bucketCount_mul_bucketSize hA m)
  have hSplit : (lfnBernoulli (Theorem.lfnBucketWidth A m) eta).map flatten.symm =
      pi fun _ : Fin (LFNSeed.bucketCount A m) => BitString.bscNoise (ι := Fin (LFNSeed.bucketSize A m)) eta := by
    simp only [BitString.bscNoise_eq_pi]
    change (pi fun _ : Fin (Theorem.lfnBucketWidth A m) => coin eta).map
      (BitString.blocksEquiv ∘ fun bits j => bits (index j)) = _
    rw [← PMF.map_comp, pi_map_comp_equiv (coin eta) index]
    exact pi_map_finProdFinEquiv (coin eta) _ _
  change (pi _).map flatten = lfnBernoulli (Theorem.lfnBucketWidth A m) eta
  rw [← hSplit, PMF.map_comp]
  simp only [Equiv.self_comp_symm, PMF.map_id]

/-- Transport the signed bucket correction to the flat label word in the LFN game. -/
theorem lfnBucketProduct_signed {A m : ℕ} (hA : 2 ≤ A) (eta : unitInterval)
    (S : (Fin (LFNSeed.bucketCount A m) → def_bits (LFNSeed.bucketSize A m)) → ℝ)
    (hMass : ∑ w, S w = 1) (hNorm : ∑ w, |S w| ≤ Real.exp (1 / 2))
    (hKernel : ∀ y, (pi (fun _ : Fin (LFNSeed.bucketCount A m) => lfnBucketNoiseLaw A m) y).toReal =
      ∑ w, S w * (pi (fun _ : Fin (LFNSeed.bucketCount A m) =>
        BitString.bscNoise (ι := Fin (LFNSeed.bucketSize A m)) eta) (y + w)).toReal) :
    ∃ shift : def_bits (Theorem.lfnBucketWidth A m) → ℝ,
      (∑ w, shift w) = 1 ∧ (∑ w, |shift w|) ≤ Real.exp (1 / 2) ∧
      ∀ f : def_bits (Theorem.lfnBucketWidth A m) → ℝ,
        expect (lfnBucketProductLaw A m hA) f = ∑ w, shift w *
          expect (lfnBernoulli (Theorem.lfnBucketWidth A m) eta) (fun e => f (lfnXor e w)) := by
  let flatten := lfnBucketFlatten A m hA
  let shift := S ∘ flatten.symm
  let ideal := lfnBernoulli (Theorem.lfnBucketWidth A m) eta
  have hIdeal := lfnBucketFlatten_bernoulli A m hA eta
  refine ⟨shift, (Equiv.sum_comp flatten.symm S).trans hMass,
    (Equiv.sum_comp flatten.symm (fun w => |S w|)).trans_le hNorm, ?_⟩
  have hFlatKernel (y : def_bits (Theorem.lfnBucketWidth A m)) :
      ((lfnBucketProductLaw A m hA) y).toReal =
        ∑ w, shift w * (ideal (y + w)).toReal := by
    rw [lfnBucketProductLaw, map_equiv_apply, hKernel,
      ← Equiv.sum_comp flatten (fun w => shift w * (ideal (y + w)).toReal)]
    apply Finset.sum_congr rfl
    intro w _
    have hS : shift (flatten w) = S w := by
      simp only [shift, Function.comp_apply, Equiv.symm_apply_apply]
    have hY : flatten (flatten.symm y + w) = y + flatten w := by
      change flatten (flatten.symm y) + flatten w = _
      rw [Equiv.apply_symm_apply]
    rw [hS, ← hY]
    change _ = S w * (lfnBernoulli (Theorem.lfnBucketWidth A m) eta
      (flatten (flatten.symm y + w))).toReal
    rw [← hIdeal, map_equiv_apply, Equiv.symm_apply_apply]
  intro f
  change (∑ y, ((lfnBucketProductLaw A m hA) y).toReal * f y) =
    ∑ w, shift w * expect ideal (fun e => f (lfnXor e w))
  simp only [hFlatKernel, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  apply congrArg (shift w * ·)
  let score := fun y => (ideal (y + w)).toReal * f y
  calc
    _ = ∑ e, score (e + w) := (Equiv.sum_comp (Equiv.addRight w) score).symm
    _ = _ := by
      unfold expect
      apply Finset.sum_congr rfl
      intro e _
      have hCancel : e + w + w = e := by
        funext j
        change (e j + w j) + w j = e j
        cases e j <;> cases w j <;> rfl
      simp only [score, hCancel, lfnXor_eq_add]

private def prefixBits {out full : ℕ} (fit : out ≤ full) (word : def_bits full) : def_bits out :=
  fun j => word (Fin.castLE fit j)

private def shiftTest {w wi out full : ℕ} (fit : out ≤ full) (Q : def_circuit w wi)
    (T : def_circuit (wi + out) 1) (shift : def_bits out) : def_circuit (w + full) 1 :=
  let index := Q.mapInputs (Fin.castAdd full)
  let labels := (lfnFixedNoiseLabels (w := w) shift).mapInputs (Fin.castLE (Nat.add_le_add_left fit w))
  T.comp (index.append labels)

private theorem shiftTest_eval {w wi out full : ℕ} (fit : out ≤ full) (Q : def_circuit w wi)
    (T : def_circuit (wi + out) 1) (shift : def_bits out) (F : def_bits w) (y : def_bits full) :
    evalCircuit (shiftTest fit Q T shift) (bitsAppend F y) 0 =
      evalCircuit T (bitsAppend (evalCircuit Q F) (lfnXor (prefixBits fit y) shift)) 0 := by
  have hFirst : bitsAppend F y ∘ Fin.castAdd full = F :=
    funext fun i => Fin.append_left F y i
  have hLast : bitsRight (bitsAppend F y ∘ Fin.castLE (Nat.add_le_add_left fit w)) = prefixBits fit y := by
    funext j
    exact Fin.append_right F y (Fin.castLE fit j)
  simp only [shiftTest, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    eval_lfnFixedNoiseLabels, hFirst, hLast]

private theorem shiftTest_size {w wi out full : ℕ} (fit : out ≤ full) (Q : def_circuit w wi)
    (T : def_circuit (wi + out) 1) (shift : def_bits out) (t : ℕ) (hT : def_test t T) :
    def_test (t + (circuitSize Q + w + full + 2 * out)) (shiftTest fit Q T shift) := by
  have hNoise := circuitGateCost_lfnFixedNoiseLabels_le (w := w) shift
  have hQ := circuitGateCost_le_circuitSize Q
  unfold def_test
  simp only [circuitSize_eq_ports_add_gateCost, shiftTest, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_mapInputs]
  unfold def_test at hT
  rw [circuitSize_eq_ports_add_gateCost] at hT
  omega

private theorem uniform_prefix {out full : ℕ} (fit : out ≤ full) :
    (uniformBits full).map (prefixBits fit) = uniformBits out :=
  uniformOfFintype_pi_map_comp_embedding ⟨Fin.castLE fit, Fin.castLE_injective fit⟩

private theorem noise_prefix {out full : ℕ} (fit : out ≤ full) (eta : unitInterval) :
    (lfnBernoulli full eta).map (prefixBits fit) = lfnBernoulli out eta := by
  simp only [Cslib.BitString.bscNoise_eq_pi]
  exact pi_map_comp_injective (fun _ : Fin full => coin eta) (Fin.castLE_injective fit)

private def acceptWithIndex {w wi out : ℕ} (Q : def_circuit w wi) (T : def_circuit (wi + out) 1)
    (F : def_bits w) (y : def_bits out) : ℝ :=
  BitString.bitVal ℝ (evalCircuit T (bitsAppend (evalCircuit Q F) y) 0)

private def acceptWithNoise {n M k L out wi : ℕ} (hn : 0 < n) (hEll : out ≤ L) (hLM : L ≤ M)
    (Q : def_circuit (localDescLength n M k) wi) (T : def_circuit (wi + out) 1)
    (F : LocalDesc n M k) (s : def_bits n) (e : def_bits L) : ℝ :=
  acceptWithIndex Q T F (lfnXor (prefixBits (hEll.trans hLM) (localEval hn F s)) (prefixBits hEll e))

private theorem shiftSource_gap {n M k L out wi : ℕ} (hn : 0 < n) (hEll : out ≤ L) (hLM : L ≤ M)
    (Q : def_circuit (localDescLength n M k) wi) (T : def_circuit (wi + out) 1)
    (G : PMF (LocalDesc n M k)) (eta : unitInterval) (shift : def_bits L) :
    let W := shiftTest (hEll.trans hLM) Q T (prefixBits hEll shift)
    (Game.succProbability (testGame W (lfnPlanted hn eta G)) : ℝ) -
      (Game.succProbability (testGame W (lfnRand G)) : ℝ) =
      expect G (fun F => expect (uniformBits n) (fun s => expect (lfnBernoulli L eta)
          (fun e => acceptWithNoise hn hEll hLM Q T F s (lfnXor e shift))) -
        expect (uniformBits out) (acceptWithIndex Q T F)) := by
  dsimp only
  rw [testSuccess_expect, testSuccess_expect, expect_sub]
  simp only [lfnPlanted, lfnPlantedView, lfnRand, lfnRandomView, id_eq, expect_bind,
    expect_pushforward, shiftTest_eval]
  apply congrArg₂ (· - ·) <;> apply congrArg (expect G) <;> funext F
  · apply congrArg (expect (uniformBits n))
    funext s
    let score := fun e => acceptWithNoise hn hEll hLM Q T F s (lfnXor e shift)
    calc
      _ = expect (lfnBernoulli M eta) (fun e => score (prefixBits hLM e)) := by
        apply congrArg (expect (lfnBernoulli M eta))
        funext e
        apply congrArg (acceptWithIndex Q T F)
        funext j
        exact Bool.xor_assoc (localEval hn F s (Fin.castLE (hEll.trans hLM) j))
          (e (Fin.castLE (hEll.trans hLM) j)) (shift (Fin.castLE hEll j))
      _ = expect ((lfnBernoulli M eta).map (prefixBits hLM)) score :=
        (expect_pushforward _ _ _).symm
      _ = _ := congrArg (fun p => expect p score) (noise_prefix hLM eta)
  · let transform := fun y => lfnXor (prefixBits (hEll.trans hLM) y) (prefixBits hEll shift)
    have hTransform : (uniformBits M).map transform = uniformBits out := by
      change (uniformBits M).map ((fun y => lfnXor y (prefixBits hEll shift)) ∘
        prefixBits (hEll.trans hLM)) = uniformBits out
      rw [← PMF.map_comp, uniform_prefix, uniformBits_map_lfnXor]
    exact (expect_pushforward (uniformBits M) transform (acceptWithIndex Q T F)).symm.trans
      (congrArg (fun p => expect p (acceptWithIndex Q T F)) hTransform)

/-- Transfer every capped test using an exact seed-output law and a signed noise representation. -/
theorem signedLFNTransfer {m n M k L out : ℕ} (D : AtLength m out) (hn : 0 < n)
    (hEll : out ≤ L) (hLM : L ≤ M) (Q : def_circuit (localDescLength n M k) D.indexWidth)
    (P G Bad : PMF (LocalDesc n M k)) (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0)
    (noise : BitLaw L) (shift : def_bits L → ℝ)
    (hIndex : D.indexLaw = P.map (evalCircuit Q)) (hMix : P = lfnMixture mu G Bad)
    (hReal : ∀ F ∈ P.support,
      (D.seedLaw (evalCircuit Q F)).map (D.evaluate (evalCircuit Q F)) =
        (uniformBits n).bind (fun s => noise.map (fun e => lfnXor
          (fun j => localEval hn F s (Fin.castLE (hEll.trans hLM) j))
          (fun j => e (Fin.castLE hEll j)))))
    (hShiftMass : ∑ w, shift w = 1) (hNorm : ∑ w, |shift w| ≤ Real.exp (1 / 2))
    (hSigned : ∀ f : def_bits L → ℝ,
      expect noise f = ∑ w, shift w * expect (lfnBernoulli L eta) (fun e => f (lfnXor e w)))
    (hHard : def_indist (t + (circuitSize Q + localDescLength n M k + M + 2 * out)) eps
      (lfnPlanted hn eta G) (lfnRand G)) :
    ∃ g : def_bits D.indexWidth → unitInterval,
      (∀ I, (g I : ℝ) = if D.indexLaw I = 0 then 0 else
        (mu : ℝ) * ((G.map (evalCircuit Q)) I).toReal / (D.indexLaw I).toReal) ∧
      D.weightMean g = (mu : ℝ) ∧
      D.WeightControls g t (Real.toNNReal (Real.exp (1 / 2) * (mu : ℝ)) * eps) ∧
      D.WeightControls g t (2 * Real.toNNReal (mu : ℝ) * eps) := by
  obtain ⟨g, hDensity, hWeightMean, hProjection⟩ :=
    projectedMixtureWeight P G Bad mu (evalCircuit Q) hMix
  have hSharp : ∀ T, def_test t T → |D.weightedGap g T| ≤ Real.exp (1 / 2) * (mu : ℝ) * (eps : ℝ) := by
    intro T hT
    have hWeight : D.weightedGap g T = (mu : ℝ) * expect G (fun F => D.conditionalGap T (evalCircuit Q F)) := by
      unfold AtLength.weightedGap
      rw [hIndex, hProjection]
    rw [hWeight, abs_mul, abs_of_nonneg (unitInterval.nonneg mu)]
    by_cases hZero : (mu : ℝ) = 0
    · simp [hZero]
    have hPositive : 0 < (mu : ℝ) := lt_of_le_of_ne (unitInterval.nonneg mu) (Ne.symm hZero)
    have hSupport (F : LocalDesc n M k) (hF : F ∈ G.support) : F ∈ P.support := by
      have hGood : 0 < (G F).toReal := ENNReal.toReal_pos (PMF.mem_support_iff _ _ |>.mp hF) (G.apply_ne_top F)
      have hSample : 0 < (P F).toReal := by
        rw [hMix, mix_apply_toReal]
        exact add_pos_of_pos_of_nonneg (mul_pos hPositive hGood)
          (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one mu)) ENNReal.toReal_nonneg)
      exact (PMF.mem_support_iff _ _).mpr (fun hF => by simp [hF] at hSample)
    let sourceTest := fun w => shiftTest (hEll.trans hLM) Q T (prefixBits hEll w)
    let sourceGap := fun w => (Game.succProbability (testGame (sourceTest w) (lfnPlanted hn eta G)) : ℝ) -
      (Game.succProbability (testGame (sourceTest w) (lfnRand G)) : ℝ)
    let conditional := fun (F : LocalDesc n M k) w =>
      expect (uniformBits n) (fun s => expect (lfnBernoulli L eta)
          (fun e => acceptWithNoise hn hEll hLM Q T F s (lfnXor e w))) -
        expect (uniformBits out) (acceptWithIndex Q T F)
    have hSourceGap (w : def_bits L) : |sourceGap w| ≤ (eps : ℝ) := by
      have h := NNReal.coe_le_coe.mpr (hHard (sourceTest w)
        (shiftTest_size (hEll.trans hLM) Q T (prefixBits hEll w) t hT))
      simpa only [def_adv, Game.coe_advantage, sourceGap] using h
    have hConditional (F : LocalDesc n M k) (hF : F ∈ G.support) :
        D.conditionalGap T (evalCircuit Q F) = ∑ w, shift w * conditional F w := by
      let accept := acceptWithIndex Q T F
      let ideal := expect (uniformBits out) accept
      have hActual : D.conditionalGap T (evalCircuit Q F) =
          expect (uniformBits n) (fun s => expect noise (acceptWithNoise hn hEll hLM Q T F s)) - ideal := by
        calc
          _ = expect ((D.seedLaw (evalCircuit Q F)).map (D.evaluate (evalCircuit Q F))) accept - ideal :=
            congrArg (· - ideal) (expect_pushforward _ _ _).symm
          _ = _ := by
            rw [hReal F (hSupport F hF), expect_bind]
            simp only [expect_pushforward]
            rfl
      rw [hActual]
      simp only [hSigned, expect_sum, expect_const_mul, conditional, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hShiftMass, one_mul, ideal, accept]
    have hAggregate : expect G (fun F => D.conditionalGap T (evalCircuit Q F)) = ∑ w, shift w * sourceGap w := by
      calc
        _ = expect G (fun F => ∑ w, shift w * conditional F w) := sum_toReal_mul_congr_support G hConditional
        _ = ∑ w, shift w * expect G (fun F => conditional F w) := by
          simp only [expect_sum, expect_const_mul]
        _ = _ := Finset.sum_congr rfl fun w _ =>
          congrArg (shift w * ·) (shiftSource_gap hn hEll hLM Q T G eta w).symm
    rw [hAggregate]
    calc
      _ ≤ (mu : ℝ) * ∑ w, |shift w * sourceGap w| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (unitInterval.nonneg mu)
      _ ≤ (mu : ℝ) * ∑ w, |shift w| * (eps : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (unitInterval.nonneg mu)
        apply Finset.sum_le_sum
        intro w _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hSourceGap w) (abs_nonneg _)
      _ ≤ (mu : ℝ) * (Real.exp (1 / 2) * (eps : ℝ)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNorm (NNReal.coe_nonneg _))
          (unitInterval.nonneg mu)
      _ = _ := by ring
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro I
    rw [hIndex]
    exact hDensity I
  · rw [AtLength.weightMean, hIndex]
    exact hWeightMean
  · intro T hT
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le (unitInterval.nonneg mu))]
    exact hSharp T hT
  · intro T hT
    have hExpSq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    have hExp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_three]
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (unitInterval.nonneg mu)]
    exact (hSharp T hT).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hExp (unitInterval.nonneg mu)) (by positivity))

end Obfuscation.SPRG

end
