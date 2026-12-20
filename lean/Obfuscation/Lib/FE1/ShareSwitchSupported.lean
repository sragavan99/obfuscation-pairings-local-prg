module

public import Obfuscation.Lib.FE1.SharePreparation
public import Obfuscation.Lib.FE1.ShareSwitchExpectations
import Obfuscation.Lib.FE1.ShareSwitchCircuit
import Obfuscation.Lib.SPRG.Acceptance
import Obfuscation.Lib.SPRG.TapeWiringLaw
import Obfuscation.Lib.Trees.ProductExpect
import Obfuscation.Proofs.lem_first_good
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Expect` (`sum_map_mul`),
`CslibFrontier.Probability.PMF.Variance` (`expect_sub`, `expect_const`, `expect_add`, `expect_sum`),
`CslibFrontier.Probability.PMF.ToReal` (`toReal_apply_le_one`),
`CslibFrontier.Probability.Product` (`mem_support_pi_iff`),
`CslibFrontier.Foundations.Data.BitString.Sign` (`BitString.bitVal`),
and Mathlib `PMF.apply_eq_zero_iff`, `PMF.mem_support_map_iff`,
`Finset.prod_le_one₀`, `Finset.abs_sum_le_sum_abs`, `Finset.prod_nonneg` and `Function.update_of_ne`.
Checks the share-switch comparison when evaluation is certified on the sampled indices.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Probability.PMF Classical
open SPRG (expect_bind expect_const_mul)
open scoped BigOperators NNReal

/-- For fixed terminal coins, evaluate the test on every tuple of supported indices. -/
def ShareTerminal.HasSizeOnSupport {w shares types grid : ℕ}
    (A : ShareTerminal w shares types grid) (idx : BitLaw w) (cap : ℕ) : Prop :=
  ∀ r ∈ A.coinLaw.support,
    ∃ D : def_circuit (shareTerminalInputWidth w shares types grid) 1,
      def_test cap D ∧ ∀ indices, (∀ u, indices u ∈ idx.support) → ∀ columns,
        evalCircuit D (encodeShareTerminalInput indices columns) 0 = A.accept indices columns r

private theorem expect_congr_support {α : Type} [Fintype α] (law : PMF α) (f g : α → ℝ)
    (h : ∀ a ∈ law.support, f a = g a) : expect law f = expect law g := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ law.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff law a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

private theorem expect_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (g : β → ℝ) : expect (p.map f) g = expect p (g ∘ f) :=
  sum_map_mul p f g

private theorem scoreStep_expect {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (score : ShareScore B.indexWidth shares types grid) (weight : MatrixIndices shares B.indexWidth → ℝ)
    (v : Fin shares) (j : Fin (types * grid)) (real : Bool) :
    shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, if real then j.val else j.val + 1)))
        weight =
      expect (pi fun _ : Fin shares => B.indexLaw) (fun indices =>        expect (otherShareLaw B fits tapeFits indices v) (fun slots =>
          expect (uniformOfFintype (ShareAdvice types grid tape)) (fun advice =>
            expect B.indexLaw (fun index =>
              expect (if real then B.tapeLaw tapeFits index else uniformBits out) (fun challenge =>
                weight (Function.update indices v index) * BitString.bitVal ℝ
                  (score (Function.update indices v index) (Function.update slots v
                    (prepareShareColumns B fits tapeFits j (fun t c => (advice t c).1)
                      (fun t c => (advice t c).2) index challenge)))))))) := by
  simp only [shareScoreAcceptance, matrixSlotLaw, expect_bind, expect_map]
  rw [Trees.expect_pi_update (fun _ : Fin shares => B.indexLaw) v]
  have sample (index : def_bits B.indexWidth) := (shareColumnsLaw_step B fits tapeFits index j real).symm
  simp only [matrixSlotLawGiven_replace, otherShareLaw_update, Function.update_self,
    sample, expect_bind, expect_map]
  congr 1
  funext indices
  rw [Trees.expect_comm B.indexLaw]
  congr 1
  funext slots
  conv_lhs =>
    enter [2, index]
    rw [Trees.expect_comm]
  rw [Trees.expect_comm B.indexLaw]
  rfl

private theorem abs_expect_le_on_support {α : Type} [Fintype α] (p : PMF α)
    (f : α → ℝ) (c : ℝ) (h : ∀ a ∈ p.support, |f a| ≤ c) : |expect p f| ≤ c := by
  classical
  calc
    |expect p f| ≤ expect p (fun a => |f a|) :=
      Trees.abs_expect_le p (fun _ => le_rfl)
    _ ≤ expect p (fun _ => c) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a ∈ p.support
      · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
      · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hz]
    _ = c := expect_const _ _

private theorem firstGoodDensity_replace {w shares : ℕ} (g : def_bits w → unitInterval)
    (v : Fin shares) (indices : MatrixIndices shares w) (index : def_bits w) :
    firstGoodDensity g v (Function.update indices v index) =
      (g index : ℝ) * ∏ u ∈ Finset.univ.filter (fun u : Fin shares => u < v), (1 - (g (indices u) : ℝ)) := by
  simp only [firstGoodDensity, Trees.firstGoodWeight, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  have hlt : u < v := (Finset.mem_filter.mp hu).2
  rw [Function.update_of_ne (ne_of_lt hlt)]

private theorem shareScoreStep_bound {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (score : ShareScore B.indexWidth shares types grid) (g : def_bits B.indexWidth → unitInterval)
    (v : Fin shares) (j : Fin (types * grid)) (terminalSize seedSize cap : ℕ) (eps : ℝ≥0)
    (secure : B.WeightControls g cap eps)
    (hprepare : SharePreparationFitsOnSupport (types := types) B fits tapeFits seedSize)
    (hcap : terminalSize + sharePreparationSize seedSize 1 B.indexWidth types grid out ≤ cap)
    (terminal : def_circuit (shareTerminalInputWidth B.indexWidth shares types grid) 1)
    (hsize : def_test terminalSize terminal)
    (hterminal : ∀ indices, (∀ u, indices u ∈ B.indexLaw.support) → ∀ slots,
      evalCircuit terminal (encodeShareTerminalInput indices slots) 0 = score indices slots) :
    |shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, j.val))) (firstGoodDensity g v) -
      shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, j.val + 1)))
        (firstGoodDensity g v)| ≤ (eps : ℝ) := by
  classical
  rw [show |shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, j.val))) (firstGoodDensity g v) -
      shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, j.val + 1))) (firstGoodDensity g v)| =
      |shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, if true then j.val else j.val + 1)))
          (firstGoodDensity g v) -
        shareScoreAcceptance score (matrixSlotLaw B fits tapeFits (some (v, if false then j.val else j.val + 1)))
          (firstGoodDensity g v)| from rfl, scoreStep_expect B fits tapeFits score _ v j true,
    scoreStep_expect B fits tapeFits score _ v j false]
  simp only [Bool.false_eq_true, ↓reduceIte, ← expect_sub]
  refine abs_expect_le_on_support _ _ _ (fun indices hindices => ?_)
  refine abs_expect_le_on_support _ _ _ (fun slots _ => ?_)
  refine abs_expect_le_on_support _ _ _ (fun advice _ => ?_)
  obtain ⟨prepare, hprepareSize, hprepareEval⟩ := hprepare j
    (fun t c => (advice t c).1) (fun t c => (advice t c).2)
  let D := preparedShareTest terminal prepare v indices slots
  have hD : def_test cap D := by
    exact (preparedShareTest_size terminal prepare v indices slots hprepareSize).trans
      ((Nat.add_le_add_right hsize _).trans hcap)
  let multiplier := ∏ u ∈ Finset.univ.filter (fun u : Fin shares => u < v), (1 - (g (indices u) : ℝ))
  have nonneg : 0 ≤ multiplier := Finset.prod_nonneg fun u _ => sub_nonneg.mpr (g (indices u)).property.2
  have bounded : multiplier ≤ 1 := Finset.prod_le_one₀
    (fun u _ => sub_nonneg.mpr (g (indices u)).property.2)
    (fun u _ => sub_le_self _ (g (indices u)).property.1)
  have testEval (index : def_bits B.indexWidth) (hindex : index ∈ B.indexLaw.support)
      (challenge : def_bits out) :
      evalCircuit D (bitsAppend index challenge) 0 =
        score (Function.update indices v index) (Function.update slots v
          (prepareShareColumns B fits tapeFits j (fun t c => (advice t c).1)
            (fun t c => (advice t c).2) index challenge)) := by
    rw [show D = preparedShareTest terminal prepare v indices slots from rfl,
      eval_preparedShareTest terminal prepare v indices slots index challenge _ (hprepareEval index hindex challenge)]
    apply hterminal
    intro u
    by_cases huv : u = v
    · subst u
      simpa only [Function.update_self] using hindex
    · rw [Function.update_of_ne huv]
      exact (mem_support_pi_iff _ indices).mp hindices u
  have comparison (index : def_bits B.indexWidth) :
      let accept := fun challenge => BitString.bitVal ℝ (evalCircuit D (bitsAppend index challenge) 0)
      ((g index : ℝ) * multiplier) * expect (B.tapeLaw tapeFits index) accept -
        ((g index : ℝ) * multiplier) * expect (uniformBits out) accept =
      multiplier * ((g index : ℝ) * B.conditionalGap D index) := by
    dsimp only
    rw [B.tapeLaw_eq, expect_map]
    unfold SPRG.AtLength.conditionalGap
    rw [show (fun challenge => BitString.bitVal ℝ (evalCircuit D (bitsAppend index challenge) 0)) ∘
      B.evaluate index = (fun s => BitString.bitVal ℝ (evalCircuit D (bitsAppend index (B.evaluate index s)) 0)) from rfl]
    ring
  rw [expect_congr_support B.indexLaw _ (fun index =>
    multiplier * ((g index : ℝ) * B.conditionalGap D index)) (fun index hindex => by
      simp only [← testEval index hindex, firstGoodDensity_replace, expect_const_mul]
      exact comparison index), expect_const_mul]
  change |multiplier * B.weightedGap g D| ≤ (eps : ℝ)
  rw [abs_mul, abs_of_nonneg nonneg]
  calc
    multiplier * |B.weightedGap g D| ≤ 1 * (eps : ℝ) :=
      mul_le_mul bounded (secure D hD) (abs_nonneg _) zero_le_one
    _ = (eps : ℝ) := one_mul _

private theorem shareAcceptance_step_bound {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A : ShareTerminal B.indexWidth shares types grid) (g : def_bits B.indexWidth → unitInterval)
    (v : Fin shares) (j : Fin (types * grid)) (terminalSize seedSize cap : ℕ) (eps : ℝ≥0)
    (secure : B.WeightControls g cap eps) (hsize : A.HasSizeOnSupport B.indexLaw terminalSize)
    (hprepare : SharePreparationFitsOnSupport (types := types) B fits tapeFits seedSize)
    (hcap : terminalSize + sharePreparationSize seedSize 1 B.indexWidth types grid out ≤ cap) :
    |shareAcceptance A (matrixSlotLaw B fits tapeFits (some (v, j.val))) (firstGoodDensity g v) -
      shareAcceptance A (matrixSlotLaw B fits tapeFits (some (v, j.val + 1)))
        (firstGoodDensity g v)| ≤ (eps : ℝ) := by
  rw [shareAcceptance_scoreLaw, shareAcceptance_scoreLaw, ← expect_sub]
  refine abs_expect_le_on_support _ _ _ fun score hscore => ?_
  obtain ⟨coin, hcoin, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hscore
  obtain ⟨terminal, hterminal, hEval⟩ := hsize coin hcoin
  exact shareScoreStep_bound B fits tapeFits _ g v j terminalSize seedSize cap eps secure hprepare hcap
    terminal hterminal hEval

private theorem abs_chain_le (f : ℕ → ℝ) (n : ℕ) (eps : ℝ)
    (steps : ∀ j : Fin n, |f j.val - f (j.val + 1)| ≤ eps) : |f 0 - f n| ≤ n * eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prefixBound := ih fun j => steps j.castSucc
    have lastBound := steps (Fin.last n)
    change |f n - f (n + 1)| ≤ eps at lastBound
    calc
      |f 0 - f (n + 1)| = |(f 0 - f n) + (f n - f (n + 1))| := by
        congr 1
        ring
      _ ≤ |f 0 - f n| + |f n - f (n + 1)| := abs_add_le _ _
      _ ≤ (↑(n + 1) : ℝ) * eps := by push_cast; linarith

/-- Switching all slots of the selected share costs at most one SPRG gap per column. -/
theorem shareAcceptance_switchOnSupport {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A : ShareTerminal B.indexWidth shares types grid) (g : def_bits B.indexWidth → unitInterval)
    (v : Fin shares) (terminalSize seedSize cap : ℕ) (eps : ℝ≥0)
    (secure : B.WeightControls g cap eps) (hsize : A.HasSizeOnSupport B.indexLaw terminalSize)
    (hprepare : SharePreparationFitsOnSupport (types := types) B fits tapeFits seedSize)
    (hcap : terminalSize + sharePreparationSize seedSize 1 B.indexWidth types grid out ≤ cap) :
    |shareAcceptance A (shareRealLaw B fits tapeFits) (firstGoodDensity g v) -
      shareAcceptance A (shareSwitchedLaw B fits tapeFits v) (firstGoodDensity g v)| ≤
      (types * grid : ℕ) * (eps : ℝ) := by
  let f := fun j => shareAcceptance A (matrixSlotLaw B fits tapeFits (some (v, j))) (firstGoodDensity g v)
  have h := abs_chain_le f (types * grid) (eps : ℝ) (fun j =>
    shareAcceptance_step_bound B fits tapeFits A g v j terminalSize seedSize cap eps secure hsize hprepare hcap)
  change |shareAcceptance A (shareRealLaw B fits tapeFits) (firstGoodDensity g v) -
    f (types * grid)| ≤ _
  simpa only [f, matrixSlotLaw_zero] using h

/-- The two weighted switches use the same PRG weight and discard the no-good mass once. -/
theorem shareAcceptance_twoSidedOnSupport {native outputWidth shares types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape)
    (A₀ A₁ : ShareTerminal block.indexWidth shares types grid)
    (terminalSize seedSize cap : ℕ) (theta : unitInterval) (eps : ℝ≥0)
    (g : def_bits block.indexWidth → unitInterval)
    (hmean : (theta : ℝ) ≤ block.weightMean g) (secure : block.WeightControls g cap eps)
    (hsize₀ : A₀.HasSizeOnSupport block.indexLaw terminalSize)
    (hsize₁ : A₁.HasSizeOnSupport block.indexLaw terminalSize)
    (hprepare : SharePreparationFitsOnSupport (types := types) block fits tapeFits seedSize)
    (hcap : terminalSize + sharePreparationSize seedSize 1 block.indexWidth types grid outputWidth ≤ cap) :
    |shareAcceptance A₀ (shareRealLaw block fits tapeFits) (fun _ => 1) -
      shareAcceptance A₁ (shareRealLaw block fits tapeFits) (fun _ => 1)| ≤
      (2 * shares * types * grid : ℕ) * (eps : ℝ) + (1 - (theta : ℝ)) ^ shares +
        |∑ share, (shareAcceptance A₀ (shareSwitchedLaw block fits tapeFits share) (firstGoodDensity g share) -
          shareAcceptance A₁ (shareSwitchedLaw block fits tapeFits share) (firstGoodDensity g share))| := by
  classical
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
  have errBound (A : ShareTerminal block.indexWidth shares types grid) (hA : A.HasSizeOnSupport block.indexLaw terminalSize) :
      |err A| ≤ (shares : ℝ) * ((types * grid : ℕ) * (eps : ℝ)) := by
    unfold err
    calc
      _ ≤ ∑ v, |shareAcceptance A real (density v) - shareAcceptance A (switched v) (density v)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin shares, (types * grid : ℕ) * (eps : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        exact shareAcceptance_switchOnSupport block fits tapeFits A g v terminalSize seedSize cap eps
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

end Obfuscation.FE1

end
