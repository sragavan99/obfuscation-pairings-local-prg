module

public import Obfuscation.Lib.FE1.ShareSwitchSampling
public import Mathlib.Data.Fintype.Pi
import Obfuscation.Lib.FE1.ShareSwitchCircuit
import Obfuscation.Lib.SPRG.Acceptance
import Obfuscation.Lib.SPRG.TapeWiringLaw
import Obfuscation.Lib.Trees.ProductExpect
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF.Expect

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Expect` (`sum_map_mul`),
`CslibFrontier.Probability.PMF.Variance` (`expect_sub`, `expect_const`),
`CslibFrontier.Foundations.Data.BitString.Sign` (`BitString.bitVal`),
and Mathlib's PMF support laws and `Finset.prod_le_one`.

Checks the weighted change in terminal acceptance from one share-column comparison
in lem:share-switch, including the averaging over terminal coins.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Probability.PMF Classical
open SPRG (expect_bind expect_const_mul)
open scoped BigOperators NNReal

/-- A terminal acceptance function with its coins fixed. -/
abbrev ShareScore (w shares types grid : ℕ) :=
  MatrixIndices shares w → MatrixSlots shares types grid → Bool

noncomputable instance shareScoreFintype {w shares types grid : ℕ} :
    Fintype (ShareScore w shares types grid) := by
  unfold ShareScore
  exact Fintype.ofFinite _

/-- Encode the fixed-coin terminal as a finite Boolean function. -/
def terminalScoreLaw {w shares types grid : ℕ} (A : ShareTerminal w shares types grid) :
    PMF (ShareScore w shares types grid) :=
  A.coinLaw.map fun r indices slots => A.accept indices slots r

/-- The test acceptance of a deterministic readout, with a weight on the index tuple. -/
def shareScoreAcceptance {w shares types grid : ℕ}
    (score : ShareScore w shares types grid)
    (law : PMF (MatrixIndices shares w × MatrixSlots shares types grid))
    (weight : MatrixIndices shares w → ℝ) : ℝ :=
  expect law fun pair => weight pair.1 * BitString.bitVal ℝ (score pair.1 pair.2)

private theorem expect_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (g : β → ℝ) : expect (p.map f) g = expect p (g ∘ f) :=
  sum_map_mul p f g

/-- The terminal coin law can be averaged over the finite space of fixed Boolean readouts. -/
theorem shareAcceptance_scoreLaw {w shares types grid : ℕ} (A : ShareTerminal w shares types grid)
    (law : PMF (MatrixIndices shares w × MatrixSlots shares types grid))
    (weight : MatrixIndices shares w → ℝ) :
    shareAcceptance A law weight = expect (terminalScoreLaw A) (fun score =>
      shareScoreAcceptance score law weight) := by
  unfold shareAcceptance shareScoreAcceptance
  rw [Trees.expect_comm]
  congr 1
  funext pair
  simp only [expect_const_mul]
  congr 1
  let evalScore := fun score : ShareScore w shares types grid => score pair.1 pair.2
  change ((A.coinLaw.map (A.accept pair.1 pair.2)) true).toReal =
    expect (terminalScoreLaw A) ((BitString.bitVal ℝ) ∘ evalScore)
  rw [← expect_map]
  have hmap : (terminalScoreLaw A).map evalScore = A.coinLaw.map (A.accept pair.1 pair.2) := by
    rw [terminalScoreLaw, PMF.map_comp]
    rfl
  rw [hmap]
  simp [expect, BitString.bitVal]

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

private theorem abs_expect_const_le {α : Type} [Fintype α] (law : PMF α) (f : α → ℝ)
    (bound : ℝ) (h : ∀ a, |f a| ≤ bound) : |expect law f| ≤ bound :=
  (Trees.abs_expect_le law h).trans_eq (expect_const _ _)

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
    (hprepare : SharePreparationFits (types := types) B fits tapeFits seedSize 1)
    (hcap : terminalSize + sharePreparationSize seedSize 1 B.indexWidth types grid out ≤ cap)
    (terminal : def_circuit (shareTerminalInputWidth B.indexWidth shares types grid) 1)
    (hsize : def_test terminalSize terminal)
    (hterminal : ∀ indices slots,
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
  refine abs_expect_const_le _ _ _ (fun indices => ?_)
  refine abs_expect_const_le _ _ _ (fun slots => ?_)
  refine abs_expect_const_le _ _ _ (fun advice => ?_)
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
  have testEval (index : def_bits B.indexWidth) (challenge : def_bits out) :
      evalCircuit D (bitsAppend index challenge) 0 =
        score (Function.update indices v index) (Function.update slots v
          (prepareShareColumns B fits tapeFits j (fun t c => (advice t c).1)
            (fun t c => (advice t c).2) index challenge)) := by
    rw [show D = preparedShareTest terminal prepare v indices slots from rfl,
      eval_preparedShareTest terminal prepare v indices slots index challenge _ (hprepareEval index challenge),
      hterminal]
  simp only [← testEval, firstGoodDensity_replace]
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
  simp only [expect_const_mul]
  rw [congrArg (expect B.indexLaw) (funext comparison), expect_const_mul]
  change |multiplier * B.weightedGap g D| ≤ (eps : ℝ)
  rw [abs_mul, abs_of_nonneg nonneg]
  calc
    multiplier * |B.weightedGap g D| ≤ 1 * (eps : ℝ) :=
      mul_le_mul bounded (secure D hD) (abs_nonneg _) zero_le_one
    _ = (eps : ℝ) := one_mul _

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

private theorem shareAcceptance_step_bound {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A : ShareTerminal B.indexWidth shares types grid) (g : def_bits B.indexWidth → unitInterval)
    (v : Fin shares) (j : Fin (types * grid)) (terminalSize seedSize cap : ℕ) (eps : ℝ≥0)
    (secure : B.WeightControls g cap eps) (hsize : A.HasSize terminalSize)
    (hprepare : SharePreparationFits (types := types) B fits tapeFits seedSize 1)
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
theorem shareAcceptance_switch {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A : ShareTerminal B.indexWidth shares types grid) (g : def_bits B.indexWidth → unitInterval)
    (v : Fin shares) (terminalSize seedSize cap : ℕ) (eps : ℝ≥0)
    (secure : B.WeightControls g cap eps) (hsize : A.HasSize terminalSize)
    (hprepare : SharePreparationFits (types := types) B fits tapeFits seedSize 1)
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

end Obfuscation.FE1

end
