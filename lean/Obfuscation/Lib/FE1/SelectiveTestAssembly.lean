module

public import Obfuscation.Defs.FE1.NativeView
public import Obfuscation.Lib.FE1.SelectiveBudgetAssembly
public import Obfuscation.Lib.FE1.SelectiveOrderAccounting
public import Obfuscation.Lib.FE1.SelectiveFirstGood
public import Obfuscation.Lib.FE1.SelectiveSwitchedTests
public import Obfuscation.Lib.FE1.ShareSwitchSupported
public import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.PublicWorkSetup
import Obfuscation.Lib.FE1.SchemeSetupFacts
import Obfuscation.Proofs.lem_order
import Obfuscation.Proofs.lem_dims
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `Game.advantage_bind_le_of_support`,
`Game.advantage_triangle`, `Game.advantage_comm`, `Game.coe_advantage`,
`Game.coe_succProbability`, `PMF.bind_apply_toReal`, and Mathlib's PMF
bind and map equations, `Real.sq_sqrt`, and arithmetic.
Checks the final test-game assembly of lem:fe-selective from its ordered
and garbling comparison gaps and the size-bounded terminal evaluators.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF ExpGarbling Sharing Theorem
open scoped Cslib.Probability.PMF NNReal

variable {C : Configuration} {I : Instance} {o n : ℕ}

/-- Garbling comparisons needed for one switched share and one public plan. -/
def SetupPlan.GarblingComparisonBounds (S : SetupPlan C I o) (u : Fin (C.shares I))
    (x₀ x₁ : def_bits I.messageWidth) (D : def_circuit n 1) (comparisonError : ℝ≥0) : Prop :=
  ∀ (b : Bool) (groups : C.LevelDescriptions I),
    groups ∈ (orderDescriptionLaw C I).support →
    ∀ (outside : Fin (C.sharingIndex I) → ShareArray (C.matrixSide I) (C.matrixTypes I))
    (s : Fin (Routing.orderedPositions (C.gridLog I)).length),
    let x := if b then x₁ else x₀
    let step := garblingChallengeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) S.layout x s
    def_adv D ((step true).bind (S.switchedGarblingReadout groups u outside))
      ((step false).bind (S.switchedGarblingReadout groups u outside)) ≤
      comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I)

private theorem selectedLayout_capacity (shape : C.ValidInstance I) :
    16 * I.functionCap ≤ (C.matrixSide I) ^ 2 := by
  have w := (lem_dims C.generator C.compression C.constants I shape).1
  rw [← I.routingWidth_eq] at w
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 * Real.sqrt I.functionCap by positivity) w 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  norm_num at h
  exact_mod_cast h

/-- The garbling-chain charge fits the switched-terminal premise of the native game. -/
theorem nativeSwitchedAdv_of_garbling (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x₀ x₁ : def_bits I.messageWidth)
    (same : evalCircuit f.val x₀ = evalCircuit f.val x₁) (D : def_circuit n 1)
    (comparisonError : ℝ≥0)
    (reduce : ∀ indices ∈ (orderIndexLaw C I).support, ∀ u : Fin (C.shares I),
      ∀ S : SetupPlan C I o, C.wiringsFromIndices I indices = some S.wirings →
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk →
      selectedLayout (C.gridLog I) f.val = some S.layout →
      sharingForLayout (C.formulaBound I) S.layout = some S.sharing →
      S.GarblingComparisonBounds u x₀ x₁ D comparisonError) :
    ∀ indices ∈ (orderIndexLaw C I).support, ∀ u : Fin (C.shares I),
      let counts := C.securityCounts I (C.levels_pos valid)
      let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
      let slots := matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I)
        (C.matrixFits I shape) (C.seedFits I valid) indices (some (u, C.matrixTypes I * C.matrixSide I))
      def_adv D (slots.bind (orderTerminalKernel f x₀ (C.levels_pos valid) indices))
        (slots.bind (orderTerminalKernel f x₁ (C.levels_pos valid) indices)) ≤
        2 * (((counts.tracks * counts.matrixWidth ^ 2 : ℕ) : ℝ≥0) * (comparisonError + δ) +
          (counts.fieldOperationBound : ℝ≥0) * δ) := by
  intro indices hi u counts δ slots
  obtain ⟨wirings, hw⟩ := C.wiringsFromIndices_some I shape indices
  obtain ⟨seed, prepared⟩ := prepareSetup_some valid shape f []
  obtain ⟨hLayout, hSharing⟩ := prepared_layout_sharing_eq f [] prepared
  let hk := C.levels_pos valid
  let P := publicPlan C I (C.rows I wirings) hk
  let S : SetupPlan C I o := ⟨hk, wirings, P, seed.layout, seed.sharing, seed.groups⟩
  have capacity := selectedLayout_capacity shape
  have qpos : 0 < C.gridLog I := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    change 16 * I.functionCap ≤ (Routing.M (C.gridLog I)) ^ 2 at capacity
    rw [hz] at capacity
    change 16 * I.functionCap ≤ 1 at capacity
    have hp := shape.2.2.1
    omega
  have hsame : S.layout.eval x₀ = S.layout.eval x₁ :=
    selectedLayout_eval_eq_of_same qpos shape.2.2.1 capacity f S.layout hLayout x₀ x₁ same
  have hComp := reduce indices hi u S hw rfl hLayout hSharing
  have hGap := S.switchedTerminalAdv_le valid shape f x₀ x₁ D indices u
    (C.matrixFits I shape) (C.seedFits I valid) hw rfl hLayout hSharing hsame comparisonError hComp
  have hChoice := C.planChoice_mem I hk indices hi wirings hw
  have hField := P.garblingOpeningWords_le_fieldOperationBound hk hChoice
  refine hGap.trans ?_
  have hWidth : counts.matrixWidth = C.matrixSide I := (I.routingWidth_eq _ _ _).symm
  rw [hWidth]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hField) zero_le)) zero_le

private theorem testTerminalViewGiven_eq (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels) (D : def_circuit n 1)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (shape : C.ValidInstance I) (valid : C.Valid) :
    testGame D (orderTerminalViewGiven f x hasRoot indices) =
      (matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I) (C.matrixFits I shape)
        (C.seedFits I valid) indices none).bind fun slots =>
          testGame D (orderTerminalKernel f x hasRoot indices slots) := by
  simp only [orderTerminalViewGiven, dite_eq_left (C.matrixFits I shape), dite_eq_left (C.seedFits I valid),
    testGame, PMF.map_bind]

private theorem conditionalGame_close {w shares types grid : ℕ}
    (A : ShareTerminal w shares types grid) (indices : MatrixIndices shares w)
    (columns : PMF (MatrixSlots shares types grid)) (G : MatrixSlots shares types grid → Game)
    (ε : ℝ≥0) (point : ∀ slots, dist (A.coinLaw.map (A.accept indices slots)) (G slots) ≤ (ε : ℝ)) :
    Game.advantage (A.conditionalGame indices columns) (columns.bind G) ≤ ε := by
  apply NNReal.coe_le_coe.mp
  rw [Game.advantage_eq_nnDist, coe_nnDist]
  exact bind_dist_le_const columns _ _ _ (fun slots _ => point slots)

private theorem shareAcceptance_real_eq {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (A : ShareTerminal B.indexWidth shares types grid) :
    shareAcceptance A (shareRealLaw B fits tapeFits) (fun _ => 1) =
      (Game.succProbability ((pi fun _ : Fin shares => B.indexLaw).bind fun indices =>
        A.conditionalGame indices (matrixSlotLawGiven B fits tapeFits indices none)) : ℝ) := by
  rw [shareRealLaw, shareAcceptance_eq_conditional, Game.coe_succProbability, PMF.bind_apply_toReal]
  simp only [expect, one_mul]

private theorem nativeMessageOrderAdv_le (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (D : def_circuit n 1) (viewFits : NativeViewFits C I n) (comparisonError : ℝ≥0)
    (reduce : ∀ indices ∈ (orderIndexLaw C I).support, ∀ wirings : C.CompiledWirings I,
      C.wiringsFromIndices I indices = some wirings →
        (publicPlan C I (C.rows I wirings) (C.levels_pos valid)).OrderComparisonBounds
          f x (C.levels_pos valid) indices D comparisonError (SecurityCounts.fieldErrorUnit (C.groupW I))) :
    let counts := C.securityCounts I (C.levels_pos valid)
    let wireCount := counts.tracks * counts.matrixWidth ^ 2
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    def_adv D (selectiveView C I f x n)
      ((orderIndexLaw C I).bind (orderTerminalViewGiven f x (C.levels_pos valid))) ≤
      ((counts.maxPairingComparisons - wireCount : ℕ) : ℝ≥0) * (comparisonError + δ) +
        2 * (counts.fieldOperationBound : ℝ≥0) * δ := by
  dsimp only
  obtain ⟨hstart, chains⟩ := lem_order C I o n f x valid shape viewFits
  rw [hstart]
  simp only [def_adv, testGame, PMF.map_bind]
  apply Game.advantage_bind_le_of_support
  intro indices hi
  obtain ⟨wirings, hw, chain⟩ := chains indices hi
  let hasRoot := C.levels_pos valid
  let counts := C.securityCounts I hasRoot
  let P := publicPlan C I (C.rows I wirings) hasRoot
  have hm := C.planChoice_mem I hasRoot indices hi wirings hw
  have hc := counts.pairingComparisons_le_max P.toFECounts hm
  rw [P.pairingComparisons_eq hasRoot] at hc
  change P.orderPairingComparisons + counts.tracks * counts.matrixWidth ^ 2 ≤ counts.maxPairingComparisons at hc
  refine (P.orderChain_adv_le valid shape f x hasRoot indices D comparisonError hm chain
    (reduce indices hi wirings hw)).trans ?_
  have limit : P.orderPairingComparisons ≤ counts.maxPairingComparisons - counts.tracks * counts.matrixWidth ^ 2 := by
    omega
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast limit) zero_le) le_rfl

private theorem wireMaskTypes_pos (q ellP W : ℕ) :
    0 < ExpGarbling.wireCoinCount q ellP + OpenPower.maskTypeCount q ellP W :=
  Nat.add_pos_left (Nat.mul_pos (Nat.add_pos_left Nat.one_pos _) (Nat.add_pos_right _ Nat.one_pos)) _

private theorem nativeSelective_charges_eq (a b p F δ cmp prg mass : ℝ≥0) (h : a + b = p) :
    a * (cmp + δ) + 2 * F * δ +
      (F * δ + (prg + mass + (2 * (F * δ) + 2 * (b * (cmp + δ) + F * δ))) + F * δ) +
      (a * (cmp + δ) + 2 * F * δ) = prg + 2 * p * (cmp + δ) + mass + 10 * F * δ := by
  rw [← h]
  ring

set_option maxHeartbeats 800000 in
theorem nativeSelectiveAdv_of_reductions (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x₀ x₁ : def_bits I.messageWidth)
    (D : def_circuit n 1) (viewFits : NativeViewFits C I n)
    (terminalSize seedSize cap : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0)
    (g : def_bits (C.nativeGenerator I).indexWidth → unitInterval)
    (hmean : (theta : ℝ) ≤ (C.nativeGenerator I).weightMean g)
    (secure : (C.nativeGenerator I).WeightControls g cap epsS)
    (A : Bool → ShareTerminal (C.nativeGenerator I).indexWidth (C.shares I) (C.matrixTypes I) (C.matrixSide I))
    (size : ∀ b, (A b).HasSizeOnSupport (C.nativeGenerator I).indexLaw terminalSize)
    (prepare : SharePreparationFitsOnSupport (types := C.matrixTypes I) (C.nativeGenerator I)
      (C.matrixFits I shape) (C.seedFits I valid) seedSize)
    (capFits : terminalSize + sharePreparationSize seedSize 1 (C.nativeGenerator I).indexWidth
      (C.matrixTypes I) (C.matrixSide I) (SPRG.outputLength (C.nativeLength I) C.generator.stretch) ≤ cap) :
    let hasRoot := C.levels_pos valid
    let counts := C.securityCounts I hasRoot
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    let F := (counts.fieldOperationBound : ℝ≥0)
    let comparisonError := epsP + 2 * F * δ
    let wireCount := counts.tracks * counts.matrixWidth ^ 2
    let message := fun b => if b then x₁ else x₀
    (∀ b indices, indices ∈ (orderIndexLaw C I).support → ∀ wirings : C.CompiledWirings I,
      C.wiringsFromIndices I indices = some wirings →
        (publicPlan C I (C.rows I wirings) hasRoot).OrderComparisonBounds
          f (message b) hasRoot indices D comparisonError δ) →
    (∀ b indices, indices ∈ (orderIndexLaw C I).support → ∀ slots,
      dist ((A b).coinLaw.map ((A b).accept indices slots))
        (testGame D (orderTerminalKernel f (message b) hasRoot indices slots)) ≤ ((F * δ : ℝ≥0) : ℝ)) →
    (∀ (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth),
      indices ∈ (orderIndexLaw C I).support → ∀ u : Fin (C.shares I),
      let slots := matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I)
        (C.matrixFits I shape) (C.seedFits I valid) indices (some (u, C.matrixTypes I * C.matrixSide I))
      def_adv D (slots.bind (orderTerminalKernel f x₀ hasRoot indices))
        (slots.bind (orderTerminalKernel f x₁ hasRoot indices)) ≤
          2 * ((wireCount : ℝ≥0) * (comparisonError + δ) + F * δ)) →
    def_adv D (selectiveView C I f x₀ n) (selectiveView C I f x₁ n) ≤
      counts.sharpError (C.groupW I) theta epsS epsP := by
  intro hasRoot counts δ F comparisonError wireCount message orderReductions approx switched
  let fits := C.matrixFits I shape
  let tapeFits := C.seedFits I valid
  let idxLaw := orderIndexLaw C I
  let columns indices replace := matrixSlotLawGiven (shares := C.shares I) (types := C.matrixTypes I)
    (C.nativeGenerator I) fits tapeFits indices replace
  let exactGame b indices := fun slots => testGame D (orderTerminalKernel f (message b) hasRoot indices slots)
  let realApprox b := idxLaw.bind fun indices => (A b).conditionalGame indices (columns indices none)
  let terminal b := idxLaw.bind (orderTerminalViewGiven (n := n) f (message b) hasRoot)
  let orderCost := ((counts.maxPairingComparisons - wireCount : ℕ) : ℝ≥0) * (comparisonError + δ) + 2 * F * δ
  let switchedCost := 2 * ((wireCount : ℝ≥0) * (comparisonError + δ) + F * δ)
  let residueCost := 2 * (F * δ) + switchedCost
  let shareCount := C.shares I * C.matrixTypes I * C.matrixSide I
  let prgCost := ((2 * shareCount : ℕ) : ℝ≥0) * epsS
  let massCost := MainConstruction.badMass theta counts.shares
  have hchoice : ∃ wirings : C.CompiledWirings I,
      (publicPlan C I (C.rows I wirings) hasRoot).toFECounts ∈ counts.choices := by
    obtain ⟨indices, hi⟩ := idxLaw.support_nonempty
    obtain ⟨wirings, hw⟩ := C.wiringsFromIndices_some I shape indices
    exact ⟨wirings, C.planChoice_mem I hasRoot indices hi wirings hw⟩
  obtain ⟨witnessWirings, hwitness⟩ := hchoice
  let witness := publicPlan C I (C.rows I witnessWirings) hasRoot
  have hwires : wireCount ≤ counts.maxPairingComparisons := by
    have h := counts.pairingComparisons_le_max witness.toFECounts hwitness
    rw [witness.pairingComparisons_eq hasRoot] at h
    exact (Nat.le_add_left _ _).trans h
  have share_pos : 0 < shareCount := by
    have hwidth : 0 < C.matrixSide I := Nat.two_pow_pos _
    have htypes : 0 < C.matrixTypes I := by
      exact (wireMaskTypes_pos (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)).trans_le
        (Sharing.slotPrefixFits (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
          (C.formulaBound I))
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) htypes) hwidth
  have hdraws : 2 * counts.maxPairingComparisons + 2 ≤ counts.twoSidedComparisons := by
    have h := witness.twoPairingAndPRGComparisons_le hasRoot hwitness
    change 2 * counts.maxPairingComparisons + 2 * shareCount ≤ counts.twoSidedComparisons at h
    omega
  have orderBound (b : Bool) : def_adv D (selectiveView C I f (message b) n) (terminal b) ≤ orderCost :=
    nativeMessageOrderAdv_le valid shape f (message b) D viewFits comparisonError (orderReductions b)
  have approxBound (b : Bool) : Game.advantage (realApprox b) (testGame D (terminal b)) ≤ F * δ := by
    simp only [realApprox, terminal, testGame, PMF.map_bind]
    apply Game.advantage_bind_le_of_support
    intro indices hi
    change Game.advantage ((A b).conditionalGame indices (columns indices none))
      (testGame D (orderTerminalViewGiven f (message b) hasRoot indices)) ≤ F * δ
    rw [testTerminalViewGiven_eq f (message b) hasRoot D indices shape valid]
    exact conditionalGame_close (A b) indices (columns indices none) (exactGame b indices)
      (F * δ) (approx b indices hi)
  have remaining :
      |∑ u : Fin (C.shares I), (shareAcceptance (A false)
        (shareSwitchedLaw (C.nativeGenerator I) fits tapeFits u) (firstGoodDensity g u) -
        shareAcceptance (A true) (shareSwitchedLaw (C.nativeGenerator I) fits tapeFits u) (firstGoodDensity g u))|
      ≤ (residueCost : ℝ) := by
    apply shareAcceptance_firstGood_le (C.nativeGenerator I) fits tapeFits (A false) (A true) g theta hmean
    intro indices hi u
    let c := columns indices (some (u, C.matrixTypes I * C.matrixSide I))
    have h₀ := conditionalGame_close (A false) indices c (exactGame false indices) (F * δ) (approx false indices hi)
    have h₁ := conditionalGame_close (A true) indices c (exactGame true indices) (F * δ) (approx true indices hi)
    have hs : Game.advantage (c.bind (exactGame false indices)) (c.bind (exactGame true indices)) ≤ switchedCost := by
      simpa only [c, columns, exactGame, message, Bool.false_eq_true, ite_false, ite_true, def_adv, testGame, PMF.map_bind] using
        switched indices hi u
    rw [Game.advantage_comm] at h₁
    refine ((Game.advantage_triangle _ (c.bind (exactGame true indices)) _).trans
      (add_le_add ((Game.advantage_triangle _ (c.bind (exactGame false indices)) _).trans
        (add_le_add h₀ hs)) h₁)).trans_eq ?_
    unfold residueCost
    ring
  have approxSwitch : Game.advantage (realApprox false) (realApprox true) ≤ prgCost + massCost + residueCost := by
    have h := shareAcceptance_twoSidedOnSupport (C.nativeGenerator I) fits tapeFits (A false) (A true)
      terminalSize seedSize cap theta epsS g hmean secure (size false) (size true) prepare capFits
    simp only [shareAcceptance_real_eq] at h
    change ((Game.advantage (realApprox false) (realApprox true) : ℝ≥0) : ℝ) ≤ _ at h
    apply NNReal.coe_le_coe.mp
    refine h.trans ?_
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
    have θle : 0 ≤ 1 - (theta : ℝ) := sub_nonneg.mpr theta.property.2
    have hmass : (massCost : ℝ) = (1 - (theta : ℝ)) ^ C.shares I := by
      unfold massCost MainConstruction.badMass
      rw [NNReal.coe_pow, Real.coe_toNNReal _ θle]
      exact congrArg ((1 - (theta : ℝ)) ^ ·) (I.sharingIndex_succ _ _ _).symm
    rw [hmass]
    push_cast
    exact add_le_add (by unfold shareCount; push_cast; ring_nf; exact le_rfl) remaining
  have wholeTerminal : Game.advantage (testGame D (terminal false)) (testGame D (terminal true)) ≤
      F * δ + (prgCost + massCost + residueCost) + F * δ := by
    have h₀ := approxBound false
    rw [Game.advantage_comm] at h₀
    exact (Game.advantage_triangle _ (realApprox true) _).trans
      (add_le_add ((Game.advantage_triangle _ (realApprox false) _).trans
        (add_le_add h₀ approxSwitch)) (approxBound true))
  have orderRight := orderBound true
  rw [def_adv, Game.advantage_comm] at orderRight
  have seen := (Game.advantage_triangle (testGame D (selectiveView C I f x₀ n)) (testGame D (terminal true))
    (testGame D (selectiveView C I f x₁ n))).trans
      (add_le_add ((Game.advantage_triangle _ (testGame D (terminal false)) _).trans
        (add_le_add (orderBound false) wholeTerminal)) orderRight)
  refine seen.trans ?_
  have hc : ((counts.maxPairingComparisons - wireCount : ℕ) : ℝ≥0) + (wireCount : ℝ≥0) =
      (counts.maxPairingComparisons : ℝ≥0) := by
    exact_mod_cast Nat.sub_add_cancel hwires
  have hprg : prgCost = ((2 * counts.maxPRGComparisons : ℕ) : ℝ≥0) * epsS := by
    unfold prgCost shareCount
    rw [← witness.prgComparisons_eq_max hasRoot hwitness, witness.prgComparisons_eq hasRoot]
  refine le_trans ?_ (counts.comparisonAndStatisticalCharges_withShareDraws_le (C.groupW I) theta epsS epsP hdraws)
  unfold orderCost residueCost switchedCost
  rw [hprg]
  change _ ≤ ((2 * counts.maxPRGComparisons : ℕ) : ℝ≥0) * epsS +
    ((2 * counts.maxPairingComparisons : ℕ) : ℝ≥0) * (comparisonError + δ) + massCost + 10 * F * δ
  apply le_of_eq
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact nativeSelective_charges_eq _ _ _ F δ comparisonError _ massCost hc

end Obfuscation.FE1

end
