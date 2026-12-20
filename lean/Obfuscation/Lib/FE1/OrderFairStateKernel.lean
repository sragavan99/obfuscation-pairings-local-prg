module

public import Obfuscation.Lib.FE1.OrderQuadFairState
import Obfuscation.Lib.FE1.SelectiveFieldCharges
import CslibFrontier.Probability.StatisticalDistance

/-!
Checks the exact-to-fair field distance bound for a readout that agrees on
the fair tape and its canonical residue representatives.
Outside Lean: Mathlib's PMF map and bind equations and `PMF.uniformOfFintype_prod`,
and cslib-frontier's `PMF.dist_bind_le`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

/-- Interpret the fair auxiliary coin as its canonical setup and encryption tape. -/
def orderFairCanonical (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (coin : S.OrderQuadFairCoins) : OrderHonestState S :=
  let p := S.toFairTapes prefixWidth coin
  S.honestStateOnTapePair x fit prefixWidth (reduceSetupDraws S p.1, reduceEncryptionDraws S p.2)

set_option maxHeartbeats 1000000 in
/-- The same native tape distance controls any readout unchanged by residue canonicalization. -/
theorem orderState_fairKernel_dist (x : def_bits I.messageWidth)
    (valid : C.Valid) (shape : C.ValidInstance I) (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (good : ∀ j, S.groups j ∈ (C.pairing.setup (C.groupIndex I)).support) (run : OrderHonestState S → BitLaw n)
    (same : ∀ coin, run (S.honestStateOnFairDraws x (C.seedFits I valid) coin) =
      run (S.orderFairCanonical x (C.seedFits I valid) prefixWidth coin)) :
    dist ((S.orderState x true).bind fun state => state.elim (PMF.pure fun _ : Fin n => false) run)
      ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun coin =>
        run (S.honestStateOnFairDraws x (C.seedFits I valid) coin)) ≤
      (S.plan.orderFieldDrawCount : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  let fit := C.seedFits I valid
  let exactDraws := tapePair (PMF.uniformOfFintype (SetupDraws S)) (PMF.uniformOfFintype (EncryptionTapeDraws S))
  let fair := tapePair (PMF.uniformOfFintype (FairSetupDraws S)) (PMF.uniformOfFintype (FairEncryptionDraws S))
  let reduce := Prod.map (reduceSetupDraws S) (reduceEncryptionDraws S)
  let read := run ∘ (S.honestStateOnTapePair x fit prefixWidth)
  have hExact : ((S.orderState x true).bind fun state => state.elim (PMF.pure fun _ : Fin n => false) run) =
      exactDraws.bind read := by
    rw [S.orderState_exact_pair x fit prefixWidth, PMF.bind_map]
    rfl
  have hCoin : fair = (PMF.uniformOfFintype S.OrderQuadFairCoins).map (S.toFairTapes prefixWidth) := by
    rw [PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod]
  have hFair : ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun coin =>
      run (S.honestStateOnFairDraws x fit coin)) = (fair.map reduce).bind read := by
    rw [hCoin, PMF.map_comp, PMF.bind_map]
    apply congrArg (PMF.uniformOfFintype S.OrderQuadFairCoins).bind
    funext coin
    exact same coin
  rw [hExact, hFair, dist_comm]
  refine (PMF.dist_bind_le _ _ read).trans ?_
  change dist (fair.map reduce) exactDraws ≤ _
  rw [show fair.map reduce = tapePair ((PMF.uniformOfFintype (FairSetupDraws S)).map (reduceSetupDraws S))
      ((PMF.uniformOfFintype (FairEncryptionDraws S)).map (reduceEncryptionDraws S)) from tapePair_map ..]
  simpa only [div_eq_mul_inv, ← SecurityCounts.coe_fieldErrorUnit] using reducedTapeDraws_dist S valid shape good

end Obfuscation.FE1.SetupPlan
