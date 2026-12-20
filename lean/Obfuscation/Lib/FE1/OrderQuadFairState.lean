module

public import Obfuscation.Lib.FE1.OrderQuadTapeObservations
public import Obfuscation.Lib.FE1.OrderHonestEndpoints
public import Obfuscation.Lib.FE1.OrderNativeEndpoint
import CslibFrontier.Probability.StatisticalDistance
import Obfuscation.Lib.FE1.SelectiveFieldCharges

/-!
Checks the common fair coin law for the two native quadratic endpoints,
with a charge for every setup, row, mask, and weight field word that is reduced.
Outside Lean: Mathlib's PMF bind and map laws, the `Equiv.prodCongr` law for
uniform draws, and cslib-frontier's `PMF.dist_bind_le`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- Fair setup and encryption words whose type depends only on the public plan. -/
abbrev OrderQuadFairCoins := FairSetupDraws S × OrderPrefixDraws C I ×
  ((j : Fin C.levels) → FairLevelDraws S j)

/-- Native state on the fair words. Each typed operation reduces its own field words. -/
def honestStateOnFairDraws (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (coin : S.OrderQuadFairCoins) : OrderHonestState S :=
  S.honestStateFromPrefix x fit (packFairSetup S coin.1) coin.2.1
    ((List.ofFn fun j => packFairLevel S j (coin.2.2 j)).flatten)

def toFairTapes (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I) :
    S.OrderQuadFairCoins ≃ FairSetupDraws S × FairEncryptionDraws S :=
  (Equiv.refl _).prodCongr (((packEncryptionPrefix C I).trans
    (Equiv.cast (congrArg def_bits prefixWidth.symm))).prodCongr (Equiv.refl _))

private theorem prefixPack_eq (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (leading : OrderPrefixDraws C I) :
    List.ofFn (Equiv.cast (congrArg def_bits prefixWidth.symm) (packEncryptionPrefix C I leading)) =
      List.ofFn (packEncryptionPrefix C I leading) := by
  generalize packEncryptionPrefix C I leading = bits
  generalize C.encryptionPrefixWidth I = width at *
  subst width
  rfl

theorem fairState_tape (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I) (coin : S.OrderQuadFairCoins) :
    (S.honestStateOnFairDraws x fit coin).encryption.tape = packFairEncryption S (S.toFairTapes prefixWidth coin).2 := by
  have h := S.prefixPack_eq prefixWidth coin.2.1
  exact congrArg (· ++ (List.ofFn fun j => packFairLevel S j (coin.2.2 j)).flatten) h.symm

def honestStateOnTapePair (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (tape : SetupDraws S × EncryptionTapeDraws S) : OrderHonestState S :=
  let leading := (packEncryptionPrefix C I).symm (Equiv.cast (congrArg def_bits prefixWidth) tape.2.1)
  S.honestStateFromPrefix x fit (SetupDrawTail S tape.1) leading (S.packEncryptionSuffix tape.2.2)

theorem orderState_exact_pair (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I) :
    S.orderState x true =
      (tapePair (PMF.uniformOfFintype (SetupDraws S)) (PMF.uniformOfFintype (EncryptionTapeDraws S))).map
        (fun tape => some (S.honestStateOnTapePair x fit prefixWidth tape)) := by
  simp only [S.orderState_exact_prefix x fit prefixWidth, exactSetupTail_packed, PMF.pi_uniformOfFintype,
    tapePair, PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp, honestStateOnTapePair]
  unfold EncryptionTapeDraws
  apply congrArg (PMF.uniformOfFintype (SetupDraws S)).bind
  funext setup
  conv_rhs => rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv ((packEncryptionPrefix C I).trans
    (Equiv.cast (congrArg def_bits prefixWidth.symm))), PMF.bind_map]
  simp only [Function.comp_def]
  apply congrArg (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind
  funext leading
  have h : (packEncryptionPrefix C I).symm (Equiv.cast (congrArg def_bits prefixWidth)
      (Equiv.cast (congrArg def_bits prefixWidth.symm) (packEncryptionPrefix C I leading))) = leading := by
    rw [show Equiv.cast (congrArg def_bits prefixWidth) =
      (Equiv.cast (congrArg def_bits prefixWidth.symm)).symm from rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, PMF.map_comp, Function.comp_def, h]

theorem fairState_tapePair_canonical (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (coin : S.OrderQuadFairCoins) :
    let fair := S.toFairTapes prefixWidth coin
    let field := (reduceSetupDraws S fair.1, reduceEncryptionDraws S fair.2)
    let canonical := S.honestStateOnTapePair x fit prefixWidth field
    canonical.encryption.tape = packEncryptionTape S field.2 := by
  dsimp only [honestStateOnTapePair, honestStateFromPrefix]
  have hcancel (b : def_bits S.plan.instructions.prefixWidth) :
      List.ofFn (Equiv.cast (congrArg def_bits prefixWidth) b) = List.ofFn b := by
    generalize C.encryptionPrefixWidth I = width at *
    subst width
    rfl
  rw [Equiv.apply_symm_apply, hcancel]

end SetupPlan

namespace OrderHonestState

theorem quadData_eq_of_observations {S : SetupPlan C I o} (H K : OrderHonestState S)
    (tape : List Bool) (retape : K.encryption = H.encryption.retape tape)
    (agrees : H.encryption.QuadRetapeAgrees tape) (t : Fin C.levels) : H.quadData t = K.quadData t := by
  obtain ⟨tail, enc, eq⟩ := K
  change enc = H.encryption.retape tape at retape
  subst enc
  have hIns : H.encryption.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  apply (QuadAuxData.mk.injEq ..).mpr
  refine ⟨rfl, ?_, ?_, rfl⟩
  · funext i
    have he := congrFun (agrees.first t) (Fin.cast
      (congrArg (fun ins => ins.firstWidth (C := C) (I := I) t) hIns.symm) i)
    dsimp only
    rw [he]
  · funext i
    have hs : H.privateSums t i = (OrderHonestState.mk tail (H.encryption.retape tape) eq).privateSums t i := by
      unfold privateSums
      change _ = (if h : i.val < S.plan.descent.rawSecondCount t.val then
        S.plan.descent.numericalSecond (rootArrays H.encryption.seeds)
          (S.plan.descent.numericalForest (S.plan.descent.probeWeights (H.encryption.retape tape).readPointer)
            (rootArrays H.encryption.seeds)) t.val true ⟨i.val, h⟩ else 0)
      rw [← agrees.pointers]
    have he := congrFun (agrees.second t) (Fin.cast
      (congrArg (fun ins => ins.secondWidth (C := C) (I := I) t) hIns.symm) i)
    dsimp only
    rw [he, hs]
    split <;> rename_i hit <;> rw [hit]

theorem fieldRows_eq_of_observations {S : SetupPlan C I o} (H K : OrderHonestState S)
    (tape : List Bool) (retape : K.encryption = H.encryption.retape tape)
    (agrees : H.encryption.QuadRetapeAgrees tape) (t : Fin C.levels) : H.fieldRows t = K.fieldRows t := by
  obtain ⟨tail, enc, eq⟩ := K
  change enc = H.encryption.retape tape at retape
  subst enc
  unfold fieldRows
  dsimp only
  rw [congrFun agrees.rows t]

end OrderHonestState

namespace SetupPlan

set_option maxHeartbeats 1000000 in
theorem fairState_tapePair_observations (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (fieldFits : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (coin : S.OrderQuadFairCoins) :
    let H := S.honestStateOnFairDraws x fit coin
    let fair := S.toFairTapes prefixWidth coin
    let reduced := (reduceSetupDraws S fair.1, reduceEncryptionDraws S fair.2)
    let K := S.honestStateOnTapePair x fit prefixWidth reduced
    let tape := packEncryptionTape S reduced.2
    K.encryption = H.encryption.retape tape ∧ H.encryption.QuadRetapeAgrees tape ∧
      ∀ j, S.quadMaster j H.setupTail = S.quadMaster j K.setupTail := by
  let H := S.honestStateOnFairDraws x fit coin
  let fair := S.toFairTapes prefixWidth coin
  let reduced := (reduceSetupDraws S fair.1, reduceEncryptionDraws S fair.2)
  let K := S.honestStateOnTapePair x fit prefixWidth reduced
  let tape := packEncryptionTape S reduced.2
  have hLeading : (packEncryptionPrefix C I).symm (Equiv.cast (congrArg def_bits prefixWidth) reduced.2.1) = coin.2.1 := by
    change (packEncryptionPrefix C I).symm (Equiv.cast (congrArg def_bits prefixWidth)
      (Equiv.cast (congrArg def_bits prefixWidth.symm) (packEncryptionPrefix C I coin.2.1))) = coin.2.1
    rw [show Equiv.cast (congrArg def_bits prefixWidth) =
      (Equiv.cast (congrArg def_bits prefixWidth.symm)).symm from rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hKey : S.issue (packFairSetup S coin.1) = S.issue (SetupDrawTail S reduced.1) :=
    S.issue_canonical coin.1 fieldFits
  have hTape : K.encryption.tape = tape := S.fairState_tapePair_canonical x fit prefixWidth coin
  have hRetape : K.encryption = H.encryption.retape tape := by
    refine (EncryptionData.mk.injEq ..).mpr ?_
    refine ⟨?_, ?_, ?_, ?_, hTape⟩
    · exact congrArg FunctionalKey.publicKey hKey.symm
    · exact congrArg (fun leading : OrderPrefixDraws C I => leading.1.1) hLeading
    · change (S.honestStateOnTapePair x fit prefixWidth reduced).encryption.inputShares = _
      simp only [honestStateOnTapePair, honestStateFromPrefix, hLeading]
      rfl
    · change (S.honestStateOnTapePair x fit prefixWidth reduced).encryption.seeds = _
      simp only [honestStateOnTapePair, honestStateFromPrefix, hLeading, ← hKey]
      rfl
  have hAgree : H.encryption.QuadRetapeAgrees tape :=
    S.quadRetapeAgrees_canonical H.encryption (packFairSetup S coin.1) H.publicKey_eq fair.2
      (S.fairState_tape x fit prefixWidth coin) rowOffsets selectorOffsets fieldFits
  refine ⟨hRetape, hAgree, fun j => ?_⟩
  unfold quadMaster
  rw [show H.setupTail = packFairSetup S coin.1 from rfl,
    show K.setupTail = SetupDrawTail S reduced.1 from rfl,
    setupTape_canonical S coin.1 j (fieldFits j)]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fairState_tapePair_readout (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (fieldFits : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (coin : S.OrderQuadFairCoins) (t : Fin C.levels) (phase : QuadOrderPhase) :
    let H := S.honestStateOnFairDraws x fit coin
    let fair := S.toFairTapes prefixWidth coin
    let reduced := (reduceSetupDraws S fair.1, reduceEncryptionDraws S fair.2)
    let K := S.honestStateOnTapePair x fit prefixWidth reduced
    (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel (n := n) t) =
      (quadOrderGivenGroup (K.quadData t) phase).bind (K.finishOrderLevel t) := by
  let H := S.honestStateOnFairDraws x fit coin
  let fair := S.toFairTapes prefixWidth coin
  let reduced := (reduceSetupDraws S fair.1, reduceEncryptionDraws S fair.2)
  let K := S.honestStateOnTapePair x fit prefixWidth reduced
  let tape := packEncryptionTape S reduced.2
  obtain ⟨hRetape, hAgree, hMaster⟩ := S.fairState_tapePair_observations x fit prefixWidth rowOffsets selectorOffsets fieldFits coin
  change K.encryption = H.encryption.retape tape at hRetape
  change H.encryption.QuadRetapeAgrees tape at hAgree
  change ∀ j, S.quadMaster j H.setupTail = S.quadMaster j K.setupTail at hMaster
  have aux (j : Fin C.levels) : H.quadData j = K.quadData j :=
    H.quadData_eq_of_observations K tape hRetape hAgree j
  have prior (j : Fin C.levels) : H.completeLevel j = K.completeLevel j :=
    H.completeLevel_congr K j (hMaster j) (H.fieldRows_eq_of_observations K tape hRetape hAgree j) (aux j)
  change (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t) =
    (quadOrderGivenGroup (K.quadData t) phase).bind (K.finishOrderLevel t)
  rw [aux t, H.finishOrderLevel_congr K t (congrArg EncryptionData.rawB hRetape).symm (fun j _ => prior j)]

end SetupPlan

namespace SetupPlan

open scoped Cslib.Probability.PMF

set_option maxHeartbeats 1000000 in
/-- Replace the exact native tapes at a quadratic endpoint by independent fair words. -/
theorem orderQuadState_fair_dist (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (valid : C.Valid) (shape : C.ValidInstance I) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (good : ∀ j, S.groups j ∈ (C.pairing.setup (C.groupIndex I)).support)
    (t : Fin C.levels) (phase : QuadOrderPhase) :
    dist ((S.orderState x true).bind fun state => state.elim (PMF.pure fun _ : Fin n => false) fun H =>
      (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t))
      ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun coin =>
        let H := S.honestStateOnFairDraws x (C.seedFits I valid) coin
        (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t)) ≤
      (S.plan.orderFieldDrawCount : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  have prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by rw [hPlan]; rfl
  let run (H : OrderHonestState S) : BitLaw n :=
    (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t)
  let fit := C.seedFits I valid
  let fieldFits := fun j => C.orderFits_scalarTapeWidth I valid (good j)
  let exactDraws := tapePair (PMF.uniformOfFintype (SetupDraws S)) (PMF.uniformOfFintype (EncryptionTapeDraws S))
  let fair := tapePair (PMF.uniformOfFintype (FairSetupDraws S)) (PMF.uniformOfFintype (FairEncryptionDraws S))
  let reduce := Prod.map (reduceSetupDraws S) (reduceEncryptionDraws S)
  let read := run ∘ (S.honestStateOnTapePair x fit prefixWidth)
  have hExact : ((S.orderState x true).bind fun state => state.elim (PMF.pure fun _ : Fin n => false) run) =
      exactDraws.bind read := by
    rw [S.orderState_exact_pair x fit prefixWidth, PMF.bind_map]
    rfl
  have hCoin : fair = (PMF.uniformOfFintype S.OrderQuadFairCoins).map (S.toFairTapes prefixWidth) := by
    rw [PMF.uniformOfFintype_map_equiv]
    rw [← PMF.uniformOfFintype_prod]
  have hFair : ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun coin =>
      run (S.honestStateOnFairDraws x fit coin)) = (fair.map reduce).bind read := by
    rw [hCoin, PMF.map_comp, PMF.bind_map]
    apply congrArg (PMF.uniformOfFintype S.OrderQuadFairCoins).bind
    funext coin
    exact S.fairState_tapePair_readout x fit prefixWidth (S.publicInstructionOffsets hPlan).1
      (S.publicInstructionOffsets hPlan).2 fieldFits coin t phase
  change dist _ (((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun coin =>
    run (S.honestStateOnFairDraws x fit coin))) ≤ _
  rw [hExact, hFair, dist_comm]
  refine (PMF.dist_bind_le _ _ read).trans ?_
  change dist (fair.map reduce) exactDraws ≤ _
  rw [show fair.map reduce = tapePair ((PMF.uniformOfFintype (FairSetupDraws S)).map (reduceSetupDraws S))
      ((PMF.uniformOfFintype (FairEncryptionDraws S)).map (reduceEncryptionDraws S)) from tapePair_map ..]
  simpa only [div_eq_mul_inv, ← SecurityCounts.coe_fieldErrorUnit] using reducedTapeDraws_dist S valid shape good

end SetupPlan

end Obfuscation.FE1
