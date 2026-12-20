module

public import Obfuscation.Lib.FE1.OrderCanonicalView
public import Obfuscation.Lib.FE1.OrderPrefixTape
public import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.InstructionOffsets
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import CslibFrontier.Probability.StatisticalDistance

/-!
Outside Lean: cslib-frontier's `PMF.dist_map_le` and `PMF.mem_support_pi_iff`,
Mathlib's `PMF.map_bind`, `PMF.bind_map`, `PMF.bind_bind`, and Lean's option
eliminators and equality transport.
Checks the initial bounded-to-exact change in lem:order by passing the
independent draw bound through the common native view map.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o) (x : def_bits I.messageWidth)

private abbrev viewFromCiphertext (key : FunctionalKey C I o) (ct : Ciphertext C I key.publicKey.instructions) : def_bits n :=
  Cslib.BitString.ofList n (viewWord key ct.1 fun t => (ct.2 t).word)

private abbrev viewOnOrderTapes (tail tape : List Bool) : def_bits n :=
  let key := S.issue tail
  (encryptionState key.publicKey x tape).elim (fun _ => false) fun E =>
    viewFromCiphertext key (EncryptionState.ciphertext { E with pk := key.publicKey })

private theorem orderState_readout (exact : Bool) :
    ((S.orderState x exact).bind fun honesty => honesty.elim (PMF.pure fun _ : Fin n => false)
        (fun H => PMF.pure H.sentView)) =
      (tapePair (if exact then S.exactSetupTail else (uniformBits S.tailWidth).map List.ofFn)
        (if exact then S.exactEncryptionTape else (uniformBits (S.plan.instructions.tapeWidth
          C.pairing (C.groupIndex I) (C.scalarTapeWidth I))).map List.ofFn)).map
        (fun pair => S.viewOnOrderTapes x pair.1 pair.2) := by
  simp only [SetupPlan.orderState, tapePair, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext tail
  congr 1
  funext tape
  unfold viewOnOrderTapes
  dsimp only [Function.comp_apply]
  cases encryptionState (S.issue tail).publicKey x tape <;> rfl

private theorem ofFn_cast_bits {a b : ℕ} (h : a = b) (bits : def_bits a) :
    List.ofFn (cast (congrArg def_bits h) bits) = List.ofFn bits := by
  cases h
  rfl

set_option maxHeartbeats 800000 in
private theorem viewOnOrderTapes_canonicalize (setup : FairSetupDraws S) (enc : FairEncryptionDraws S)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (seedFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (fit : ∀ t, C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    S.viewOnOrderTapes (n := n) x (packFairSetup S setup) (packFairEncryption S enc) =
      S.viewOnOrderTapes x (SetupDrawTail S (reduceSetupDraws S setup)) (packEncryptionTape S (reduceEncryptionDraws S enc)) := by
  let tail := packFairSetup S setup
  let canonTail := SetupDrawTail S (reduceSetupDraws S setup)
  let canon := encodeEncryptionDraws S (reduceEncryptionDraws S enc)
  let suffix := (List.ofFn fun t => packFairLevel S t (enc.2 t)).flatten
  let canonSuffix := (List.ofFn fun t => packFairLevel S t (canon.2 t)).flatten
  let leading := (packEncryptionPrefix C I).symm (cast (congrArg def_bits prefixWidth) enc.1)
  have hLeading : List.ofFn (packEncryptionPrefix C I leading) = List.ofFn enc.1 := by
    dsimp only [leading]
    rw [Equiv.apply_symm_apply]
    exact ofFn_cast_bits prefixWidth _
  have hEnc : packFairEncryption S enc = List.ofFn (packEncryptionPrefix C I leading) ++ suffix := by
    rw [hLeading]
  have hCanon : packEncryptionTape S (reduceEncryptionDraws S enc) =
      List.ofFn (packEncryptionPrefix C I leading) ++ canonSuffix := by
    rw [hLeading]
  have hKey : S.issue tail = S.issue canonTail := S.issue_canonical setup fit
  let H := S.honestStateFromPrefix x seedFits tail leading suffix
  let K := S.honestStateFromPrefix x seedFits tail leading canonSuffix
  have encH : encryptionState (S.issue tail).publicKey x (packFairEncryption S enc) = some H.encryption := by
    rw [hEnc]
    exact encryptionState_fromPrefix _ x leading suffix seedFits
  have encK : encryptionState (S.issue tail).publicKey x (packEncryptionTape S (reduceEncryptionDraws S enc)) =
      some K.encryption := by
    rw [hCanon]
    exact encryptionState_fromPrefix _ x leading canonSuffix seedFits
  have hOutputRaw :=
    S.ciphertext_canonical H.encryption tail H.publicKey_eq enc hEnc.symm rowOffsets selectorOffsets fit
  rw [hCanon] at hOutputRaw
  have hOutput : H.encryption.ciphertext = K.encryption.ciphertext := hOutputRaw
  change S.viewOnOrderTapes x tail (packFairEncryption S enc) =
    S.viewOnOrderTapes x canonTail (packEncryptionTape S (reduceEncryptionDraws S enc))
  unfold viewOnOrderTapes
  rw [← hKey]
  dsimp only
  rw [encH, encK]
  exact congrArg (viewFromCiphertext (n := n) (S.issue tail)) hOutput

set_option maxHeartbeats 800000 in
theorem orderState_view_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (seedFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (good : ∀ t, S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support) :
    dist ((S.orderState x false).bind fun honesty => honesty.elim (PMF.pure fun _ : Fin n => false)
      (fun H => PMF.pure H.sentView))
      ((S.orderState x true).bind fun honesty => honesty.elim (PMF.pure fun _ : Fin n => false)
        (fun H => PMF.pure H.sentView)) ≤
        (S.plan.orderFieldDrawCount : ℝ) / (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) := by
  rw [S.orderState_readout x false, S.orderState_readout x true]
  simp only [Bool.false_eq_true, ↓reduceIte, ← uniform_packFairSetup, ← uniform_packFairEncryption,
    exactSetupTail_packed, exactEncryptionTape_fromDraws]
  let view := fun p : SetupDraws S × EncryptionTapeDraws S =>
    S.viewOnOrderTapes (n := n) x (SetupDrawTail S p.1) (packEncryptionTape S p.2)
  have exactSetup : PMF.pi (fun t : Fin C.levels =>
      PMF.uniformOfFintype (Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t))) =
      PMF.uniformOfFintype (SetupDraws S) := PMF.pi_uniformOfFintype
  rw [exactSetup]
  simp only [← tapePair_map, PMF.map_comp]
  change dist _ ((tapePair (PMF.uniformOfFintype (SetupDraws S))
    (PMF.uniformOfFintype (EncryptionTapeDraws S))).map view) ≤ _
  let fair := tapePair (PMF.uniformOfFintype (FairSetupDraws S)) (PMF.uniformOfFintype (FairEncryptionDraws S))
  have viewEq : (fun p : FairSetupDraws S × FairEncryptionDraws S =>
      S.viewOnOrderTapes (n := n) x (packFairSetup S p.1) (packFairEncryption S p.2)) =
      view ∘ Prod.map (reduceSetupDraws S) (reduceEncryptionDraws S) := by
    funext p
    exact S.viewOnOrderTapes_canonicalize x p.1 p.2 prefixWidth rowOffsets selectorOffsets seedFits
      (fun t => C.orderFits_scalarTapeWidth I valid (good t))
  change dist (fair.map (fun p => S.viewOnOrderTapes x (packFairSetup S p.1) (packFairEncryption S p.2))) _ ≤ _
  rw [viewEq, ← PMF.map_comp, tapePair_map]
  exact (PMF.dist_map_le _ _ view).trans (reducedTapeDraws_dist S valid shape good)

end SetupPlan

open OutputMatrix

set_option maxHeartbeats 800000 in
theorem orderBoundedViewGiven_close_exact (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (valid : C.Valid) (shape : C.ValidInstance I) :
    dist (orderBoundedViewGiven (n := n) f x hasRoot indices) (orderExactViewGiven f x hasRoot indices) ≤
      ((publicPlan C I (C.rows I wirings) hasRoot).orderFieldDrawCount : ℝ) /
        (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) := by
  unfold orderBoundedViewGiven orderExactViewGiven orderWithHonestState
  apply bind_dist_le_const
  intro ready hready
  cases ready with
  | none => simp only [Option.elim_none, dist_self, Nat.cast_nonneg, div_nonneg, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  | some S =>
    have nativePlan := orderSetupGivenIndices_plan f hasRoot indices wirings hwirings S hready
    have prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by rw [nativePlan]; rfl
    have rowOffsets : HasOrderRowOffsets S := by
      intro t
      unfold levelTapeWidth
      rw [nativePlan]
      exact DescentPlan.instructionList_rowStart _ _ _ _ _ _ _ _
    have selectorOffsets : HasOrderSelectorOffsets S := by
      let prop (ins : InstructionList C.levels) :=
        ∀ (t : Fin C.levels) (i : Fin (ins.levels t).selectors.length),
          ((ins.levels t).selectors.get i).tapeStart = (ins.levels t).rowStart + 6 * C.scalarTapeWidth I +
            (((ins.levels t).selectors.take i.val).map fun node =>
              node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum
      change prop S.plan.instructions
      rw [nativePlan]
      intro t i
      exact (DescentPlan.instructionList_selector_get _ _ _ _ _ _ _ _ i).1
    have good (t : Fin C.levels) : S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support := by
      unfold orderSetupGivenIndices at hready
      obtain ⟨groups, hgroups, hsetup⟩ := (PMF.mem_support_map_iff _ _ _).mp hready
      simp only [hwirings, Option.bind_some] at hsetup
      rw [(prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hsetup).2]
      let : Finite (C.pairing.Desc (C.groupIndex I)) :=
        Finite.of_injective (C.pairing.encodeDesc (C.groupIndex I)) (C.pairing.format (C.groupIndex I)).encodeDesc_injective
      unfold orderDescriptionLaw independentLevelGroups at hgroups
      exact (PMF.mem_support_pi_iff _ _).mp hgroups t
    rw [← nativePlan]
    exact S.orderState_view_dist x valid shape prefixWidth rowOffsets selectorOffsets (C.seedFits I valid) good

end Obfuscation.FE1

end
