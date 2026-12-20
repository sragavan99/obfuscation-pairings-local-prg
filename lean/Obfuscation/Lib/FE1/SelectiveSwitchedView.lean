module

public import Obfuscation.Defs.FE1.OrderTerminal
public import Obfuscation.Lib.FE1.SelectiveSharingCharge
public import Obfuscation.Lib.FE1.ShareSwitchSampling
import CslibFrontier.Probability.Product.Resample

/-!
Outside Lean: cslib-frontier's `PMF.bind_pi_function_update`, `PMF.pi_uniformOfFintype`,
and the PMF bind and map equations, and Mathlib's `Fin.insertNth_removeNth`.

Checks the conditioned switched terminal law of lem:fe-selective. The
selected array and level-zero description can be drawn freshly after
fixing the other arrays and the other level descriptions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Probability.PMF ExpGarbling Sharing
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

private theorem shareColumnsLaw_full {native out types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (index : def_bits B.indexWidth) :
    shareColumnsLaw (types := types) B fits tapeFits index (types * grid) =
      uniformOfFintype (SlotColumns types grid) := by
  unfold shareColumnsLaw
  simp only [Fin.isLt, ite_true, uniformBits, pi_uniformOfFintype]

theorem switchedSlotLawGiven_eq {native out h types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (indices : MatrixIndices (h + 1) B.indexWidth) (u : Fin (h + 1)) :
    matrixSlotLawGiven (types := types) B fits tapeFits indices (some (u, types * grid)) =
      (otherShareLaw B fits tapeFits indices u).bind fun outside =>
        (uniformOfFintype (SlotColumns types grid)).map fun own => Fin.insertNth u own (Fin.removeNth u outside) := by
  rw [matrixSlotLawGiven_replace, shareColumnsLaw_full]
  simp only [Fin.insertNth_removeNth]

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- Change the root group and retain the advice groups at all other levels. -/
def withRootGroup (groups : C.LevelDescriptions I) (d : C.pairing.Desc (C.groupIndex I)) : SetupPlan C I o :=
  { S with groups := fun t => if t.val = 0 then d else groups t }

theorem withRootGroup_groups_eq_update (groups : C.LevelDescriptions I) (d : C.pairing.Desc (C.groupIndex I)) :
    (S.withRootGroup groups d).groups = Function.update groups ⟨0, S.hk⟩ d := by
  funext t
  by_cases ht : t.val = 0
  · have h : t = ⟨0, S.hk⟩ := Fin.ext ht
    subst t
    simp [withRootGroup]
  · rw [Function.update_of_ne (fun he => ht (congrArg Fin.val he))]
    simp only [withRootGroup, ht, ite_false]

/-- Common continuation of the real and simulated one-share laws. -/
def switchedRootReadout (groups : C.LevelDescriptions I) (d : C.pairing.Desc (C.groupIndex I))
    (view : SimulationView C.pairing (C.groupIndex I) d (C.gridLog I) (C.scalarTapeWidth I)
      (C.groupW I) (C.sharingIndex I) (C.formulaBound I)) : BitLaw n :=
  (S.withRootGroup groups d).orderTerminalFromPowers (RootPowerView.fromSharing view)

private theorem orderDescriptionLaw_root_resample {α : Type} (readout : C.LevelDescriptions I → PMF α) :
    ((orderDescriptionLaw C I).bind readout) =
      (orderDescriptionLaw C I).bind fun groups => (C.pairing.setup (C.groupIndex I)).bind fun d =>
        readout (S.withRootGroup groups d).groups := by
  let F := C.pairing
  let κ := C.groupIndex I
  let _ : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  simp only [withRootGroup_groups_eq_update]
  rw [PMF.bind_comm]
  unfold orderDescriptionLaw independentLevelGroups
  have h := bind_pi_function_update (fun _ : Fin C.levels => F.setup κ)
    (⟨0, S.hk⟩ : Fin C.levels) (F.setup κ) readout
  rw [Function.update_eq_self] at h
  exact h.symm

theorem orderTerminalKernel_eq (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I))
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing) :
    orderTerminalKernel (n := n) f x S.hk indices slots =
      (orderDescriptionLaw C I).bind fun groups => (C.pairing.setup (C.groupIndex I)).bind fun d =>
        (orderRootPowerLaw S.sharing d x slots).bind (S.withRootGroup groups d).orderTerminalFromPowers := by
  have prepared (groups : C.LevelDescriptions I) :
      prepareSetupFromPublic C I o f S.hk S.wirings groups = some { S with groups := groups } := by
    simp only [prepareSetupFromPublic, hlayout, hsharing, Option.bind_some, bind, pure]
    rw [← hplan]
  simp only [orderTerminalKernel, orderSetupGivenIndices, PMF.bind_map, Function.comp_def,
    hwirings, Option.bind_some, prepared, Option.elim_some]
  apply S.orderDescriptionLaw_root_resample

set_option maxHeartbeats 800000 in
theorem switchedTerminalView_eq (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (u : Fin (C.shares I))
    (fits : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (tapeFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing) :
    ((matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I) fits tapeFits indices
      (some (u, C.matrixTypes I * C.matrixSide I))).bind (orderTerminalKernel (n := n) f x S.hk indices)) =
      (otherShareLaw (types := C.matrixTypes I) (C.nativeGenerator I) fits tapeFits indices u).bind fun outside =>
        (orderDescriptionLaw C I).bind fun groups => (C.pairing.setup (C.groupIndex I)).bind fun d =>
          (uniformBits (NB (C.scalarTapeWidth I))).bind fun rawB =>
            (realLaw C.pairing (C.groupIndex I) d S.sharing S.layout x rawB u (Fin.removeNth u outside)).bind
              (S.switchedRootReadout groups d) := by
  rw [switchedSlotLawGiven_eq]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def,
    S.orderTerminalKernel_eq f x indices _ hwirings hplan hlayout hsharing]
  apply congrArg ((otherShareLaw (C.nativeGenerator I) fits tapeFits indices u).bind)
  funext outside
  let ownLaw := uniformOfFintype (SlotColumns (C.matrixTypes I) (C.matrixSide I))
  rw [PMF.bind_comm ownLaw (orderDescriptionLaw C I)]
  apply congrArg (orderDescriptionLaw C I).bind
  funext groups
  rw [PMF.bind_comm ownLaw (C.pairing.setup (C.groupIndex I))]
  apply congrArg (C.pairing.setup (C.groupIndex I)).bind
  funext d
  let step (a : SlotColumns (C.matrixTypes I) (C.matrixSide I)) (rawB : def_bits (NB (C.scalarTapeWidth I))) :=
    (uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I))).bind fun coins =>
      let slots := Fin.insertNth u a (Fin.removeNth u outside)
      S.switchedRootReadout groups d (n := n) ⟨
        disclosureOf C.pairing (C.groupIndex I) d rawB (scalarExponents S.layout x rawB slots),
        def_sharing S.sharing (globalMessage x rawB) coins slots,
        fun opening => OpenPower.maskPower C.pairing .two (C.groupIndex I) d
          (OpenPower.maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I) (maskWords slots opening))⟩
  have h (a : SlotColumns (C.matrixTypes I) (C.matrixSide I)) :
      (orderRootPowerLaw S.sharing d x (Fin.insertNth u a (Fin.removeNth u outside))).bind
        (S.withRootGroup groups d).orderTerminalFromPowers = (uniformBits (NB (C.scalarTapeWidth I))).bind (step a) := by
    unfold orderRootPowerLaw
    refine (PMF.bind_bind _ _ _).trans ?_
    apply congrArg (uniformBits (NB (C.scalarTapeWidth I))).bind
    funext rawB
    exact PMF.bind_map _ _ _
  simp only [h]
  rw [PMF.bind_comm ownLaw (uniformBits (NB (C.scalarTapeWidth I)))]
  apply congrArg (uniformBits (NB (C.scalarTapeWidth I))).bind
  funext rawB
  unfold realLaw
  refine Eq.trans ?_ (PMF.bind_bind _ _ _).symm
  apply congrArg ownLaw.bind
  funext a
  simp only [step, PMF.bind_map, Function.comp_def, Configuration.extendedWidth]
  rfl

end SetupPlan

end Obfuscation.FE1

end
