module

public import Obfuscation.Lib.FE1.TerminalTapeBound
public import Obfuscation.Lib.FE1.SelectiveNativeCharges
public import Obfuscation.Lib.FE1.SelectiveReserveFloor
public import Obfuscation.Lib.FE1.PublicWorkWidthBound
import Obfuscation.Lib.FE1.GarblingMatrix

/-!
Outside Lean: Mathlib's PMF bind and map laws and polynomial evaluation;
cslib-frontier's `PMF.mem_support_pi_iff` and `PMF.dist_bind_le`.
Checks that a plan-independent tape evaluates the conditional native terminal
with its prescribed field-draw charge, even when the plan is selected by the
live public indices.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Probability ExpGarbling Sharing OpenPower
open scoped NNReal Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

/-- The tape prefix bound is fixed before the live wiring is received. -/
def Configuration.terminalPaddedWidth (C : Configuration) (I : Instance) (hk : 0 < C.levels) :=
  (C.scalarTapeWidth I + 1) * (C.securityCounts I hk).fieldOperationBound

abbrev TerminalPaddedCoin (C : Configuration) (I : Instance) (hk : 0 < C.levels) :=
  C.LevelDescriptions I × def_bits (C.padBits I) ×
    SharingInputShares (C.extendedWidth I) (C.sharingIndex I) × def_bits (C.terminalPaddedWidth I hk)

def terminalPaddedCoinLaw (C : Configuration) (I : Instance) (hk : 0 < C.levels) :
    PMF (TerminalPaddedCoin C I hk) :=
  (orderDescriptionLaw C I).bind fun groups =>
    (uniformBits (C.padBits I)).bind fun rawB =>
      (PMF.uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I))).bind fun input =>
        (uniformBits (C.terminalPaddedWidth I hk)).map fun tape => (groups, rawB, input, tape)

/-- Keep the selected function's layout and sharing data while rebuilding the public plan. -/
def SetupPlan.terminalPlanFor (seed : SetupPlan C I o) (wirings : C.CompiledWirings I)
    (groups : C.LevelDescriptions I) : SetupPlan C I o :=
  ⟨seed.hk, wirings, publicPlan C I (C.rows I wirings) seed.hk, seed.layout, seed.sharing, groups⟩

def SetupPlan.terminalPowersOnCoins (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I))
    (rawB : def_bits (C.padBits I))
    (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I)) :
    RootPowerView C I (S.groups S.rootLevel) :=
  let d := S.groups S.rootLevel
  RootColumnPowers.ofEmitted (sentB C.pairing (C.groupIndex I) d rawB)
    (sharingEmit S.sharing (sharingInputSplit (globalMessage x rawB) input) slots) fun opening =>
      maskPower C.pairing .two (C.groupIndex I) d
        (maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I) (maskWords slots opening))

def SetupPlan.terminalPaddedView (seed : SetupPlan C I o) (x : def_bits I.messageWidth)
    (wirings : C.CompiledWirings I)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I))
    (coin : TerminalPaddedCoin C I seed.hk) : def_bits n :=
  let actual := seed.terminalPlanFor wirings coin.1
  if fits : actual.terminalTapeCodec.width ≤ C.terminalPaddedWidth I seed.hk then
    actual.orderTerminalOnTape (actual.terminalPowersOnCoins x slots coin.2.1 coin.2.2.1)
      (actual.terminalTapeCodec.readPrefix fits coin.2.2.2)
  else fun _ => false


theorem SetupPlan.terminalPaddedView_givenPower (seed : SetupPlan C I o)
    (x : def_bits I.messageWidth) (wirings : C.CompiledWirings I)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I))
    (groups : C.LevelDescriptions I) (rawB : def_bits (C.padBits I))
    (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
    (fits : (seed.terminalPlanFor wirings groups).terminalTapeCodec.width ≤ C.terminalPaddedWidth I seed.hk) :
    let actual := seed.terminalPlanFor wirings groups
    (uniformBits (C.terminalPaddedWidth I seed.hk)).map
      (fun tape => seed.terminalPaddedView (n := n) x wirings slots (groups, rawB, input, tape)) =
        actual.orderTerminalTapeLaw.map (actual.orderTerminalOnTape (actual.terminalPowersOnCoins x slots rawB input)) := by
  dsimp only
  have hLaw := (seed.terminalPlanFor wirings groups).terminalTapeCodec.readPrefix_law fits
  rw [← hLaw, PMF.map_comp]
  apply congrArg (fun eval => (uniformBits (C.terminalPaddedWidth I seed.hk)).map eval)
  funext tape
  unfold terminalPaddedView
  rw [dite_eq_left fits]
  rfl

theorem SetupPlan.nativeTerminalKernel_eq (seed : SetupPlan C I o)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hLayout : selectedLayout (C.gridLog I) f.val = some seed.layout)
    (hSharing : sharingForLayout (C.formulaBound I) seed.layout = some seed.sharing)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hWirings : C.wiringsFromIndices I indices = some wirings)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) :
    orderTerminalKernel (n := n) f x seed.hk indices slots =
      (orderDescriptionLaw C I).bind fun groups =>
        (orderRootPowerLaw seed.sharing (groups seed.rootLevel) x slots).bind
          (seed.terminalPlanFor wirings groups).orderTerminalFromPowers := by
  have hSetup (groups : C.LevelDescriptions I) :
      prepareSetupFromPublic C I o f seed.hk wirings groups = some (seed.terminalPlanFor wirings groups) := by
    simp only [prepareSetupFromPublic, hLayout, hSharing, Option.bind_some, bind, pure, terminalPlanFor]
  simp only [orderTerminalKernel, orderSetupGivenIndices, PMF.bind_map, Function.comp_def, hWirings,
    hSetup, Option.bind_some, Option.elim_some]
  rfl

private theorem terminalPaddedView_groupDist (seed : SetupPlan C I o) (valid : C.Valid) (shape : C.ValidInstance I)
    (x : def_bits I.messageWidth) (wirings : C.CompiledWirings I)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I))
    (groups : C.LevelDescriptions I) (support : groups ∈ (orderDescriptionLaw C I).support)
    (choice : (seed.terminalPlanFor wirings groups).plan.toFECounts ∈ (C.securityCounts I seed.hk).choices) :
    let actual := seed.terminalPlanFor wirings groups
    let raw := uniformBits (C.padBits I)
    let input := PMF.uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
    let tail := uniformBits (C.terminalPaddedWidth I seed.hk)
    dist (raw.bind fun r => input.bind fun p => tail.map
        (fun tape => seed.terminalPaddedView (n := n) x wirings slots (groups, r, p, tape)))
      ((orderRootPowerLaw seed.sharing (groups seed.rootLevel) x slots).bind actual.orderTerminalFromPowers) ≤
        ((C.securityCounts I seed.hk).fieldOperationBound : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  dsimp only
  let actual := seed.terminalPlanFor wirings groups
  let counts := C.securityCounts I seed.hk
  have hDraws : actual.orderTerminalDraws ≤ counts.fieldOperationBound :=
    actual.orderTerminalDraws_le_fieldOperationBound counts choice
  have hFits : actual.terminalTapeCodec.width ≤ C.terminalPaddedWidth I seed.hk :=
    actual.terminalTapeCodec_width_le.trans (Nat.mul_le_mul_left _ hDraws)
  have good (t : Fin C.levels) : actual.groups t ∈ (C.pairing.setup (C.groupIndex I)).support := by
    let : Finite (C.pairing.Desc (C.groupIndex I)) :=
      Finite.of_injective (C.pairing.encodeDesc (C.groupIndex I)) (C.pairing.format (C.groupIndex I)).encodeDesc_injective
    exact (PMF.mem_support_pi_iff _ _).mp support t
  have hKernel : ((orderRootPowerLaw seed.sharing (groups seed.rootLevel) x slots).bind
      (actual.orderTerminalFromPowers (n := n))) =
      (uniformBits (C.padBits I)).bind (fun rawB =>
        (PMF.uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I))).bind (fun coin =>
          actual.orderTerminalFromPowers (actual.terminalPowersOnCoins x slots rawB coin))) := by
    change ((uniformBits (C.padBits I)).bind (fun rawB =>
      (PMF.uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I))).map
        (actual.terminalPowersOnCoins x slots rawB))).bind (actual.orderTerminalFromPowers (n := n)) = _
    rw [PMF.bind_bind]
    apply congrArg ((uniformBits (C.padBits I)).bind)
    funext rawB
    rw [PMF.bind_map]
    rfl
  rw [hKernel]
  apply bind_dist_le_const
  intro r _
  apply bind_dist_le_const
  intro p _
  rw [seed.terminalPaddedView_givenPower (n := n) x wirings slots groups r p hFits, dist_comm]
  let powers := actual.terminalPowersOnCoins x slots r p
  change dist (actual.orderTerminalFromPowers (n := n) powers)
    (actual.orderTerminalTapeLaw.map (actual.orderTerminalOnTape powers)) ≤ _
  have hUsed : (actual.orderTerminalDraws : ℝ) ≤ (counts.fieldOperationBound : ℝ) :=
    Nat.cast_le.mpr hDraws
  exact (actual.orderTerminalOnTape_bounded_dist (n := n) valid shape good powers).trans
    (mul_le_mul_of_nonneg_right hUsed (by positivity))

theorem SetupPlan.terminalPaddedView_dist (seed : SetupPlan C I o) (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hLayout : selectedLayout (C.gridLog I) f.val = some seed.layout)
    (hSharing : sharingForLayout (C.formulaBound I) seed.layout = some seed.sharing)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hIndices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hWirings : C.wiringsFromIndices I indices = some wirings)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) :
    let counts := C.securityCounts I seed.hk
    dist ((terminalPaddedCoinLaw C I seed.hk).map (seed.terminalPaddedView (n := n) x wirings slots))
      (orderTerminalKernel f x seed.hk indices slots) ≤
      (counts.fieldOperationBound : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  dsimp only
  rw [seed.nativeTerminalKernel_eq f x hLayout hSharing indices wirings hWirings slots]
  simp only [terminalPaddedCoinLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply bind_dist_le_const
  intro groups hGroups
  have hChoice := C.planChoice_mem I seed.hk indices hIndices wirings hWirings
  exact terminalPaddedView_groupDist seed valid shape x wirings slots groups hGroups hChoice

end Obfuscation.FE1

end
