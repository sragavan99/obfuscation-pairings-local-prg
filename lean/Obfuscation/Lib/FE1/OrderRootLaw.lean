module

public import Obfuscation.Lib.FE1.OrderPrefixTape
public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderRootJoin
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import CslibFrontier.Probability.PMF.Bind

/-!
Outside Lean: cslib-frontier's `BitString.bitEquiv`, Mathlib's `Equiv.curry`,
`Equiv.arrowCongr`, `PMF.uniformOfFintype_map_equiv`, `PMF.uniformOfFintype_prod`,
`PMF.bind_comm`, cslib-frontier's `PMF.bind_congr_on_support`, and PMF bind and map equations.
Checks that the root powers are sampled from the fixed-index slot law
with independent raw matrix and input-sharing coins in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability ExpGarbling Sharing OpenPower

variable {C : Configuration} {I : Instance} {o n : ℕ}

private theorem splitBits_law (C : Configuration) (I : Instance) :
    (uniformBits (C.inputSplitWidth I)).map (fun bits u i => Sharing.bitValue (bits (finProdFinEquiv (u, i)))) =
      PMF.uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I)) := by
  let e : def_bits (C.inputSplitWidth I) ≃ SharingInputShares (C.extendedWidth I) (C.sharingIndex I) :=
    (Equiv.arrowCongr
      (finProdFinEquiv : Fin (C.sharingIndex I) × Fin (C.extendedWidth I) ≃ Fin (C.inputSplitWidth I)).symm
      Cslib.BitString.bitEquiv.symm.toEquiv).trans
    (Equiv.curry (Fin (C.sharingIndex I)) (Fin (C.extendedWidth I)) (ZMod 2))
  have decode (b : Bool) : Sharing.bitValue b = Cslib.BitString.bitEquiv.symm b := by cases b <;> rfl
  have he : (fun bits : def_bits (C.inputSplitWidth I) => fun u i =>
      Sharing.bitValue (bits (finProdFinEquiv (u, i)))) = e := by
    funext bits u i
    exact decode _
  unfold uniformBits
  rw [he, PMF.uniformOfFintype_map_equiv]

namespace OrderHonestState

variable {S : SetupPlan C I o}

/-- The powers computed from the unreplaced inputs and their numerical slot array. -/
@[expose] def rootPowers (H : OrderHonestState S) : RootPowerView C I (S.groups ⟨0, S.hk⟩) :=
  let d := S.groups ⟨0, S.hk⟩
  let slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I) :=
    fun u a j i => (C.rows I S.wirings u i).eval (H.encryption.seeds u a j)
  RootColumnPowers.ofEmitted (sentB C.pairing (C.groupIndex I) d H.encryption.rawB)
    (sharingEmit S.sharing H.encryption.inputShares slots) (fun opening =>
      maskPower C.pairing .two (C.groupIndex I) d
        (maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I) (maskWords slots opening)))

end OrderHonestState

namespace SetupPlan

variable (S : SetupPlan C I o)

theorem uniformPrefix_rootPowers (x : def_bits I.messageWidth)
    (valid : C.Valid) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (fit : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (seedFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (tail suffix : List Bool) :
    (PMF.uniformOfFintype (OrderPrefixDraws C I)).map (fun leading =>
      (S.honestStateFromPrefix x seedFits tail leading suffix).rootPowers) =
      (matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I) fit seedFits indices none).bind
      (orderRootPowerLaw S.sharing (S.groups ⟨0, S.hk⟩) x) := by
  let d := S.groups ⟨0, S.hk⟩
  let make := fun (rawB : def_bits (C.padBits I)) (free : SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
      (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) =>
    RootColumnPowers.ofEmitted (sentB C.pairing (C.groupIndex I) d rawB)
    (sharingEmit S.sharing (sharingInputSplit (globalMessage x rawB) free) slots) (fun opening =>
      maskPower C.pairing .two (C.groupIndex I) d
        (maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I) (maskWords slots opening)))
  let evaluate := fun tapes : OrderSeedTapes C I => fun u a j =>
    slotPrefix fit ((C.nativeGenerator I).tapeEval seedFits (indices u) (tapes u a j))
  let decode := fun (bits : def_bits (C.inputSplitWidth I)) u i =>
    let index : Fin (C.inputSplitWidth I) := finProdFinEquiv (u, i)
    Sharing.bitValue (bits index)
  have read (leading : OrderPrefixDraws C I) :
      (S.honestStateFromPrefix x seedFits tail leading suffix).rootPowers =
        make leading.1.1 (decode leading.1.2) (evaluate leading.2) := by
    simp only [honestStateFromPrefix, OrderHonestState.rootPowers]
    unfold make evaluate decode
    rw [← rowsEval_of_indices indices hindices S.wirings hwirings fit seedFits valid leading.2]
    rfl
  let base := PMF.uniformOfFintype (def_bits (C.padBits I) × def_bits (C.inputSplitWidth I))
  let tapeLaw := PMF.uniformOfFintype (OrderSeedTapes C I)
  have separate :
      (PMF.uniformOfFintype (OrderPrefixDraws C I)).map (fun leading =>
        (S.honestStateFromPrefix x seedFits tail leading suffix).rootPowers) =
      tapeLaw.bind (fun tapes => base.map (fun bits => make bits.1 (decode bits.2) (evaluate tapes))) := by
    simp only [read]
    unfold OrderPrefixDraws
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm base tapeLaw
      (fun bits tapes => PMF.pure (make bits.1 (decode bits.2) (evaluate tapes)))
  rw [separate, ← uniformSeedTapes_slots indices fit seedFits, PMF.bind_map]
  apply congrArg tapeLaw.bind
  funext tapes
  unfold orderRootPowerLaw base
  rw [← PMF.uniformOfFintype_prod (def_bits (C.padBits I)) (def_bits (C.inputSplitWidth I))]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply congrArg (uniformBits (C.padBits I)).bind
  funext rawB
  rw [← splitBits_law C I, PMF.map_comp]
  rfl

end SetupPlan


theorem prepareSetupFromPublic_wirings (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (wirings : C.CompiledWirings I) (descriptions : C.LevelDescriptions I)
    (S : SetupPlan C I o) (eq : prepareSetupFromPublic C I o f hasRoot wirings descriptions = some S) :
    S.wirings = wirings := by
  unfold prepareSetupFromPublic at eq
  cases hlayout : selectedLayout (C.gridLog I) f.val with
  | none => simp [hlayout] at eq
  | some layout =>
    simp only [hlayout, bind, Option.bind_some] at eq
    cases hsharing : sharingForLayout (ellP := C.scalarTapeWidth I) (W := C.groupW I)
      (h := C.sharingIndex I) (C.formulaBound I) layout with
    | none => simp [hsharing] at eq
    | some data =>
      simp only [hsharing, Option.bind_some, pure, Option.some.injEq] at eq
      cases eq
      rfl

theorem orderSetupGivenIndices_wirings (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (S : SetupPlan C I o) (hs : some S ∈ (orderSetupGivenIndices f hasRoot indices).support) :
    S.wirings = wirings := by
  unfold orderSetupGivenIndices at hs
  obtain ⟨descriptions, _, hs⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  simp only [hwirings, Option.bind_some] at hs
  exact prepareSetupFromPublic_wirings f hasRoot wirings descriptions S hs

/-- The exact root view is the terminal law once the numerical columns agree. -/
theorem orderQuadRoot_eq_terminal_of_columns (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (valid : C.Valid) (shape : C.ValidInstance I) (hindices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (columns : ∀ (S : SetupPlan C I o) (H : OrderHonestState S),
      some S ∈ (orderSetupGivenIndices f hasRoot indices).support →
      ∀ j : Fin (S.plan.columns ⟨0, S.hk⟩),
        let data := H.quadData ⟨0, S.hk⟩
        let order := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I)
        bracketElement C.pairing .two (C.groupIndex I) (S.groups ⟨0, S.hk⟩)
          (quadValue data.z₁ data.z₂ (data.forms j)) = H.rootPowers.columnPower (order.symm j)) :
    orderQuadViewGiven (n := n) f x hasRoot indices ⟨0, hasRoot⟩ .uniformSecondRow =
      orderTerminalViewGiven f x hasRoot indices := by
  classical
  let fit := C.matrixFits I shape
  let seedFits := C.seedFits I valid
  let slots := matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I) fit seedFits indices none
  unfold orderQuadViewGiven orderWithHonestState orderTerminalViewGiven orderTerminalKernel
  rw [dite_eq_left fit, dite_eq_left seedFits]
  conv_rhs => rw [PMF.bind_comm]
  apply PMF.bind_congr_on_support
  intro ready hready
  cases ready with
  | none => exact (PMF.bind_const slots _).symm
  | some S =>
    have nativePlan := orderSetupGivenIndices_plan f hasRoot indices wirings hwirings S hready
    have prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by
      rw [nativePlan]
      rfl
    have readyWirings := orderSetupGivenIndices_wirings f hasRoot indices wirings hwirings S hready
    simp only [Option.elim_some, S.orderState_exact_prefix x seedFits prefixWidth,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simp_rw [show ∀ H : OrderHonestState S,
        (quadOrderGivenGroup (H.quadData ⟨0, hasRoot⟩) .uniformSecondRow).bind
          (H.finishOrderLevel (n := n) ⟨0, hasRoot⟩) = S.orderTerminalFromPowers H.rootPowers from
        fun H => H.quadOrderRoot_fromPowers H.rootPowers H.powerB_eq_sentB (columns S H hready)]
    have mix (tail suffix : List Bool) :
        (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind (fun leading =>
          S.orderTerminalFromPowers (n := n) (S.honestStateFromPrefix x seedFits tail leading suffix).rootPowers) =
        slots.bind (fun word =>
          (orderRootPowerLaw S.sharing (S.groups ⟨0, S.hk⟩) x word).bind S.orderTerminalFromPowers) := by
      let powers := fun leading => (S.honestStateFromPrefix x seedFits tail leading suffix).rootPowers
      change (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind (S.orderTerminalFromPowers ∘ powers) = _
      have hS : C.wiringsFromIndices I indices = some S.wirings := by
        rw [readyWirings]
        exact hwirings
      rw [← PMF.bind_map]
      simp only [powers, S.uniformPrefix_rootPowers x valid indices hindices hS fit seedFits,
        PMF.bind_bind, slots]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (OrderPrefixDraws C I))
      (PMF.uniformOfFintype S.EncryptionSuffixDraws)]
    simp only [mix, PMF.bind_const, slots]

end Obfuscation.FE1

end
