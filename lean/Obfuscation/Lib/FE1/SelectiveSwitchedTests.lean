module

public import Obfuscation.Lib.FE1.SelectiveSwitchedView
public import Obfuscation.Lib.FE1.SelectiveGarblingCharges
import Obfuscation.Lib.FE1.RoutedLayout
import Obfuscation.Proofs.lem_formula
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `Game.advantage_triangle`,
`Game.advantage_comm`, `Game.advantage_bind_le_of_support`, and Mathlib's
`PMF.map_bind` and `finProdFinEquiv`.

Checks the two-sided switched terminal advantage of lem:fe-selective from
the one-share and garbling statistical links and the certified comparison gaps.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto ExpGarbling OpenPower Routing Sharing
open scoped NNReal

variable {C : Configuration} {I : Instance} {o n : ℕ}

theorem sharingForLayout_realizesOpening {q ellP W h S₀ n o : ℕ} (layout : Layout q n o)
    (data : SharingPublic q ellP W h S₀ (n + NB ellP))
    (hSharing : sharingForLayout S₀ layout = some data) (x : def_bits n) (rawB : def_bits (NB ellP)) :
    RealizesOpening data layout x rawB := by
  have hformula : data.formula = cellBitFormula layout := by
    unfold sharingForLayout at hSharing
    dsimp only at hSharing
    split at hSharing
    · exact congrArg SharingPublic.formula (Option.some.inj hSharing).symm
    · cases hSharing
  intro matrix
  funext cell i
  let s : Scalar q ellP := i.divNat
  let bit : Fin (openedWidth ellP W (h + 1)) := i.modNat
  obtain ⟨_, _, formulaFacts⟩ := lem_formula
  have hf := ((formulaFacts (q := q) (ellP := ellP) (W := W) (hS := h + 1)
    layout (gridSite cell.1 cell.2) s bit).2.2.2
    (slotPrefixFits q ellP W h S₀) matrix x rawB)
  simp only [sharingTranscript, openingTranscript, cellBitFormula, hformula, bitValue, s, bit,
    finProdFinEquiv_symm_apply, scalarExponents, Sharing.maskWords, maskedBits] at hf ⊢
  exact hf

theorem selectedLayout_eval_eq_of_same {q n o τ : ℕ} (hq : 0 < q) (hτ : 0 < τ)
    (capacity : 16 * τ ≤ Routing.M q ^ 2) (f : BoundedCircuit τ n o)
    (layout : Layout q n (routedArity o)) (hLayout : selectedLayout q f.val = some layout)
    (x₀ x₁ : def_bits n) (same : evalCircuit f.val x₀ = evalCircuit f.val x₁) :
    layout.eval x₀ = layout.eval x₁ := by
  obtain ⟨actual, hActual, normalized, truncated⟩ := selectedLayout_correct hq hτ capacity f
  have equal := Option.some.inj (hActual.symm.trans hLayout)
  subst actual
  cases o with
  | zero =>
    rw [normalized, normalized]
    simp only [routedNormalForm, dummyNormalForm, NormalCircuit.eval, NormalCircuit.values,
      Array.map_empty, Array.empty_append, Array.foldl_empty]
  | succ o => exact (truncated x₀).trans (same.trans (truncated x₁).symm)

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- Feed the public garbling disclosure to the one-share simulator and the terminal processor. -/
def switchedGarblingReadout (groups : C.LevelDescriptions I) (u : Fin (C.shares I))
    (outside : Fin (C.sharingIndex I) → ShareArray (C.matrixSide I) (C.matrixTypes I))
    (view : GarblingView C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I)) : BitLaw n :=
  (simLaw C.pairing (C.groupIndex I) view.1 S.sharing u outside view.2).bind (S.switchedRootReadout groups view.1)

/-- The common garbling endpoint is reached from both inputs for each fixed share and public index tuple. -/
theorem switchedTerminalAdv_le (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x₀ x₁ : def_bits I.messageWidth) (D : def_circuit n 1)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) (u : Fin (C.shares I))
    (fits : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (tapeFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (same : S.layout.eval x₀ = S.layout.eval x₁)
    (comparisonError : ℝ≥0)
    (reductions : ∀ (b : Bool) (groups : C.LevelDescriptions I),
      groups ∈ (orderDescriptionLaw C I).support →
      ∀ (outside : Fin (C.sharingIndex I) → ShareArray (C.matrixSide I) (C.matrixTypes I))
      (s : Fin (orderedPositions (C.gridLog I)).length),
      let x := if b then x₁ else x₀
      let step := garblingChallengeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) S.layout x s
      def_adv D ((step true).bind (S.switchedGarblingReadout groups u outside))
        ((step false).bind (S.switchedGarblingReadout groups u outside)) ≤
        comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I)) :
    let cols := matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I) fits tapeFits indices
      (some (u, C.matrixTypes I * C.matrixSide I))
    let wires := Routing.D (C.gridLog I) * C.matrixSide I ^ 2
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    let words : ℕ := 2 * wB (C.scalarTapeWidth I) + 2 * wires + AM (C.gridLog I) (C.scalarTapeWidth I) * C.matrixSide I ^ 2
    def_adv D (cols.bind (orderTerminalKernel f x₀ S.hk indices))
      (cols.bind (orderTerminalKernel f x₁ S.hk indices)) ≤
      2 * ((wires : ℝ≥0) * (comparisonError + δ) + (words : ℝ≥0) * δ) := by
  dsimp only
  rw [S.switchedTerminalView_eq f x₀ indices u fits tapeFits hwirings hplan hlayout hsharing,
    S.switchedTerminalView_eq f x₁ indices u fits tapeFits hwirings hplan hlayout hsharing]
  simp only [def_adv, testGame, PMF.map_bind]
  apply Game.advantage_bind_le_of_support
  intro allArrays _
  apply Game.advantage_bind_le_of_support
  intro groups hGroups
  let outside := Fin.removeNth u allArrays
  let q := C.gridLog I
  let ellP := C.scalarTapeWidth I
  let κ := C.groupIndex I
  let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
  let wireCount := Routing.D q * C.matrixSide I ^ 2
  let rawCharge := ((2 * wB ellP + 2 * wireCount : ℕ) : ℝ≥0) * δ
  let shareCharge := ((AM q ellP * C.matrixSide I ^ 2 : ℕ) : ℝ≥0) * δ
  let compCharge := (wireCount : ℝ≥0) * (comparisonError + δ)
  let readout := S.switchedGarblingReadout (n := n) groups u outside
  let test (d : C.pairing.Desc κ) (view : SimulationView C.pairing κ d q ellP
      (C.groupW I) (C.sharingIndex I) (C.formulaBound I)) := testGame D (S.switchedRootReadout groups d view)
  let real (x : def_bits I.messageWidth) := (C.pairing.setup κ).bind fun d =>
    (uniformBits (NB ellP)).bind fun rawB =>
      (realLaw C.pairing κ d S.sharing S.layout x rawB u outside).bind (test d)
  let honest (x : def_bits I.messageWidth) := testGame D ((garblingHonestLaw C.pairing κ ellP S.layout x).bind readout)
  let terminal (x : def_bits I.messageWidth) :=
    testGame D ((garblingTerminalLaw C.pairing κ ellP S.layout (S.layout.eval x)).bind readout)
  change Game.advantage (real x₀) (real x₁) ≤ _
  have sharingStep (x : def_bits I.messageWidth) : Game.advantage (real x) (honest x) ≤ shareCharge := by
    simpa only [real, honest, readout, switchedGarblingReadout, testGame, PMF.map_bind, test] using
      oneShareGarblingAdv_le C.pairing κ S.sharing S.layout x u outside
        (sharingForLayout_realizesOpening S.layout S.sharing hsharing x) test
  have garblingStep (b : Bool) :
      let x := if b then x₁ else x₀
      Game.advantage (honest x) (terminal x) ≤ compCharge + rawCharge :=
    garblingOrderAdv_le valid shape D S.layout (if b then x₁ else x₀) readout comparisonError
      (reductions b groups hGroups outside)
  have side₀ : Game.advantage (real x₀) (terminal x₀) ≤ shareCharge + (compCharge + rawCharge) :=
    (Game.advantage_triangle _ (honest x₀) _).trans (add_le_add (sharingStep x₀) (garblingStep false))
  have side₁ : Game.advantage (real x₁) (terminal x₀) ≤ shareCharge + (compCharge + rawCharge) := by
    have hs : terminal x₀ = terminal x₁ := congrArg (fun y =>
      testGame D ((garblingTerminalLaw C.pairing κ ellP S.layout y).bind readout)) same
    rw [hs]
    exact (Game.advantage_triangle _ (honest x₁) _).trans (add_le_add (sharingStep x₁) (garblingStep true))
  rw [Game.advantage_comm] at side₁
  refine ((Game.advantage_triangle _ (terminal x₀) _).trans (add_le_add side₀ side₁)).trans_eq ?_
  change shareCharge + (compCharge + rawCharge) + (shareCharge + (compCharge + rawCharge)) =
    2 * (compCharge + ((2 * wB ellP + 2 * wireCount + AM q ellP * C.matrixSide I ^ 2 : ℕ) : ℝ≥0) * δ)
  unfold shareCharge rawCharge
  push_cast
  ring

end SetupPlan

end Obfuscation.FE1

end
