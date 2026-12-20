module

public import Obfuscation.Lib.FE1.OrderSelectorNativeApprox
public import Obfuscation.Lib.FE1.NativeSelectorReductions
public import Obfuscation.Lib.FE1.SelectorReductionSize
import Obfuscation.Lib.FE1.SelectorContinuationBudget
import Obfuscation.Lib.FE1.FairWidthComparison
import Obfuscation.Proofs.def_instruction_list
import Mathlib.Tactic.Ring

/-!
Checks the native row comparison from one independent circuit mixture,
with the width-lift charge and the complete per-endpoint field draw budget.
Outside Lean: Mathlib's casts into nonnegative real numbers, the triangle
inequality and ring laws, and cslib-frontier's `Game.advantage_self`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability
open scoped Cslib.Probability.PMF NNReal

variable {C : Configuration} {I : Instance} {o n t₀ reserve : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem nativeSelectorComparison_adv (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hIndices : indices ∈ (orderIndexLaw C I).support)
    (hWirings : C.wiringsFromIndices I indices = some S.wirings)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (correct : S.plan.InstructionsCorrect)
    (hLayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hSharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (old t : Fin C.levels) (prev : InstructionList.previousLevel t = some old)
    (i : Fin (S.plan.instructions.incoming t).length)
    (j : ℕ) (active : j < (S.SelectorContinuationNode t i).rowComparisonCount C.pairing (C.groupIndex I))
    (hPrefix : S.SelectorPrefixApprox x (C.seedFits I valid) old t i n)
    (hSize : S.selectorReductionSizeBound t i n ≤ reserve)
    (eps : ℝ≥0) (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t₀ + reserve) eps)
    (D : def_circuit n 1) (hD : def_test t₀ D) :
    let counts := C.securityCounts I S.hk
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    let view := orderSelectorViewGiven (n := n) f x S.hk indices t i.val
    def_adv D (view (.rows j)) (view (.rows (j + 1))) ≤ eps + 2 * (counts.fieldOperationBound : ℝ≥0) * δ + δ := by
  intro counts δ view
  let F := C.pairing
  let κ := C.groupIndex I
  let node := S.SelectorContinuationNode t i
  let fit := C.seedFits I valid
  let row : SelectorActiveRow F κ node.matchingCap (Fin node.grids) :=
    ⟨j, by simpa only [Fintype.card_fin, SelectionInstructions.rowComparisonCount, node, F, κ] using active⟩
  let slots := selectorNodeReadoutSlots F κ node
  let aux := S.orderSelectorAdviceLaw.map (S.orderSelectorData x fit old t i)
  let readout := S.orderSelectorProcessors (n := n) x fit old t i
  let cont := S.selectorActiveContinuationSize t i + S.orderContinuationCircuitSize t n
  let cap := selectorRowCircuitSize F κ node.matchingCap (C.scalarTapeWidth I)
    (Fintype.card (SelectorNodeSlot F κ node)) (Fin node.grids) (Fin node.matchings) + cont
  let width := SelectorRowWidth node.matchingCap (Fin node.matchings)
  let nativeDraws := S.plan.orderFieldDrawCount + S.selectorContinuationDraws t
  let rowDraws := selectorRowDrawCount F κ node.matchingCap (Fin node.grids) (Fin node.matchings)
  let error := ((nativeDraws + rowDraws : ℕ) : ℝ≥0) * δ
  obtain ⟨reductions, fits, compares⟩ := C.selectorRowBoundedProcessors I valid shape aux slots readout cont
    (fun data _ P hP => S.orderSelectorProcessors_size x fit old t i data P hP) row
  let mix (b : Bool) := processMixture reductions (fun _ => widthChallengeLaw F κ width (some .two) b) id
  have endpoint (b : Bool) :
      dist (view (.rows (j + if b then 0 else 1))) (mix b) ≤ (error : ℝ≥0) := by
    let switched := j + if b then 0 else 1
    let mid := selectorRowsView (fun _ => aux) (selectorReadoutProcess slots readout) switched
    have hNative : dist (view (.rows switched)) mid ≤
        ((nativeDraws : ℝ≥0) * δ : ℝ≥0) :=
      S.orderSelectorViewGiven_dist_of_processors valid shape f x indices hWirings hPlan hLayout hSharing
        old t prev i switched hPrefix
    have hLocal : dist mid (mix b) ≤ ((rowDraws : ℝ≥0) * δ : ℝ≥0) := by
      rw [dist_comm]
      exact compares b
    refine ((dist_triangle _ mid _).trans (add_le_add hNative hLocal)).trans_eq ?_
    simp only [error, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, add_mul, NNReal.coe_add]
  have enough : cap + (fairWidthCircuitSize F κ width (C.scalarTapeWidth I) (some .two) +
      c_bilateral_projection F κ 3) ≤ reserve := by
    unfold cap
    rw [Nat.add_comm _ cont]
    exact hSize
  have cmp := C.widthComparison_indist_of_fair I valid shape (w := width) (source := some .two) (cap := cap) reductions fits (endpoint true) (endpoint false) enough secure D hD
  have hChoice : S.plan.toFECounts ∈ counts.choices := by
    rw [hPlan]
    exact C.planChoice_mem I S.hk indices hIndices S.wirings hWirings
  have hDraw : nativeDraws + rowDraws + 3 * width ≤ counts.fieldOperationBound :=
    S.selectorComparisonDraws_le_fieldOperationBound counts hChoice correct t i
  have hScaled : (nativeDraws : ℝ≥0) + rowDraws + (3 * width : ℕ) ≤ counts.fieldOperationBound := by
    exact_mod_cast hDraw
  have hRank := C.quadWidthSlack_le_fieldErrorUnit I valid shape
  change def_adv D (view (.rows j)) (view (.rows (j + 1))) ≤ _ at cmp
  calc
    _ ≤ _ := cmp
    _ = eps + 2 * ((nativeDraws : ℝ≥0) + rowDraws + (3 * width : ℕ)) * δ + quadWidthSlack F κ := by
      simp only [error, Nat.cast_add]
      ring
    _ ≤ _ := by gcongr

end SetupPlan

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Produce the bounded selector comparisons using the native fair prefix approximation. -/
theorem exists_nativeSelectorReductions_of_prefix (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ)
    (buildPrefix : ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
      ∀ (x : def_bits I.messageWidth) (old t : Fin C.levels), InstructionList.previousLevel t = some old →
        ∀ i, S.SelectorPrefixApprox x (C.seedFits I valid) old t i
          (viewWidth.eval (I.innerY C.generator C.compression C.constants))) :
    ∃ reserve : Polynomial ℕ, NativeSelectorReductions C valid viewWidth reserve := by
  obtain ⟨reserve, hReserve⟩ := exists_selectorReductionReserve C valid viewWidth
  refine ⟨reserve, fun I shape => ?_⟩
  intro Y hk counts δ t₀ eps secure o f x D hD indices hIndices wirings hWirings P error t old prev i j active
  let view := orderSelectorViewGiven (n := viewWidth.eval Y) f x hk indices t i.val
  have failed (hFail : ∀ groups, prepareSetupFromPublic C I o f hk wirings groups = none) :
      def_adv D (view (.rows j)) (view (.rows (j + 1))) ≤ error + δ := by
    have hEq (phase : SelectorOrderPhase) : view phase = PMF.pure (fun _ => false) :=
      orderSelectorViewGiven_setup_none f x hk indices wirings hWirings hFail t i.val phase
    simp only [hEq, def_adv, Cslib.Crypto.Game.advantage_self, zero_le]
  cases hLayout : selectedLayout (C.gridLog I) f.val with
  | none => exact failed (fun groups => by simp [prepareSetupFromPublic, hLayout])
  | some layout =>
    cases hSharing : sharingForLayout (C.formulaBound I) layout with
    | none => exact failed (fun groups => by
        simp only [prepareSetupFromPublic, hLayout, bind, Option.bind_some]
        exact congrArg (fun read => read.bind fun data =>
          some (SetupPlan.mk hk wirings (publicPlan C I (C.rows I wirings) hk) layout data groups)) hSharing)
    | some sharing =>
      obtain ⟨groups, _⟩ := (orderDescriptionLaw C I).support_nonempty
      let S : SetupPlan C I o := ⟨hk, wirings, P, layout, sharing, groups⟩
      have correct : S.plan.InstructionsCorrect := (def_instruction_list C I valid shape hk wirings).1
      exact S.nativeSelectorComparison_adv valid shape f x indices hIndices hWirings rfl correct hLayout hSharing
        old t prev i j active (buildPrefix I shape S rfl correct x old t prev i) (hReserve I shape S rfl correct t i)
        eps secure D hD

end Obfuscation.FE1

end
