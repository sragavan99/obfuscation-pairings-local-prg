module

public import Obfuscation.Lib.FE1.OrderQuadNativeApprox
import Obfuscation.Proofs.def_instruction_list

/-!
Outside Lean: cslib-frontier's `Game.advantage_self`, and Mathlib's
natural cast and arithmetic laws.
Checks the native quadratic comparison bundle, including failed setup, one
fixed reserve, and the three statistical charges required by the order chain.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n t₀ reserve : ℕ} {Tape : Type}

private theorem firstWidth_ge (P : PublicPlan C I) (t : Fin C.levels) : 3 ≤ P.firstWidth t := by
  unfold PublicPlan.firstWidth InstructionList.firstWidth InstructionList.firstCount
  dsimp only
  split
  · exact (le_max_left _ _).trans (by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right _
        (show 1 ≤ C.rootBlocks I by unfold Configuration.rootBlocks; omega))
  · exact le_max_left _ _

private theorem secondWidth_ge (P : PublicPlan C I) (t : Fin C.levels) : 3 ≤ P.secondWidth t :=
  le_max_left _ _

/-- The three native comparisons have the uniform errors used by the order chain. -/
def NativeQuadraticReductions (C : Configuration) (valid : C.Valid)
    (viewWidth reserve : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let hk := C.levels_pos valid
    let counts := C.securityCounts I hk
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    ∀ (t₀ : ℕ) (eps : ℝ≥0),
      Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t₀ + reserve.eval Y) eps →
      ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
        (D : def_circuit (viewWidth.eval Y) 1), def_test t₀ D →
      ∀ indices ∈ (orderIndexLaw C I).support, ∀ wirings : C.CompiledWirings I,
        C.wiringsFromIndices I indices = some wirings → ∀ t : Fin C.levels,
      let view := orderQuadViewGiven (n := viewWidth.eval Y) f x hk indices t
      let error := eps + 2 * (counts.fieldOperationBound : ℝ≥0) * δ
      def_adv D (view .honest) (view .uniformStack) ≤ error ∧
        def_adv D (view .abortSingular) (view .uniformFirstRow) ≤ error + δ ∧
        def_adv D (view .uniformFirstRow) (view .uniformSecondRow) ≤ error + δ

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- The native prefix approximation required before any of the three comparison reductions. -/
def QuadPrefixApprox (x : def_bits I.messageWidth) (t : Fin C.levels)
    (tapes : PMF Tape) (aux : S.OrderQuadAuxAdvice t (S.nativeQuadAuxSize t) Tape) (n : ℕ) : Prop :=
  ∀ phase d, d ∈ (C.pairing.setup (C.groupIndex I)).support →
    ∀ groups ∈ (orderDescriptionLaw C I).support,
    let T := (S.suffixWithGroups groups).orderContinuationPlan t d
    dist ((T.orderState x true).bind fun ready => ready.elim (PMF.pure fun _ => false) fun H =>
        (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel (n := n) t))
      (S.orderQuadAdviceExactView t aux tapes d groups phase) ≤
      (S.plan.orderFieldDrawCount : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem nativeQuadComparison_adv (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (t : Fin C.levels) (tapes : PMF Tape) (aux : S.OrderQuadAuxAdvice t (S.nativeQuadAuxSize t) Tape)
    (hPrefix : S.QuadPrefixApprox x t tapes aux n)
    (hCap : let F := C.pairing
      let κ := C.groupIndex I
      let u := S.plan.firstWidth t
      let v := S.plan.secondWidth t
      let Q := S.plan.columns t
      let a := S.orderViewInputWidth
      let c := S.nativeQuadAuxSize t
      let ell := C.scalarTapeWidth I
      let cap := S.orderContinuationCircuitSize t n
      quadOrderResponseReductionSize F κ u v Q a c ell + cap ≤ reserve ∧
        quadOrderFirstReductionSize F κ u v Q a c ell + cap ≤ reserve ∧
        quadOrderSecondReductionSize F κ u v Q a c ell + cap ≤ reserve)
    (eps : ℝ≥0) (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t₀ + reserve) eps)
    (D : def_circuit n 1) (hD : def_test t₀ D) :
    let counts := C.securityCounts I S.hk
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    let error := eps + 2 * (counts.fieldOperationBound : ℝ≥0) * δ
    let view := orderQuadViewGiven (n := n) f x S.hk indices t
    def_adv D (view .honest) (view .uniformStack) ≤ error ∧
      def_adv D (view .abortSingular) (view .uniformFirstRow) ≤ error + δ ∧
      def_adv D (view .uniformFirstRow) (view .uniformSecondRow) ≤ error + δ := by
  intro counts δ error view
  obtain ⟨hR, hF, hS⟩ := hCap
  let prefixSuffix := S.plan.orderFieldDrawCount + ((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum
  have hChoice : S.plan.toFECounts ∈ counts.choices := by
    rw [hplan]
    exact C.planChoice_mem I S.hk indices hindices S.wirings hwirings
  have hDraw : prefixSuffix + quadOrderTapeCount (S.plan.firstWidth t) (S.plan.secondWidth t) ≤
      counts.fieldOperationBound := by
    have h := S.quadOrderTapes_le_fieldOperationBound counts hChoice t
    change S.plan.orderFieldDrawCount + quadOrderTapeCount (S.plan.firstWidth t) (S.plan.secondWidth t) +
      ((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum ≤ counts.fieldOperationBound at h
    dsimp only [prefixSuffix]
    omega
  exact quadOrderNativeAdvantages valid shape (orderQuadAdviceLaw C I tapes) aux (S.orderQuadReadoutProcessors t)
    (S.orderContinuationCircuitSize t n) (fun advice _ => S.orderQuadReadoutProcessors_size t advice)
    (firstWidth_ge S.plan t) (secondWidth_ge S.plan t) hR hF hS eps secure D hD view
    prefixSuffix counts.fieldOperationBound hDraw (fun phase =>
      S.orderQuadViewGiven_dist_of_readout valid shape f x indices hwirings hplan hlayout hsharing
        t phase aux tapes (hPrefix phase))

end SetupPlan

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Assemble the native quadratic subchain from the checked native prefix processors. -/
theorem exists_nativeQuadraticReductions_of_prefix (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ)
    (buildPrefix : ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
      ∀ (x : def_bits I.messageWidth) (t : Fin C.levels),
        ∃ (Tape : Type) (tapes : PMF Tape) (aux : S.OrderQuadAuxAdvice t (S.nativeQuadAuxSize t) Tape),
          S.QuadPrefixApprox x t tapes aux (viewWidth.eval (I.innerY C.generator C.compression C.constants))) :
    ∃ reserve : Polynomial ℕ, NativeQuadraticReductions C valid viewWidth reserve := by
  obtain ⟨reserve, hReserve⟩ := exists_nativeQuadReserve C valid viewWidth
  refine ⟨reserve, fun I shape => ?_⟩
  intro Y hk counts δ t₀ eps secure o f x D hD indices hindices wirings hwirings t view error
  have failed (hFail : ∀ groups, prepareSetupFromPublic C I o f hk wirings groups = none) :
      def_adv D (view .honest) (view .uniformStack) ≤ error ∧
        def_adv D (view .abortSingular) (view .uniformFirstRow) ≤ error + δ ∧
        def_adv D (view .uniformFirstRow) (view .uniformSecondRow) ≤ error + δ := by
    have hEq (phase : QuadOrderPhase) : view phase = PMF.pure (fun _ => false) :=
      orderQuadViewGiven_setup_none f x hk indices wirings hwirings hFail t phase
    simp only [hEq, def_adv, Cslib.Crypto.Game.advantage_self, zero_le, and_self]
  cases hlayout : selectedLayout (C.gridLog I) f.val with
  | none => exact failed (fun groups => by simp [prepareSetupFromPublic, hlayout])
  | some layout =>
    cases hsharing : sharingForLayout (C.formulaBound I) layout with
    | none => exact failed (fun groups => by
        simp only [prepareSetupFromPublic, hlayout, bind, Option.bind_some]
        exact congrArg (fun read => read.bind fun data =>
          some (SetupPlan.mk hk wirings (publicPlan C I (C.rows I wirings) hk) layout data groups)) hsharing)
    | some sharing =>
      obtain ⟨groups, _⟩ := (orderDescriptionLaw C I).support_nonempty
      let S : SetupPlan C I o := ⟨hk, wirings, publicPlan C I (C.rows I wirings) hk, layout, sharing, groups⟩
      have correct : S.plan.InstructionsCorrect := (def_instruction_list C I valid shape hk wirings).1
      obtain ⟨Tape, tapes, aux, hPrefix⟩ := buildPrefix I shape S rfl correct x t
      exact S.nativeQuadComparison_adv valid shape f x indices hindices hwirings rfl hlayout hsharing
        t tapes aux hPrefix (hReserve I shape S rfl correct t) eps secure D hD

end Obfuscation.FE1

end
