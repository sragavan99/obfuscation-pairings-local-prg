module

public import Obfuscation.Lib.FE1.OrderQuadDescription
public import Obfuscation.Lib.FE1.OrderQuadNativeSize
import Obfuscation.Lib.FE1.GarblingMatrix

/-!
Outside Lean: Mathlib's PMF bind and map equations, `dist_triangle`,
and casts into real and nonnegative real numbers.
Checks the two native sources of endpoint error when the active description
comes from a challenge and every continuation uses the same bounded tape law.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability
open scoped NNReal Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n c : ℕ} {Tape : Type}
variable (S : SetupPlan C I o)

abbrev OrderQuadAuxAdvice (t : Fin C.levels) (c : ℕ) (Tape : Type) :=
  QuadAux C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t)
    S.orderViewInputWidth c (C.LevelDescriptions I × Tape)

/-- The fixed advice for the bounded reductions consists of other groups and fair input tapes. -/
def orderQuadAdviceLaw (C : Configuration) (I : Instance) (tapes : PMF Tape) :
    PMF (C.LevelDescriptions I × Tape) :=
  (orderDescriptionLaw C I).bind fun groups => tapes.map (Prod.mk groups)

/-- The continuation only depends on the advice groups apart from its circuit input. -/
def orderQuadReadoutProcessors (t : Fin C.levels) (advice : C.LevelDescriptions I × Tape) :
    PMF (def_circuit (S.orderContinuationInputWidth t) n) :=
  (S.suffixWithGroups advice.1).orderContinuationCircuitLaw t

theorem orderQuadReadoutProcessors_size (t : Fin C.levels) (advice : C.LevelDescriptions I × Tape)
    (P : def_circuit (S.orderContinuationInputWidth t) n)
    (hP : P ∈ (S.orderQuadReadoutProcessors t advice).support) :
    circuitSize P ≤ S.orderContinuationCircuitSize t n :=
  (S.suffixWithGroups advice.1).orderContinuationCircuitLaw_size t P hP

/-- Read the auxiliary word with the exact suffix, before replacing the latter's draws. -/
def orderQuadAdviceExactView (t : Fin C.levels) (aux : S.OrderQuadAuxAdvice t c Tape) (tapes : PMF Tape)
    (d : C.pairing.Desc (C.groupIndex I)) (groups : C.LevelDescriptions I) (phase : QuadOrderPhase) : BitLaw n :=
  let A := S.suffixWithGroups groups
  let T := A.orderContinuationPlan t d
  tapes.bind fun tape =>
    let out := aux.output d (groups, tape)
    (quadOrderGivenGroup out phase).bind fun result =>
      T.orderContinuation t (A.orderContinuationPrior out.data) (A.orderContinuationMatrix out.data) result

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem orderQuadViewGiven_dist_of_readout (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (t : Fin C.levels) (phase : QuadOrderPhase) (aux : S.OrderQuadAuxAdvice t c Tape) (tapes : PMF Tape)
    (prefixApprox : ∀ d ∈ (C.pairing.setup (C.groupIndex I)).support,
      ∀ groups ∈ (orderDescriptionLaw C I).support,
      let T := (S.suffixWithGroups groups).orderContinuationPlan t d
      dist ((T.orderState x true).bind fun ready => ready.elim (PMF.pure fun _ => false) fun H =>
          (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel (n := n) t))
        (S.orderQuadAdviceExactView t aux tapes d groups phase) ≤
        (S.plan.orderFieldDrawCount : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I)) :
    dist (orderQuadViewGiven (n := n) f x S.hk indices t phase)
      (quadOrderReadoutView (orderQuadAdviceLaw C I tapes) aux (S.orderQuadReadoutProcessors t) phase) ≤
      (((S.plan.orderFieldDrawCount + (((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum) : ℕ) : ℝ≥0) *
        SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ≥0) := by
  rw [S.orderQuadViewGiven_resample f x indices hwirings hplan hlayout hsharing t phase]
  simp only [quadOrderReadoutView, orderQuadAdviceLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply bind_dist_le_const
  intro d hd
  apply bind_dist_le_const
  intro groups hg
  let A := S.suffixWithGroups groups
  let T := A.orderContinuationPlan t d
  have hGroup := S.orderContinuationPlan_support hg t hd
  have endpoint : dist (S.orderQuadAdviceExactView (n := n) t aux tapes d groups phase)
      (tapes.bind fun tape => (quadOrderGivenGroup (aux.output d (groups, tape)) phase).bind fun result =>
        (S.orderQuadReadoutProcessors (n := n) t (groups, tape)).map fun P =>
          evalCircuit P (encodeOrderLocalResult d (aux.output d (groups, tape)).data result)) ≤
        ((((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum : ℕ) : ℝ) *
          SecurityCounts.fieldErrorUnit (C.groupW I) := by
    unfold orderQuadAdviceExactView
    apply bind_dist_le_const
    intro tape _
    apply bind_dist_le_const
    intro result _
    let X : A.OrderContinuationInput t := ⟨d, (aux.output d (groups, tape)).data, result⟩
    exact A.orderContinuationCircuitLaw_dist (n := n) valid shape t X hGroup
  refine (dist_triangle _ (S.orderQuadAdviceExactView t aux tapes d groups phase) _).trans ?_
  refine (add_le_add (prefixApprox d hd groups hg) endpoint).trans_eq ?_
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, add_mul]

end Obfuscation.FE1.SetupPlan

end
