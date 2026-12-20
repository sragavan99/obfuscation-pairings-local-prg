module

public import Obfuscation.Lib.FE1.OrderContinuationCircuit
public import Obfuscation.Lib.FE1.QuadOrderNativeAdvantages
import Obfuscation.Lib.FE1.GarblingMatrix
import CslibFrontier.Probability.Product.Resample

/-!
Outside Lean: cslib-frontier's `PMF.bind_pi_function_update` and
`PMF.mem_support_pi_iff`, and Mathlib's PMF bind and map, and update laws.
Checks that the active quadratic description can be sampled from the challenge
independently of the descriptions and tapes of the advice.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF NNReal

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

theorem orderContinuationGroups_eq_update (groups : C.LevelDescriptions I)
    (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) :
    (S.suffixWithGroups groups).orderContinuationGroups t d = Function.update groups t d := by
  funext j
  by_cases h : j = t
  · subst j
    simp only [orderContinuationGroups, ite_true, Function.update_self]
  · rw [Function.update_of_ne h]
    simp only [orderContinuationGroups, h, ite_false, suffixWithGroups]

private theorem orderDescriptionLaw_resample {α : Type} (t : Fin C.levels) (readout : C.LevelDescriptions I → PMF α) :
    ((orderDescriptionLaw C I).bind readout) =
      (C.pairing.setup (C.groupIndex I)).bind fun d =>
        (orderDescriptionLaw C I).bind fun groups => readout (Function.update groups t d) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let _ : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  unfold orderDescriptionLaw independentLevelGroups
  have h := bind_pi_function_update (fun _ : Fin C.levels => F.setup κ) t (F.setup κ) readout
  rw [Function.update_eq_self] at h
  exact h.symm

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- Once a setup succeeds, the plan and layout depend on the public data alone. -/
theorem orderQuadViewGiven_resample (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (t : Fin C.levels) (phase : QuadOrderPhase) :
    orderQuadViewGiven (n := n) f x S.hk indices t phase =
      (C.pairing.setup (C.groupIndex I)).bind fun d => (orderDescriptionLaw C I).bind fun groups =>
        let T := (S.suffixWithGroups groups).orderContinuationPlan t d
        (T.orderState x true).bind fun ready => ready.elim (PMF.pure fun _ => false) fun H =>
          (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t) := by
  have prepared (groups : C.LevelDescriptions I) :
      prepareSetupFromPublic C I o f S.hk S.wirings groups = some (S.suffixWithGroups groups) := by
    simp only [prepareSetupFromPublic, hlayout, hsharing, Option.bind_some, bind, pure]
    rw [← hplan]
    rfl
  simp only [orderQuadViewGiven, orderWithHonestState, orderSetupGivenIndices, PMF.bind_map,
    Function.comp_def, hwirings, Option.bind_some, prepared, Option.elim_some]
  have h (groups : C.LevelDescriptions I) (d : C.pairing.Desc (C.groupIndex I)) :
      (S.suffixWithGroups groups).orderContinuationPlan t d =
        S.suffixWithGroups (Function.update groups t d) :=
    congrArg S.suffixWithGroups (S.orderContinuationGroups_eq_update groups t d)
  refine (orderDescriptionLaw_resample t _).trans ?_
  apply congrArg (C.pairing.setup (C.groupIndex I)).bind
  funext d
  apply congrArg (orderDescriptionLaw C I).bind
  funext groups
  exact congrArg (fun T : SetupPlan C I o => (T.orderState x true).bind fun ready =>
    ready.elim (PMF.pure (fun _ => false)) fun H =>
      (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel (n := n) t)) (h groups d).symm

/-- Every description in the overwritten advice array is on the original setup support. -/
theorem orderContinuationPlan_support {groups : C.LevelDescriptions I}
    (hg : groups ∈ (orderDescriptionLaw C I).support)
    (t : Fin C.levels) {d : C.pairing.Desc (C.groupIndex I)}
    (hd : d ∈ (C.pairing.setup (C.groupIndex I)).support) :
    ∀ j, ((S.suffixWithGroups groups).orderContinuationPlan t d).groups j ∈
      (C.pairing.setup (C.groupIndex I)).support := by
  let F := C.pairing
  let κ := C.groupIndex I
  let _ : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  unfold orderDescriptionLaw independentLevelGroups at hg
  intro j
  change (S.suffixWithGroups groups).orderContinuationGroups t d j ∈ (F.setup κ).support
  rw [S.orderContinuationGroups_eq_update]
  by_cases h : j = t
  · subst j
    simpa only [Function.update_self] using hd
  · rw [Function.update_of_ne h]
    exact (PMF.mem_support_pi_iff _ _).mp hg j

end SetupPlan

/-- A setup failure has the same constant view in every quadratic phase. -/
theorem orderQuadViewGiven_setup_none (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (hfail : ∀ groups, prepareSetupFromPublic C I o f hasRoot wirings groups = none)
    (t : Fin C.levels) (phase : QuadOrderPhase) :
    orderQuadViewGiven (n := n) f x hasRoot indices t phase = PMF.pure (fun _ => false) := by
  simp only [orderQuadViewGiven, orderWithHonestState, orderSetupGivenIndices, PMF.bind_map, Function.comp_def,
    hwirings, Option.bind_some, hfail, Option.elim_none, PMF.bind_const]

end Obfuscation.FE1

end
