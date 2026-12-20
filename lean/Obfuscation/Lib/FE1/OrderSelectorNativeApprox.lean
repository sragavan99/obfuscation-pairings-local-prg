module

public import Obfuscation.Lib.FE1.OrderSelectorAdvice
import Obfuscation.Lib.FE1.GarblingMatrix
import CslibFrontier.Probability.Product.Resample

/-!
Checks the native selector row factorization and the statistical charge
for replacing the exact prefix and continuation by fair tapes.
Outside Lean: cslib-frontier's `PMF.bind_pi_function_update` and Mathlib's
PMF bind and map laws, triangle inequality and nonnegative real casts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF NNReal

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

set_option maxHeartbeats 1000000 in
/-- Independently resample the native receiving description. -/
theorem orderSelectorViewGiven_resample (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (old t : Fin C.levels) (prev : InstructionList.previousLevel t = some old)
    (i : Fin (S.plan.instructions.incoming t).length) (phase : SelectorOrderPhase) :
    orderSelectorViewGiven (n := n) f x S.hk indices t i.val phase =
      (C.pairing.setup (C.groupIndex I)).bind fun d => (orderDescriptionLaw C I).bind fun groups =>
        let T := (S.suffixWithGroups groups).orderContinuationPlan t d
        (T.orderState x true).bind fun ready => ready.elim (PMF.pure fun _ => false) fun H =>
          H.finishOrderSelection t (H.selectorColumns old t i.val phase) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let _ : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  let run (T : SetupPlan C I o) : BitLaw n := (T.orderState x true).bind fun ready =>
    ready.elim (PMF.pure fun _ => false) fun H => H.finishOrderSelection t (H.selectorColumns old t i.val phase)
  have prepared (groups : C.LevelDescriptions I) :
      prepareSetupFromPublic C I o f S.hk S.wirings groups = some (S.suffixWithGroups groups) := by
    simp only [prepareSetupFromPublic, hlayout, hsharing, Option.bind_some, bind, pure]
    rw [← hplan]
    rfl
  simp only [orderSelectorViewGiven, orderWithHonestState, orderSetupGivenIndices, PMF.bind_map,
    Function.comp_def, hwirings, Option.bind_some, prepared, Option.elim_some, prev]
  change (orderDescriptionLaw C I).bind (fun groups => run (S.suffixWithGroups groups)) = _
  have h := bind_pi_function_update (fun _ : Fin C.levels => F.setup κ) t (F.setup κ)
    (fun groups => run (S.suffixWithGroups groups))
  rw [Function.update_eq_self] at h
  unfold orderDescriptionLaw independentLevelGroups
  refine h.symm.trans ?_
  apply congrArg (F.setup κ).bind
  funext d
  apply congrArg (PMF.pi (fun _ : Fin C.levels => F.setup κ)).bind
  funext groups
  exact congrArg (run ∘ S.suffixWithGroups) (S.orderContinuationGroups_eq_update groups t d).symm

def orderSelectorProcessors (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (old t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) (data : S.OrderSelectorData t i) :
    PMF (def_circuit (selectorNodeReadoutWidth C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)) n) :=
  let coin := data.earlier
  let A := S.suffixWithGroups coin.1
  let H := A.honestStateOnFairDraws x fit coin.2
  A.selectorContinuationCircuitLaw t i (H.selectorContinuationAdvice old t) H.completeLevel H.encryption.powerB

theorem orderSelectorProcessors_size (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (old t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) (data : S.OrderSelectorData t i)
    (R : def_circuit (selectorNodeReadoutWidth C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)) n)
    (hR : R ∈ (S.orderSelectorProcessors x fit old t i data).support) :
    circuitSize R ≤ S.selectorActiveContinuationSize t i + S.orderContinuationCircuitSize t n :=
  (S.suffixWithGroups data.earlier.1).selectorContinuationCircuitLaw_size t i _ _ _ R hR

/-- Exact native prefix coins have a uniform statistical approximation. -/
def SelectorPrefixApprox (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (old t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) (n : ℕ) : Prop :=
  ∀ (j : ℕ) d, d ∈ (C.pairing.setup (C.groupIndex I)).support →
    ∀ groups ∈ (orderDescriptionLaw C I).support,
    let T := (S.suffixWithGroups groups).orderContinuationPlan t d
    dist ((T.orderState x true).bind fun ready => ready.elim (PMF.pure fun _ => false) fun H =>
        H.finishOrderSelection (n := n) t (H.selectorColumns old t i.val (.rows j)))
      ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun tape =>
        S.orderSelectorExactAdvice x fit old t i (groups, tape) d (.rows j)) ≤
      (S.plan.orderFieldDrawCount : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem orderSelectorViewGiven_dist_of_processors (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hwirings : C.wiringsFromIndices I indices = some S.wirings)
    (hplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hlayout : selectedLayout (C.gridLog I) f.val = some S.layout)
    (hsharing : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (old t : Fin C.levels) (prev : InstructionList.previousLevel t = some old)
    (i : Fin (S.plan.instructions.incoming t).length) (j : ℕ)
    (prefixApprox : S.SelectorPrefixApprox x (C.seedFits I valid) old t i n) :
    let fit := C.seedFits I valid
    let slots := selectorNodeReadoutSlots C.pairing (C.groupIndex I) (S.SelectorContinuationNode t i)
    let aux := S.orderSelectorAdviceLaw.map (S.orderSelectorData x fit old t i)
    dist (orderSelectorViewGiven (n := n) f x S.hk indices t i.val (.rows j))
      (selectorRowsView (fun _ => aux) (selectorReadoutProcess slots (S.orderSelectorProcessors x fit old t i)) j) ≤
      ((((S.plan.orderFieldDrawCount + S.selectorContinuationDraws t : ℕ) : ℝ≥0) *
        SecurityCounts.fieldErrorUnit (C.groupW I)) : ℝ≥0) := by
  intro fit slots aux
  rw [S.orderSelectorViewGiven_resample f x indices hwirings hplan hlayout hsharing old t prev i (.rows j)]
  unfold selectorRowsView
  refine bind_dist_le_const _ _ _ _ (fun d hd => ?_)
  simp only [selectorGivenGroup, aux, orderSelectorAdviceLaw, orderQuadAdviceLaw,
    PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine bind_dist_le_const _ _ _ _ (fun groups hg => ?_)
  let A := S.suffixWithGroups groups
  let raw := PMF.uniformOfFintype S.OrderQuadFairCoins
  let mid := raw.bind fun tape => S.orderSelectorExactAdvice (n := n) x fit old t i (groups, tape) d (.rows j)
  refine (dist_triangle _ mid _).trans ?_
  have replacement : dist mid (raw.bind fun tape =>
      let data := S.orderSelectorData x fit old t i (groups, tape)
      (selectorRowsPowers d data j).bind ((selectorReadoutProcess slots (S.orderSelectorProcessors x fit old t i)) d data)) ≤
      (S.selectorContinuationDraws t : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
    unfold mid orderSelectorExactAdvice
    apply bind_dist_le_const
    intro tape _
    let data := S.orderSelectorData x fit old t i (groups, tape)
    let H := A.honestStateOnFairDraws x fit tape
    change dist ((selectorRowsPowers d data j).bind _) ((selectorRowsPowers d data j).bind _) ≤ _
    apply bind_dist_le_const
    intro powers _
    exact A.selectorContinuationCircuitLaw_dist valid shape t i (H.selectorContinuationAdvice old t)
      H.completeLevel H.encryption.powerB ⟨d, powers⟩ (S.orderContinuationPlan_support hg t hd)
  refine (add_le_add (prefixApprox j d hd groups hg) replacement).trans_eq ?_
  simp only [Nat.cast_add, add_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]

end SetupPlan

theorem orderSelectorViewGiven_setup_none (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (hfail : ∀ groups, prepareSetupFromPublic C I o f hasRoot wirings groups = none)
    (t : Fin C.levels) (i : ℕ) (phase : SelectorOrderPhase) :
    orderSelectorViewGiven (n := n) f x hasRoot indices t i phase = PMF.pure (fun _ => false) := by
  simp only [orderSelectorViewGiven, orderWithHonestState, orderSetupGivenIndices, PMF.bind_map, Function.comp_def,
    hwirings, Option.bind_some, hfail, Option.elim_none, PMF.bind_const]

end Obfuscation.FE1

end
