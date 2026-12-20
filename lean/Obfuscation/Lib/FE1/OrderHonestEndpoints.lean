module

public import Obfuscation.Lib.FE1.OrderRefreshTape
public import Obfuscation.Lib.FE1.OrderRefreshLaw
public import Obfuscation.Lib.FE1.OrderRootLaw
public import Obfuscation.Lib.FE1.OrderReshareEndpoint
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.OrderTapePacking
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
Outside Lean: cslib-frontier's `PMF.pi_uniformOfFintype`,
`PMF.bind_congr_on_support` and `PMF.mem_support_pi_iff`, Mathlib's
`PMF.bind_comm`, `PMF.bind_bind` and map laws, and Lean's dependent
function update equations.
Checks that the honest quadratic phase samples exactly the same current
level as the native tape, with the prefix and suffix continuations retained.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

theorem bind_uniform_refresh {ι : Type} {α : ι → Type} {β : Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i : ι) (run : ((j : ι) → α j) → PMF β) :
    (PMF.uniformOfFintype ((j : ι) → α j)).bind run =
      (PMF.uniformOfFintype ((j : ι) → α j)).bind (fun values =>
        (PMF.uniformOfFintype (α i)).bind (fun value => run (Function.update values i value))) := by
  classical
  simpa only [PMF.pi_uniformOfFintype] using
    bind_pi_refresh (fun j => PMF.uniformOfFintype (α j)) i run

namespace SetupPlan

variable (S : SetupPlan C I o)

private def completeOnDraws (t : Fin C.levels)
    (data : QuadAuxData (C.pairing.Scalar (C.groupIndex I) (S.groups t))
      (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t) 0)
    (setup : Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t))
    (rows : Fin 6 → C.pairing.Scalar (C.groupIndex I) (S.groups t)) : S.plan.CompleteLevelWord t :=
  let quad := def_quad_scheme C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)
  let master := quad.setupOnTape (S.groups t) (setupTapeOfDraws S t setup)
  let ct := quad.encryptOnTape master.publicKey data.z₁ data.z₂ (quadRowsOfDraws rows)
  quadEncodeView master.publicKey (quad.key master ∘ data.forms) ct

private theorem quadOrderHonest_onDraws (H : OrderHonestState S) (t : Fin C.levels) :
    (quadOrderGivenGroup (H.quadData t) .honest).bind (H.finishOrderLevel (n := n) t) =
      (PMF.uniformOfFintype _).bind fun setup =>
        (PMF.uniformOfFintype _).bind fun rows =>
          H.finishOrderLevel t (some (S.completeOnDraws t (H.quadData t) setup rows)) := by
  simp only [quadOrderGivenGroup, quadOrderHonest, QuadScheme.encrypt, PMF.map_bind, PMF.map_comp,
    PMF.bind_map, PMF.bind_bind, Function.comp_def, completeOnDraws,
    ← uniform_setupTapeOfDraws S t, ← uniform_quadRowsOfDraws C.pairing (C.groupIndex I) (S.groups t)]

private theorem completeLevel_onDraws (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (t : Fin C.levels) (hfit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I)
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    H.completeLevel t = S.completeOnDraws t (H.quadData t) (setup t) (rows t) := by
  let H := S.honestStateOnDraws x fit setup leading rows selectors
  have fromRows := S.honestStateOnDraws_fieldRows x fit hPlan setup leading rows selectors t hfit
  change H.completeLevel t = _
  unfold OrderHonestState.completeLevel completeOnDraws
  dsimp only
  rw [show H.fieldRows t = _ from fromRows]
  have fromSetup : S.setupTape t H.setupTail = setupTapeOfDraws S t (setup t) :=
    setupTape_readDraws S setup t hfit
  simp only [SetupPlan.quadMaster, fromSetup]
  rfl

theorem orderState_honestLevel (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (fieldFit : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (t : Fin C.levels) :
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) fun H =>
      H.finishOrderLevel (n := n) t (some (H.completeLevel t))) =
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) fun H =>
      (quadOrderGivenGroup (H.quadData t) .honest).bind (H.finishOrderLevel t)) := by
  classical
  let U := PMF.uniformOfFintype (SetupDraws S)
  let L := PMF.uniformOfFintype (OrderPrefixDraws C I)
  let R := PMF.uniformOfFintype S.QuadraticRowDraws
  let P := PMF.uniformOfFintype S.LevelSelectorDraws
  let A := PMF.uniformOfFintype (Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t))
  let B := PMF.uniformOfFintype (Fin 6 → C.pairing.Scalar (C.groupIndex I) (S.groups t))
  let state := S.honestStateOnDraws x fit
  let emit := fun setup leading rows selectors =>
    let H := state setup leading rows selectors
    H.finishOrderLevel (n := n) t (some (H.completeLevel t))
  have prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by
    rw [hPlan]
    rfl
  simp only [S.orderState_exact_draws x fit prefixWidth, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Option.elim_some]
  change (U.bind fun a => L.bind fun l => R.bind fun b => P.bind fun p => emit a l b p) =
    (U.bind fun a => L.bind fun l => R.bind fun b => P.bind fun p =>
      (quadOrderGivenGroup ((state a l b p).quadData t) .honest).bind ((state a l b p).finishOrderLevel t))
  have mix (a : SetupDraws S) (l : OrderPrefixDraws C I) (b : S.QuadraticRowDraws)
      (p : S.LevelSelectorDraws) : (A.bind fun newSetup => B.bind fun newRow =>
        emit (Function.update a t newSetup) l (Function.update b t newRow) p) =
      (quadOrderGivenGroup ((state a l b p).quadData t) .honest).bind ((state a l b p).finishOrderLevel t) := by
    rw [S.quadOrderHonest_onDraws (state a l b p) t]
    apply congrArg A.bind
    funext newSetup
    apply congrArg B.bind
    funext newRow
    let nextSetup := Function.update a t newSetup
    let nextRows := Function.update b t newRow
    let H := state a l b p
    let K := state nextSetup l nextRows p
    have retain := S.honestStateOnDraws_retain (n := n) x fit hPlan t a nextSetup l b nextRows p fieldFit
      (fun j hj => (Function.update_of_ne (ne_of_lt hj) newSetup a).symm)
      (fun j hj => (Function.update_of_ne (ne_of_lt hj) newRow b).symm)
    change H.quadData t = K.quadData t ∧ H.finishOrderLevel t = K.finishOrderLevel t at retain
    change K.finishOrderLevel t (some (K.completeLevel t)) = _
    rw [S.completeLevel_onDraws x fit hPlan t (fieldFit t) nextSetup l nextRows p]
    rw [← retain.2, ← retain.1]
    simp only [nextSetup, nextRows, Function.update_self]
    rfl
  simp only [← mix]
  have rowMix (a : SetupDraws S) (l : OrderPrefixDraws C I) :
      (R.bind fun b => P.bind fun p => emit a l b p) =
        (R.bind fun b => P.bind fun p => B.bind fun newRow => emit a l (Function.update b t newRow) p) := by
    conv_lhs => rw [show (R.bind (fun b => P.bind fun p => emit a l b p)) = _ from
      bind_uniform_refresh t (fun b => P.bind fun p => emit a l b p)]
    apply congrArg R.bind
    funext b
    exact PMF.bind_comm B P (fun newRow p => emit a l (Function.update b t newRow) p)
  conv_lhs => rw [show (U.bind (fun a => L.bind fun l => R.bind fun b => P.bind fun p => emit a l b p)) = _ from
    bind_uniform_refresh t (fun a => L.bind fun l => R.bind fun b => P.bind fun p => emit a l b p)]
  apply congrArg U.bind
  funext a
  simp only [rowMix]
  rw [PMF.bind_comm A L]
  apply congrArg L.bind
  funext l
  rw [PMF.bind_comm A R]
  apply congrArg R.bind
  funext b
  exact PMF.bind_comm A P (fun newSetup p => B.bind fun newRow =>
    emit (Function.update a t newSetup) l (Function.update b t newRow) p)

end SetupPlan

theorem orderSetupGivenIndices_groups_support (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (S : SetupPlan C I o) (hS : some S ∈ (orderSetupGivenIndices f hasRoot indices).support)
    (t : Fin C.levels) : S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support := by
  let : Finite (C.pairing.Desc (C.groupIndex I)) := Finite.of_injective
    (C.pairing.encodeDesc _) (C.pairing.format _).encodeDesc_injective
  unfold orderSetupGivenIndices at hS
  obtain ⟨groups, hgroups, hprep⟩ := (PMF.mem_support_map_iff _ _ _).mp hS
  simp only [hwirings, Option.bind_some] at hprep
  rw [(prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hprep).2]
  unfold orderDescriptionLaw independentLevelGroups at hgroups
  exact (PMF.mem_support_pi_iff _ groups).mp hgroups t

theorem orderSetupGivenIndices_publicPlan (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (S : SetupPlan C I o) (hS : some S ∈ (orderSetupGivenIndices f hasRoot indices).support) :
    S.plan = publicPlan C I (C.rows I S.wirings) S.hk := by
  rw [orderSetupGivenIndices_wirings f hasRoot indices wirings hwirings S hS]
  exact orderSetupGivenIndices_plan f hasRoot indices wirings hwirings S hS

theorem orderExactViewGiven_eq_deepest (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) (valid : C.Valid)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings) :
    orderExactViewGiven (n := n) f x hasRoot indices =
      orderQuadViewGiven f x hasRoot indices ⟨C.levels - 1, Nat.sub_lt hasRoot (by decide)⟩ .honest := by
  let t : Fin C.levels := ⟨C.levels - 1, Nat.sub_lt hasRoot (by decide)⟩
  unfold orderExactViewGiven orderQuadViewGiven orderWithHonestState
  apply PMF.bind_congr_on_support
  intro ready hready
  cases ready with
  | none => rfl
  | some S =>
    simp only [Option.elim_some]
    have last : C.levels ≤ t.val + 1 := by dsimp only [t]; omega
    simp_rw [← OrderHonestState.finishOrderLevel_deepest _ t last]
    exact S.orderState_honestLevel x (C.seedFits I valid)
      (orderSetupGivenIndices_publicPlan f hasRoot indices wirings hwirings S hready)
      (fun j => C.orderFits_scalarTapeWidth I valid
        (orderSetupGivenIndices_groups_support f hasRoot indices wirings hwirings S hready j)) t

theorem orderReshareViewGiven_saturated (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) (valid : C.Valid)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (t old : Fin C.levels) (hprev : InstructionList.previousLevel t = some old) :
    orderReshareViewGiven (n := n) f x hasRoot indices t
        (((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).map SelectionInstructions.triples).sum =
      orderQuadViewGiven f x hasRoot indices old .honest := by
  unfold orderReshareViewGiven orderQuadViewGiven orderWithHonestState
  apply PMF.bind_congr_on_support
  intro ready hready
  cases ready with
  | none => rfl
  | some S =>
    simp only [Option.elim_some, hprev]
    rw [← orderSetupGivenIndices_plan f hasRoot indices wirings hwirings S hready]
    simp only [OrderHonestState.finishOrderSelection_saturated (hprev := hprev)]
    exact S.orderState_honestLevel x (C.seedFits I valid)
      (orderSetupGivenIndices_publicPlan f hasRoot indices wirings hwirings S hready)
      (fun j => C.orderFits_scalarTapeWidth I valid
        (orderSetupGivenIndices_groups_support f hasRoot indices wirings hwirings S hready j)) old

end Obfuscation.FE1

end

