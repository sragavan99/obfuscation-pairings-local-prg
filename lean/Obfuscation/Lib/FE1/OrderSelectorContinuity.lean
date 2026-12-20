module

public import Obfuscation.Lib.FE1.OrderSelectorRetape
public import Obfuscation.Lib.FE1.OrderSelectorReadout
import Obfuscation.Lib.FE1.OrderSelectorCoinRead
import Obfuscation.Lib.FE1.OrderTapePacking
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Proofs.def_instruction_list
import Obfuscation.Proofs.lem_group_params
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
Outside Lean: cslib-frontier's `PMF.pi_uniformOfFintype` and
`PMF.bind_congr_on_support`, Mathlib's `PMF.bind_comm` and PMF map and bind
equations, and Lean's `List.mapM_pure` and dependent function update equations.
Checks the link from the first quadratic endpoint to the first selector
and the identities joining consecutive selector stages in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SelectionInstructions

variable {F : def_pairing} {κ : ℕ} (node : SelectionInstructions)

private def selectorStagePowers (next : F.Desc κ)
    (data : SelectorData F κ node.matchingCap (Fin node.grids) (Fin node.matchings) Unit)
    (tape : SelectorCoins F κ data.old next node.matchingCap (Fin node.grids) (Fin node.matchings))
    (placed fresh : Bool) : PMF (node.PowerArray next) :=
  if placed then selectorOrderPowers node next data .placed
  else if fresh then selectorOrderPowers node next data .repaired
  else PMF.pure (selectorPowersOnTape next data tape)

private theorem selectorStagePowers_average (next next' : F.Desc κ)
    (data : SelectorData F κ node.matchingCap (Fin node.grids) (Fin node.matchings) Unit)
    (masks : Fin (3 * node.triples) → F.Scalar κ data.old)
    (hmasks : node.maskDraws masks = data.masks) (hnext : next' = next) (placed fresh : Bool) :
    (PMF.uniformOfFintype (def_bits node.shiftWidth)).bind (fun shifts =>
      (PMF.uniformOfFintype (Fin (node.weightCount F κ) → F.Scalar κ next')).bind fun weights =>
        node.selectorStagePowers next data (node.selectorCoinsOfPacked (shifts, masks, hnext ▸ weights)) placed fresh) =
      selectorOrderPowers node next data (if placed then .placed else .repaired) := by
  subst next'
  cases placed <;> cases fresh
  · simp only [selectorStagePowers, Bool.false_eq_true, ite_false, selectorOrderPowers, selectorRepairedPowers]
    rw [← node.selectorCoinsOfPacked_law next data masks hmasks]
    simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, uniformBits, Function.comp_def]
  all_goals simp only [selectorStagePowers, Bool.false_eq_true, ite_false, ite_true, PMF.bind_const]

end SelectionInstructions

namespace OrderHonestState

variable {S : SetupPlan C I o} (H : OrderHonestState S) (old t : Fin C.levels)

private def selectorColumnsOn (nodes : List SelectionInstructions)
    (run : ℕ → SelectionInstructions → PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t)))) :
    PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) :=
  ((List.finRange nodes.length).mapM fun i => run i.val (nodes.get i)).map List.flatten

private def selectorStageColumns (placed : ℕ) (fresh : ℕ → Bool) :
    PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) :=
  selectorColumnsOn t (S.plan.instructions.levels old).selectors fun i node =>
    (node.selectorStagePowers (S.groups t) (H.selectorData old t node) (H.selectorTape old t node)
      (decide (i < placed)) (fresh i)).map node.columnPowers

private theorem selectorColumns_eq_columnsOn (hprev : InstructionList.previousLevel t = some old)
    (i : ℕ) (phase : SelectorOrderPhase) :
    H.selectorColumns old t i phase =
      selectorColumnsOn t (S.plan.instructions.levels old).selectors (fun j node =>
        let data := H.selectorData old t node
        (if j < i then selectorOrderPowers node (S.groups t) data .placed
          else if j = i then selectorOrderPowers node (S.groups t) data phase
          else PMF.pure (selectorPowersOnTape (S.groups t) data (H.selectorTape old t node))).map node.columnPowers) := by
  have incoming : S.plan.instructions.incoming t = (S.plan.instructions.levels old).selectors := by
    simp only [InstructionList.incoming, hprev, Option.elim_some]
  let run := fun j node =>
    let data := H.selectorData old t node
    (if j < i then selectorOrderPowers node (S.groups t) data .placed
      else if j = i then selectorOrderPowers node (S.groups t) data phase
      else PMF.pure (selectorPowersOnTape (S.groups t) data (H.selectorTape old t node))).map node.columnPowers
  change selectorColumnsOn t (S.plan.instructions.incoming t) run =
    selectorColumnsOn t (S.plan.instructions.levels old).selectors run
  rw [incoming]

private theorem selectorColumns_stage_repaired (hprev : InstructionList.previousLevel t = some old) (i : ℕ) :
    H.selectorColumns old t i .repaired = H.selectorStageColumns old t i (fun j => decide (j = i)) := by
  rw [H.selectorColumns_eq_columnsOn old t hprev, selectorStageColumns]
  simp only [SelectionInstructions.selectorStagePowers, decide_eq_true_eq]

private theorem selectorColumns_stage_placed (hprev : InstructionList.previousLevel t = some old) (i : ℕ) :
    H.selectorColumns old t i .placed = H.selectorStageColumns old t (i + 1) (fun _ => false) := by
  rw [H.selectorColumns_eq_columnsOn old t hprev, selectorStageColumns]
  apply congrArg (selectorColumnsOn t (S.plan.instructions.levels old).selectors)
  funext j node
  have inst : j < i + 1 ↔ j < i ∨ j = i := by omega
  simp only [SelectionInstructions.selectorStagePowers, decide_eq_true_eq, inst, Bool.false_eq_true, ite_false]
  by_cases before : j < i <;> by_cases atI : j = i <;> simp [before, atI]

private theorem quadOrderSecondRow_stage (hprev : InstructionList.previousLevel t = some old)
    (shape : C.ValidInstance I) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hInstructions : S.plan.InstructionsCorrect)
    (fits : C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I) :
    (quadOrderGivenGroup (H.quadData t) .uniformSecondRow).bind (H.finishOrderLevel (n := n) t) =
      H.finishOrderSelection t (H.selectorStageColumns old t 0 (fun _ => false)) := by
  let cols := fun node : SelectionInstructions => node.columnPowers
    (selectorPowersOnTape (S.groups t) (H.selectorData old t node) (H.selectorTape old t node))
  let nodes := (S.plan.instructions.levels old).selectors
  have eval := funext (H.quadOrderSelector_columns shape hPlan hInstructions hprev fits)
  change (fun j => bracketElement C.pairing .two (C.groupIndex I) (S.groups t)
    (quadValue (H.quadData t).z₁ (H.quadData t).z₂ ((H.quadData t).forms j))) =
      (fun j => ((S.plan.instructions.incoming t).flatMap cols)[j.val]?.getD 0) at eval
  simp only [InstructionList.incoming, hprev, Option.elim_some] at eval
  simp only [quadOrderGivenGroup, eval, selectorStageColumns, selectorColumnsOn, SelectionInstructions.selectorStagePowers,
    Nat.not_lt_zero, decide_false, Bool.false_eq_true, ite_false, PMF.pure_map]
  have hp : ((List.finRange nodes.length).mapM (fun j => PMF.pure (cols (nodes.get j)))) =
      PMF.pure (nodes.map cols) := by
    have hmap : (List.finRange nodes.length).map nodes.get = nodes := by
      rw [← List.ofFn_eq_map, List.ofFn_get]
    change _ = PMF.pure (nodes.map cols)
    conv_rhs => rw [← hmap, List.map_map]
    apply List.mapM_pure
  change _ = H.finishOrderSelection t (((List.finRange nodes.length).mapM
    (fun j => PMF.pure (cols (nodes.get j)))).map List.flatten)
  rw [hp, PMF.pure_map]
  simp only [OrderHonestState.finishOrderSelection, PMF.pure_bind, List.flatMap_def]
  rfl

end OrderHonestState

namespace SetupPlan

variable (S : SetupPlan C I o) (x : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
variable (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
variable (correct : S.plan.InstructionsCorrect)

private def selectorStageLaw (H : OrderHonestState S) (old t : Fin C.levels) (placed : ℕ) : BitLaw n :=
  let nodes := (S.plan.instructions.levels old).selectors
  (PMF.uniformOfFintype (S.SelectorMaskDraws old)).bind fun masks =>
    H.finishOrderSelection t (((List.finRange nodes.length).mapM fun i =>
      let node := nodes.get i
      let data := {H.selectorData old t node with masks := node.maskDraws (masks i)}
      (selectorOrderPowers node (S.groups t) data (if i.val < placed then .placed else .repaired)).map
        node.columnPowers).map List.flatten)

include hPlan correct in
private theorem selectorStage_normalized (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (fieldFit : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (placed : ℕ) (fresh : ℕ → Bool) :
    (PMF.uniformOfFintype (S.SelectorLevelDraws old)).bind (fun draws =>
      let K := S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)
      K.finishOrderSelection (n := n) t (K.selectorStageColumns old t placed fresh)) =
      selectorStageLaw S (S.honestStateOnDraws x fit setup leading rows selectors) old t placed := by
  classical
  let H := S.honestStateOnDraws x fit setup leading rows selectors
  let nodes := (S.plan.instructions.levels old).selectors
  let node := nodes.get
  let d := S.groups t
  let d' := S.nextDescription old
  let h : d' = d := S.nextDescription_eq old t hprev
  let nextWeights (i : Fin nodes.length) (g : C.pairing.Desc (C.groupIndex I)) :=
    Fin ((node i).weightCount C.pairing (C.groupIndex I)) → C.pairing.Scalar (C.groupIndex I) g
  let U := PMF.uniformOfFintype (S.SelectorShiftDraws old)
  let M := PMF.uniformOfFintype (S.SelectorMaskDraws old)
  let W := PMF.uniformOfFintype (S.SelectorWeightDraws old)
  let Power := fun (i : Fin nodes.length) => (node i).PowerArray d (F := C.pairing) (κ := C.groupIndex I)
  let read := fun (i : Fin nodes.length) (powers : Power i) => (node i).columnPowers powers
  let data := fun (i : Fin nodes.length)
      (coins : Fin (3 * (node i).triples) → C.pairing.Scalar (C.groupIndex I) (S.groups old)) =>
    {H.selectorData old t (node i) with masks := (node i).maskDraws coins}
  let output := fun (masks : S.SelectorMaskDraws old) (i : Fin nodes.length)
      (shifts : def_bits (node i).shiftWidth)
      (weights : nextWeights i d') =>
    (node i).selectorStagePowers d (data i (masks i))
      ((node i).selectorCoinsOfPacked (shifts, masks i, Eq.rec (motive := fun g _ => nextWeights i g) weights h))
      (decide (i.val < placed)) (fresh i.val)
  let process := fun (pieces : List (List (C.pairing.Carrier .two (C.groupIndex I) d))) =>
    H.finishOrderSelection (n := n) t (PMF.pure pieces.flatten)
  have step (shifts : S.SelectorShiftDraws old) (masks : S.SelectorMaskDraws old)
      (weights : S.SelectorWeightDraws old) :
      let draws : S.SelectorLevelDraws old := fun j => (shifts j, masks j, weights j)
      let K := S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)
      K.finishOrderSelection (n := n) t (K.selectorStageColumns old t placed fresh) =
        ((List.finRange nodes.length).mapM (fun i => (output masks i (shifts i) (weights i)).map (read i))).bind process := by
    let draws : S.SelectorLevelDraws old := fun j => (shifts j, masks j, weights j)
    let update := Function.update selectors old draws
    let K := S.honestStateOnDraws x fit setup leading rows update
    obtain ⟨finish, _, retained⟩ := S.selectorLevel_retape (n := n) x fit hPlan correct
      setup leading rows selectors old t hprev draws
    have atNode (i : Fin nodes.length) : K.selectorData old t (node i) = data i (masks i) := by
      have mask := S.selectorLevel_masks x fit hPlan setup leading rows update old t (fieldFit old) i
      change (K.selectorData old t (node i)).masks = (node i).maskDraws (update old i).2.1 at mask
      simp only [update, Function.update_self, draws] at mask
      unfold data
      exact (congrArg (fun m => {K.selectorData old t (node i) with masks := m}) mask).trans
        (retained (node i) ((node i).maskDraws (masks i))).symm
    have tape (i : Fin nodes.length) :
        K.selectorTape old t (node i) =
          (node i).selectorCoinsOfPacked
            (shifts i, masks i, Eq.rec (motive := fun g _ => nextWeights i g) (weights i) h) := by
      have readTape := S.selectorTapeOnDraws x fit hPlan fieldFit setup leading rows update old t hprev i
      simpa only [update, Function.update_self, draws] using readTape
    change K.finishOrderSelection t (K.selectorStageColumns old t placed fresh) = _
    rw [← finish]
    simp only [OrderHonestState.selectorStageColumns, OrderHonestState.selectorColumnsOn,
      OrderHonestState.finishOrderSelection, process, output, read, PMF.bind_map, Function.comp_def, PMF.pure_bind]
    refine congrArg (fun p => PMF.bind p _) ?_
    apply congrArg (fun f => (List.finRange nodes.length).mapM f)
    funext i
    change ((node i).selectorStagePowers d (K.selectorData old t (node i))
      (K.selectorTape old t (node i)) (decide (i.val < placed)) (fresh i.val)).map (read i) = _
    rw [tape]
    let taped := (node i).selectorCoinsOfPacked
      (shifts i, masks i, Eq.rec (motive := fun g _ => nextWeights i g) (weights i) h)
    let FixedData := { a : SelectorData C.pairing (C.groupIndex I) (node i).matchingCap
      (Fin (node i).grids) (Fin (node i).matchings) Unit // a.old = S.groups old }
    let run (a : FixedData) :=
      ((node i).selectorStagePowers d a.val
        (a.property.symm ▸ taped) (decide (i.val < placed)) (fresh i.val)).map (read i)
    let a : FixedData := ⟨K.selectorData old t (node i), rfl⟩
    let b : FixedData := ⟨data i (masks i), rfl⟩
    change run a = run b
    exact congrArg run (Subtype.ext (atNode i) : a = b)
  simp only [S.uniformSelectorLevel_split old, PMF.bind_bind, PMF.bind_map, Function.comp_def, step]
  change (U.bind fun shifts => M.bind fun masks => W.bind fun weights =>
    ((List.finRange nodes.length).mapM (fun i => (output masks i (shifts i) (weights i)).map (read i))).bind process) =
      selectorStageLaw S H old t placed
  rw [PMF.bind_comm U M]
  unfold selectorStageLaw
  apply congrArg M.bind
  funext masks
  let : Finite (C.pairing.Carrier .two (C.groupIndex I) d) := Finite.of_injective
    (C.pairing.encode .two (C.groupIndex I) d) ((C.pairing.format _).encode_injective _ _)
  have lawsU : U = PMF.pi (fun i : Fin nodes.length => PMF.uniformOfFintype (def_bits (node i).shiftWidth)) :=
    (PMF.pi_uniformOfFintype (α := fun i : Fin nodes.length => def_bits (node i).shiftWidth)).symm
  have lawsW : W = PMF.pi (fun i : Fin nodes.length =>
      PMF.uniformOfFintype (Fin ((node i).weightCount C.pairing (C.groupIndex I)) → C.pairing.Scalar (C.groupIndex I) d')) :=
    (PMF.pi_uniformOfFintype (α := fun i : Fin nodes.length =>
      Fin ((node i).weightCount C.pairing (C.groupIndex I)) → C.pairing.Scalar (C.groupIndex I) d')).symm
  have localLaw (i : Fin nodes.length) :
      (PMF.uniformOfFintype _).bind (fun shifts => (PMF.uniformOfFintype _).bind (output masks i shifts)) =
      selectorOrderPowers (node i) d (data i (masks i)) (if i.val < placed then .placed else .repaired) := by
    simpa only [decide_eq_true_eq] using
      ((node i).selectorStagePowers_average d d' (data i (masks i)) (masks i) rfl h
        (decide (i.val < placed)) (fresh i.val))
  have averaged :
      (U.bind fun shifts => W.bind fun weights =>
        (List.finRange nodes.length).mapM (fun i => (output masks i (shifts i) (weights i)).map (read i))) =
      (List.finRange nodes.length).mapM (fun i =>
        (selectorOrderPowers (node i) d (data i (masks i)) (if i.val < placed then .placed else .repaired)).map
          (read i)) := by
    rw [lawsU, lawsW, bind_mapM_finRange₂ _ _ (output masks) read]
    apply congrArg (fun f => (List.finRange nodes.length).mapM f)
    funext i
    exact congrArg (PMF.map (read i)) (localLaw i)
  have finish := congrArg (fun p => PMF.bind p process) averaged
  simpa only [PMF.bind_bind, OrderHonestState.finishOrderSelection, PMF.bind_map, Function.comp_def,
    process, PMF.pure_bind] using finish

include fit hPlan correct in
private theorem selectorStageIndependence (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (fieldFit : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (placed : ℕ) (fresh₁ fresh₂ : ℕ → Bool) :
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) fun H =>
      H.finishOrderSelection (n := n) t (H.selectorStageColumns old t placed fresh₁)) =
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) fun H =>
      H.finishOrderSelection t (H.selectorStageColumns old t placed fresh₂)) := by
  rw [S.orderState_bind_selectorLevel x fit hPlan old, S.orderState_bind_selectorLevel x fit hPlan old]
  simp only [S.selectorStage_normalized x fit hPlan correct _ _ _ _ old t hprev fieldFit]

end SetupPlan

theorem orderQuadViewGiven_toSelector (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old) :
    orderQuadViewGiven (n := n) f x hasRoot indices t .uniformSecondRow =
      orderSelectorViewGiven f x hasRoot indices t 0 .repaired := by
  unfold orderQuadViewGiven orderSelectorViewGiven orderWithHonestState
  apply PMF.bind_congr_on_support
  intro ready hs
  cases ready with
  | none => simp only [Option.elim_none]
  | some S =>
    simp only [Option.elim_some, hprev]
    have plan := orderSetupGivenIndices_publicPlan f hasRoot indices wirings hwirings S hs
    have correct : S.plan.InstructionsCorrect := by
      rw [plan]
      exact (def_instruction_list C I valid shape S.hk S.wirings).1
    have supports := orderSetupGivenIndices_groups_support f hasRoot indices wirings hwirings S hs
    have fit := (lem_group_params C.implementation C.generator C.compression C.constants I C.groupExponent
      valid.2.1 shape valid.2.2.1).2.2 _ (supports t) |>.2.2.2
    simp only [OrderHonestState.quadOrderSecondRow_stage _ old t hprev shape plan correct fit,
      OrderHonestState.selectorColumns_stage_repaired _ old t hprev]
    exact S.selectorStageIndependence x (C.seedFits I valid) plan correct old t hprev
      (fun j => C.orderFits_scalarTapeWidth I valid (supports j)) 0 _ _

theorem orderSelectorViewGiven_next (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old) (i : ℕ) :
    orderSelectorViewGiven (n := n) f x hasRoot indices t i .placed =
      orderSelectorViewGiven f x hasRoot indices t (i + 1) .repaired := by
  unfold orderSelectorViewGiven orderWithHonestState
  apply PMF.bind_congr_on_support
  intro ready hs
  cases ready with
  | none => simp only [Option.elim_none]
  | some S =>
    simp only [Option.elim_some, hprev]
    have plan := orderSetupGivenIndices_publicPlan f hasRoot indices wirings hwirings S hs
    have correct : S.plan.InstructionsCorrect := by
      rw [plan]
      exact (def_instruction_list C I valid shape S.hk S.wirings).1
    have supports := orderSetupGivenIndices_groups_support f hasRoot indices wirings hwirings S hs
    simp only [OrderHonestState.selectorColumns_stage_placed _ old t hprev,
      OrderHonestState.selectorColumns_stage_repaired _ old t hprev]
    exact S.selectorStageIndependence x (C.seedFits I valid) plan correct old t hprev
      (fun j => C.orderFits_scalarTapeWidth I valid (supports j)) (i + 1) _ _

end Obfuscation.FE1

end

