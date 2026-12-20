module

public import Obfuscation.Lib.FE1.OrderSelectorRetape
public import Obfuscation.Lib.FE1.OrderReshareCoordinates
import Obfuscation.Lib.FE1.OrderTapePacking
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Proofs.def_instruction_list
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
Outside Lean: cslib-frontier's `PMF.bind_congr_on_support` and
`PMF.pi_uniformOfFintype`, and Mathlib's PMF bind and map equations.
Checks that all omission-replacement prefixes have the same law
in lem:order, with the native selector masks averaged.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)
variable (x : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
variable (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
variable (correct : S.plan.InstructionsCorrect)

private def reshareLaw (H : OrderHonestState S) (old t : Fin C.levels) : BitLaw n :=
  H.finishOrderSelection t
    (selectorLevelFromOmissions (u := S.plan.firstWidth old) (S.groups old) (S.groups t)
      (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext (S.plan.instructions.levels old).selectors)

include hPlan correct in
private theorem reshareState_normalized
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (fieldFit : C.pairing.order (C.groupIndex I) (S.groups old) ≤ 2 ^ C.scalarTapeWidth I)
    (shared : ℕ) :
    (PMF.uniformOfFintype (S.SelectorLevelDraws old)).bind (fun draws =>
      let K := S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)
      K.finishOrderSelection (n := n) t (K.resharedColumns old t shared)) =
      reshareLaw S (S.honestStateOnDraws x fit setup leading rows selectors) old t := by
  classical
  let H := S.honestStateOnDraws x fit setup leading rows selectors
  let nodes := (S.plan.instructions.levels old).selectors
  let node := nodes.get
  let ct := (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext
  let omitted := fun i => (node i).encodedOmissions (u := S.plan.firstWidth old) (S.groups old) ct
  let remaining := fun (i : Fin nodes.length) => shared - ((nodes.take i.val).map SelectionInstructions.triples).sum
  let Scalar := C.pairing.Scalar (C.groupIndex I) (S.groups old)
  let Power := fun i => (node i).PowerArray (S.groups t) (F := C.pairing) (κ := C.groupIndex I)
  let read := fun (i : Fin nodes.length) (powers : Power i) => (node i).columnPowers powers
  let drawMask := fun i => PMF.uniformOfFintype (Fin (3 * (node i).triples) → Scalar)
  let output := fun (i : Fin nodes.length) (masks : Fin (3 * (node i).triples) → Scalar) =>
    let data := H.selectorData old t (node i)
    selectorResharedPowers (node i) (S.groups old) (S.groups t) (remaining i)
      ({data with masks := (node i).maskDraws masks}).correctPayloads (omitted i)
  let place := fun i => selectorResharedPowers (node i) (S.groups old) (S.groups t) (node i).triples
    (fun _ _ => false) (omitted i)
  let process := fun (pieces : List (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t)))) =>
    H.finishOrderSelection (n := n) t (PMF.pure pieces.flatten)
  have hincoming : S.plan.instructions.incoming t = nodes := by
    simp only [InstructionList.incoming, hprev, Option.elim_some, nodes]
  have draw (draws : S.SelectorLevelDraws old) :
      let K := S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)
      K.finishOrderSelection (n := n) t (K.resharedColumns old t shared) =
        ((List.finRange nodes.length).mapM (fun i => (output i (draws i).2.1).map (read i))).bind process := by
    let K := S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)
    obtain ⟨finish, complete, data⟩ := S.selectorLevel_retape (n := n) x fit hPlan correct
      setup leading rows selectors old t hprev draws
    change H.finishOrderSelection t = K.finishOrderSelection t at finish
    change H.completeLevel old = K.completeLevel old at complete
    change K.finishOrderSelection t (K.resharedColumns old t shared) = _
    rw [← finish]
    let columns (ns : List SelectionInstructions) := ((List.finRange ns.length).mapM fun i =>
      let node := ns.get i
      let passed := ((ns.take i.val).map SelectionInstructions.triples).sum
      (selectorResharedPowers node (S.groups old) (S.groups t) (shared - passed)
        (K.selectorData old t node).correctPayloads
        (node.encodedOmissions (u := S.plan.firstWidth old) (S.groups old) ct)).map node.columnPowers).map List.flatten
    have columnsEq : K.resharedColumns old t shared = columns (S.plan.instructions.incoming t) := by
      unfold OrderHonestState.resharedColumns
      simp only [columns, ct, complete]
    rw [columnsEq, hincoming]
    have perNode (i : Fin nodes.length) :
        K.selectorData old t (node i) = {H.selectorData old t (node i) with masks := (node i).maskDraws (draws i).2.1} := by
      have masks := S.selectorLevel_masks x fit hPlan setup leading rows
        (Function.update selectors old draws) old t fieldFit i
      change (K.selectorData old t (node i)).masks =
        (node i).maskDraws ((Function.update selectors old draws) old i).2.1 at masks
      rw [Function.update_self] at masks
      have unchanged : {K.selectorData old t (node i) with masks := (node i).maskDraws (draws i).2.1} =
          K.selectorData old t (node i) := by
        exact congrArg (fun m => {K.selectorData old t (node i) with masks := m}) masks.symm
      exact unchanged.symm.trans (data (node i) ((node i).maskDraws (draws i).2.1)).symm
    simp only [columns, output, remaining, omitted, read, process, OrderHonestState.finishOrderSelection,
      PMF.bind_map, Function.comp_def, PMF.pure_bind]
    refine congrArg (fun p => PMF.bind p _) ?_
    apply congrArg (fun f => (List.finRange nodes.length).mapM f)
    funext i
    change (selectorResharedPowers (node i) (S.groups old) (S.groups t) (remaining i)
      (K.selectorData old t (node i)).correctPayloads (omitted i)).map (read i) = _
    rw [congrArg SelectorData.correctPayloads (perNode i)]
  simp only [draw, S.uniformSelectorLevel_split old, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, PMF.bind_const]
  change ((PMF.uniformOfFintype (S.SelectorMaskDraws old)).bind fun masks =>
    ((List.finRange nodes.length).mapM (fun i => (output i (masks i)).map (read i))).bind process) = _
  rw [← PMF.bind_bind]
  let : Finite (C.pairing.Carrier .two (C.groupIndex I) (S.groups t)) := Finite.of_injective
    (C.pairing.encode .two (C.groupIndex I) (S.groups t))
    ((C.pairing.format _).encode_injective _ _)
  have law : PMF.uniformOfFintype (S.SelectorMaskDraws old) = PMF.pi drawMask :=
    (PMF.pi_uniformOfFintype (α := fun i => Fin (3 * (node i).triples) → Scalar)).symm
  rw [law, bind_mapM_finRange drawMask output read]
  have out (i : Fin nodes.length) : (drawMask i).bind (output i) = place i := by
    let data := H.selectorData old t (node i)
    let localRun : ((node i).Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old)) → PMF (Power i) :=
      fun masks => selectorResharedPowers (node i) (S.groups old) (S.groups t) (remaining i)
        ({data with masks := masks}).correctPayloads (omitted i)
    change (drawMask i).bind (localRun ∘ (node i).maskDraws) = _
    rw [← PMF.bind_map, (node i).uniformMaskDraws]
    rw [H.selectorResharedPowers_const old t hPlan correct (node i) (List.get_mem nodes i) (remaining i)]
    unfold place selectorResharedPowers
    have each (p : (node i).Omission) : (node i).omissionOrdinal p < (node i).triples := by
      have bound := (finProdFinEquiv p).isLt
      simpa only [SelectionInstructions.omissionOrdinal, SelectionInstructions.triples, finProdFinEquiv_apply_val,
        Nat.add_comm, Nat.mul_comm] using bound
    simp only [each, ↓reduceIte]
    rfl
  simp only [out, reshareLaw, selectorLevelFromOmissions, OrderHonestState.finishOrderSelection, process,
    PMF.bind_map, Function.comp_def, PMF.pure_bind]
  have allNodes : (List.finRange nodes.length).map nodes.get = nodes := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs => rw [show (S.plan.instructions.levels old).selectors = _ from allNodes.symm, List.mapM_map]
  rfl

include fit hPlan correct in
theorem reshareState_independent (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (fieldFit : C.pairing.order (C.groupIndex I) (S.groups old) ≤ 2 ^ C.scalarTapeWidth I)
    (a b : ℕ) :
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) fun H =>
      H.finishOrderSelection (n := n) t (H.resharedColumns old t a)) =
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) fun H =>
      H.finishOrderSelection t (H.resharedColumns old t b)) := by
  rw [S.orderState_bind_selectorLevel x fit hPlan old, S.orderState_bind_selectorLevel x fit hPlan old]
  simp only [reshareState_normalized S x fit hPlan correct _ _ _ _ old t hprev fieldFit]

end SetupPlan

theorem orderReshareViewGiven_independent (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old) (a b : ℕ) :
    orderReshareViewGiven (n := n) f x hasRoot indices t a =
      orderReshareViewGiven f x hasRoot indices t b := by
  unfold orderReshareViewGiven orderWithHonestState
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
    exact S.reshareState_independent x (C.seedFits I valid) plan correct old t hprev
      (C.orderFits_scalarTapeWidth I valid (orderSetupGivenIndices_groups_support f hasRoot indices wirings hwirings S hs old))
      a b

end Obfuscation.FE1

end

