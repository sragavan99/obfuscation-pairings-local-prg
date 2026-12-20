module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderRootLaw
import Obfuscation.Lib.FE1.SelectorHybridRows
import Obfuscation.Lib.FE1.SelectorHybridRepair
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
Outside Lean: Lean's `List.take_append_drop`, `List.drop_eq_getElem_cons`,
`List.mapM_append`, Mathlib's `PMF.bind_comm` and PMF map and bind equations,
and cslib-frontier's `PMF.bind_pi_update` and `PMF.bind_congr_on_support`.
Checks that one active selector can be sampled separately from the other
selector nodes in the receiving level of lem:order. It factors the native
view through the ordinary receiving description and the one-node laws.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

private theorem mapMSampleAt {α β : Type} (xs : List α) (i : Fin xs.length) (sample : α → PMF β) :
    (xs.mapM sample) = (sample (xs.get i)).bind (fun active =>
      ((xs.take i.val).mapM sample).bind fun before =>
        ((xs.drop (i.val + 1)).mapM sample).map fun after => before ++ active :: after) := by
  conv_lhs => rw [← List.take_append_drop i.val xs, List.drop_eq_getElem_cons i.isLt, List.mapM_append, List.mapM_cons]
  simp only [bind, pure, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm ((xs.take i.val).mapM sample) (sample (xs.get i))
    (fun before active => ((xs.drop (i.val + 1)).mapM sample).map (fun after => before ++ active :: after))


private theorem mapM_eq_of_mem {α β : Type} (xs : List α) (f g : α → PMF β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o n : ℕ} {S : SetupPlan C I o}

private def incomingColumnLaw (H : OrderHonestState S) (old t : Fin C.levels)
    (active : ℕ) (phase : SelectorOrderPhase) (i : Fin (S.plan.instructions.incoming t).length) :
    PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) :=
  let node := (S.plan.instructions.incoming t).get i
  let data := H.selectorData old t node
  let powers := if i.val < active then selectorOrderPowers node (S.groups t) data .placed
    else if i.val = active then selectorOrderPowers node (S.groups t) data phase
    else PMF.pure (selectorPowersOnTape (S.groups t) data (H.selectorTape old t node))
  powers.map node.columnPowers

abbrev IncomingNode (S : SetupPlan C I o) (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) :=
  (S.plan.instructions.incoming t).get i

/-- Collect all selector columns with the active node's already sampled. -/
def selectorColumnsFrom (H : OrderHonestState S) (old t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length)
    (powers : (IncomingNode S t i).PowerArray (S.groups t)) :
    PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) :=
  let nums := List.finRange (S.plan.instructions.incoming t).length
  let sample := H.incomingColumnLaw old t i.val .repaired
  (((nums.take i.val).mapM sample).bind fun before =>
    ((nums.drop (i.val + 1)).mapM sample).map fun after =>
      before ++ (IncomingNode S t i).columnPowers powers :: after).map List.flatten

theorem selectorColumns_sampleAt (H : OrderHonestState S) (old t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) (phase : SelectorOrderPhase) :
    H.selectorColumns old t i.val phase =
      (selectorOrderPowers (IncomingNode S t i) (S.groups t)
        (H.selectorData old t (IncomingNode S t i)) phase).bind (H.selectorColumnsFrom old t i) := by
  let nums := List.finRange (S.plan.instructions.incoming t).length
  let j : Fin nums.length := Fin.cast List.length_finRange.symm i
  let phaseLaw := H.incomingColumnLaw old t i.val phase
  let commonLaw := H.incomingColumnLaw old t i.val .repaired
  have lookup : nums.get j = i := by
    rw [List.get_finRange]
    exact Fin.ext rfl
  have off (k : Fin (S.plan.instructions.incoming t).length) (hne : k.val ≠ i.val) :
      phaseLaw k = commonLaw k := by
    simp only [phaseLaw, commonLaw, incomingColumnLaw, hne, ite_false]
  have before : (nums.take i.val).mapM phaseLaw = (nums.take i.val).mapM commonLaw := by
    apply mapM_eq_of_mem
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hk
    have bounds : l < i.val ∧ l < nums.length := by
      simpa only [List.length_take, Nat.lt_min] using hl
    rw [List.getElem_take, List.getElem_finRange]
    exact off ⟨l, by simpa only [nums, List.length_finRange] using bounds.2⟩ (Nat.ne_of_lt bounds.1)
  have after : (nums.drop (i.val + 1)).mapM phaseLaw = (nums.drop (i.val + 1)).mapM commonLaw := by
    apply mapM_eq_of_mem
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hk
    rw [List.getElem_drop, List.getElem_finRange]
    exact off _ (by change i.val + 1 + l ≠ i.val; omega)
  change (nums.mapM phaseLaw).map List.flatten = _
  rw [mapMSampleAt nums j phaseLaw, lookup]
  simp only [j, Fin.val_cast, before, after, phaseLaw, incomingColumnLaw, Nat.lt_irrefl,
    ite_false, ite_true, PMF.map_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext powers
  simp only [selectorColumnsFrom, PMF.map_bind, nums, commonLaw]

end OrderHonestState


variable {C : Configuration} {I : Instance} {o n : ℕ}

private abbrev SelectorContinuation (C : Configuration) (I : Instance) (node : SelectionInstructions) (n : ℕ) :=
  (d : C.pairing.Desc (C.groupIndex I)) → node.PowerArray d → BitLaw n

private abbrev OrderSelectorInput (C : Configuration) (I : Instance) (node : SelectionInstructions) (n : ℕ) :=
  SelectorData C.pairing (C.groupIndex I) node.matchingCap (Fin node.grids) (Fin node.matchings)
    (SelectorContinuation C I node n)

private def emptySelectorInput (C : Configuration) (I : Instance) (node : SelectionInstructions)
    (d : C.pairing.Desc (C.groupIndex I)) : OrderSelectorInput C I node n :=
  { old := d
    earlier := fun _ _ => PMF.pure (fun _ => false)
    sum := fun _ => ⟨0, pow_pos (Nat.two_pow_pos _) _⟩
    base := fun _ => ⟨0, fun _ => 0⟩
    row := fun _ => 0
    masks := fun _ => ⟨0, fun _ => 0⟩ }

private def packSelectorInput {P : PublicPlan C I} {S : SetupPlan C I o}
    (H : OrderHonestState S) (old t : Fin C.levels) (i : Fin (P.instructions.incoming t).length)
    (d : C.pairing.Desc (C.groupIndex I)) (hP : S.plan = P) (_hD : S.groups t = d) :
    OrderSelectorInput C I ((P.instructions.incoming t).get i) n := by
  classical
  subst P d
  let node := (S.plan.instructions.incoming t).get i
  let data := H.selectorData old t node
  let finish : SelectorContinuation C I node n := fun description powers =>
    if h : description = S.groups t then
      H.finishOrderSelection t (H.selectorColumnsFrom old t i (h ▸ powers))
    else PMF.pure (fun _ => false)
  exact {data with earlier := finish}

private theorem packSelectorInput_apply {P : PublicPlan C I} {S : SetupPlan C I o}
    (H : OrderHonestState S) (old t : Fin C.levels) (i : Fin (P.instructions.incoming t).length)
    (d : C.pairing.Desc (C.groupIndex I)) (hP : S.plan = P) (hD : S.groups t = d)
    (phase : SelectorOrderPhase) :
    let node := (P.instructions.incoming t).get i
    let data := packSelectorInput (n := n) H old t i d hP hD
    (selectorOrderPowers node d data phase).bind (data.earlier d) =
      H.finishOrderSelection t (H.selectorColumns old t i.val phase) := by
  subst P d
  rw [H.selectorColumns_sampleAt old t i phase]
  let node := (S.plan.instructions.incoming t).get i
  let data := H.selectorData old t node
  have law : selectorOrderPowers node (S.groups t) (packSelectorInput (n := n) H old t i (S.groups t) rfl rfl) phase =
      selectorOrderPowers node (S.groups t) data phase := by
    cases phase <;> rfl
  dsimp only
  rw [law]
  simp only [packSelectorInput]
  unfold OrderHonestState.finishOrderSelection
  rw [PMF.bind_bind]
  simp only [dite_true]
  rfl

private def orderSelectorInputAt (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels) (wirings : C.CompiledWirings I)
    (old t : Fin C.levels)
    (i : Fin ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).length)
    (d : C.pairing.Desc (C.groupIndex I)) (groups : C.LevelDescriptions I) :
    PMF (OrderSelectorInput C I (((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).get i) n) := by
  classical
  let node := ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).get i
  exact if hdesc : groups t = d then
    match hS : prepareSetupFromPublic C I o f hasRoot wirings groups with
    | none => PMF.pure (emptySelectorInput C I node d)
    | some S =>
      let h := prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS
      (S.orderState x true).map fun ready => ready.elim (emptySelectorInput C I node d)
        (fun H => packSelectorInput H old t i d h.1 ((congrFun h.2 t).trans hdesc))
  else PMF.pure (emptySelectorInput C I node d)

private theorem orderSelectorInputAt_apply (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels) (wirings : C.CompiledWirings I)
    (old t : Fin C.levels)
    (i : Fin ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).length)
    (groups : C.LevelDescriptions I) (phase : SelectorOrderPhase) :
    let node := ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).get i
    ((orderSelectorInputAt (n := n) f x hasRoot wirings old t i (groups t) groups).bind fun input =>
      (selectorOrderPowers node (groups t) input phase).bind (input.earlier (groups t))) =
    (prepareSetupFromPublic C I o f hasRoot wirings groups).elim (PMF.pure (fun _ => false)) fun S =>
      (S.orderState x true).bind fun ready =>
        ready.elim (PMF.pure fun _ => false) fun H =>
          H.finishOrderSelection t (H.selectorColumns old t i.val phase) := by
  classical
  dsimp only
  unfold orderSelectorInputAt
  rw [dite_eq_left (rfl : groups t = groups t)]
  split
  · rename_i hS
    simp [emptySelectorInput, hS]
  · rename_i S hS
    simp only [PMF.bind_map, Function.comp_def, hS, Option.elim_some]
    congr 1
    funext ready
    cases ready with
    | none => simp [emptySelectorInput]
    | some H =>
      exact packSelectorInput_apply H old t i (groups t)
        (prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS).1
        ((congrFun (prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS).2 t).trans rfl) phase


private theorem packSelectorInput_sum_bound {P : PublicPlan C I} {S : SetupPlan C I o}
    (H : OrderHonestState S) (old t : Fin C.levels) (i : Fin (P.instructions.incoming t).length)
    (d : C.pairing.Desc (C.groupIndex I)) (hP : S.plan = P) (hD : S.groups t = d)
    (hbound : ∀ node ∈ S.plan.instructions.incoming t, ∀ p, ((H.selectorData old t node).sum p).val ≤ node.matchingCap)
    (pair : ((P.instructions.incoming t).get i).Omission) :
    ((packSelectorInput (n := n) H old t i d hP hD).sum pair).val ≤
      ((P.instructions.incoming t).get i).matchingCap := by
  subst P d
  exact hbound _ (List.get_mem _ _) pair

private theorem selectorRowsView_all {F : def_pairing} {κ n : ℕ} {node : SelectionInstructions}
    {A : Type}
    (aux : F.Desc κ → PMF (SelectorData F κ node.matchingCap (Fin node.grids) (Fin node.matchings) A))
    (run : SelectorProcessor F κ node.matchingCap n (Fin node.grids) (Fin node.matchings) A)
    (fits : ∀ d ∈ (F.setup κ).support, node.digitBase ^ 2 < F.order κ d) :
    selectorRowsView aux run (selectorComparisonCount (SelectorPayloadLength F κ) node.grids node.digitBase) =
      selectorSimulatedView aux run := by
  unfold selectorRowsView selectorSimulatedView
  apply PMF.bind_congr_on_support
  intro d hd
  unfold selectorGivenGroup
  apply congrArg (aux d).bind
  funext data
  have powers := selectorRowsPowers_all d data (fits d hd)
  rw [Fintype.card_fin] at powers
  exact congrArg (fun law => law.bind (run d data)) powers

theorem orderSelectorViewGiven_links (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (i : Fin ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).length)
    (digitsFit : ∀ d ∈ (C.pairing.setup (C.groupIndex I)).support,
      (((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).get i).digitBase ^ 2 <
        C.pairing.order (C.groupIndex I) d)
    (sumBound : ∀ (S : SetupPlan C I o), S.plan = publicPlan C I (C.rows I wirings) hasRoot → S.wirings = wirings →
      ∀ (H : OrderHonestState S) node, node ∈ S.plan.instructions.incoming t →
      ∀ pair, ((H.selectorData old t node).sum pair).val ≤ node.matchingCap) :
    SelectorOrderLinks C.pairing (C.groupIndex I)
      (((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).get i)
      (orderSelectorViewGiven (n := n) f x hasRoot indices t i.val) := by
  classical
  let P := publicPlan C I (C.rows I wirings) hasRoot
  let node := (P.instructions.incoming t).get i
  let D := C.pairing.Desc (C.groupIndex I)
  let μ := C.pairing.setup (C.groupIndex I)
  let : Finite D := Finite.of_injective (C.pairing.encodeDesc _) (C.pairing.format _).encodeDesc_injective
  let inputAt := orderSelectorInputAt (n := n) f x hasRoot wirings old t i
  let aux := fun d => (PMF.pi (Function.update (fun _ : Fin C.levels => μ) t (PMF.pure d))).bind (inputAt d)
  let run := fun d (data : OrderSelectorInput C I node n) => data.earlier d
  let view := orderSelectorViewGiven (n := n) f x hasRoot indices t i.val
  have factor (phase : SelectorOrderPhase) : view phase = μ.bind (fun d => (aux d).bind fun data =>
      (selectorOrderPowers node d data phase).bind (run d data)) := by
    unfold aux run
    simp only [PMF.bind_bind]
    rw [PMF.bind_pi_update (fun _ : Fin C.levels => μ) t (fun d groups =>
      (inputAt d groups).bind (fun data => (selectorOrderPowers node d data phase).bind (data.earlier d)))]
    unfold view orderSelectorViewGiven orderWithHonestState orderSetupGivenIndices
      orderDescriptionLaw independentLevelGroups
    simp only [PMF.bind_map, Function.comp_def, hwirings, Option.bind_some, hprev]
    congr 1
    funext groups
    exact (orderSelectorInputAt_apply f x hasRoot wirings old t i groups phase).symm
  have hAux : ∀ d ∈ μ.support, ∀ data ∈ (aux d).support, ∀ pair, (data.sum pair).val ≤ node.matchingCap := by
    intro d _ data hd pair
    rcases (PMF.mem_support_bind_iff _ _ _).mp hd with ⟨groups, _, hdata⟩
    unfold inputAt orderSelectorInputAt at hdata
    dsimp only at hdata
    by_cases hdesc : groups t = d
    · rw [dite_eq_left hdesc] at hdata
      split at hdata
      · have eq := (PMF.mem_support_pure_iff _ _).mp hdata
        subst data
        exact Nat.zero_le _
      · rename_i S hS
        obtain ⟨ready, _, hready⟩ := (PMF.mem_support_map_iff _ _ _).mp hdata
        cases ready with
        | none =>
          subst data
          exact Nat.zero_le _
        | some H =>
          subst data
          have shape := prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS
          exact packSelectorInput_sum_bound H old t i d shape.1 ((congrFun shape.2 t).trans hdesc)
            (sumBound S shape.1 (prepareSetupFromPublic_wirings f hasRoot wirings groups S hS) H) pair
    · rw [dite_eq_right hdesc] at hdata
      have eq := (PMF.mem_support_pure_iff _ _).mp hdata
      subst data
      exact Nat.zero_le _
  have repaired : view .repaired = selectorRepairedView aux run := factor .repaired
  have placed : view .placed = selectorSimulatedView aux run := factor .placed
  have rows (count : ℕ) : view (.rows count) = selectorRowsView aux run count := factor (.rows count)
  refine ⟨⟨_, aux, run, hAux, repaired, rows, placed⟩, ?_, ?_, ?_⟩
  · dsimp only [view] at repaired rows
    rw [repaired, rows]
    simpa only [Fintype.card_fin] using selectorRepair_average aux run
  · intro j
    dsimp only [view] at rows
    rw [rows, rows]
    have eq : Fintype.card (Fin node.grids) = node.grids := Fintype.card_fin _
    let k : Fin (selectorComparisonCount (SelectorPayloadLength C.pairing (C.groupIndex I))
      (Fintype.card (Fin node.grids)) node.digitBase) :=
        Fin.cast (congrArg (fun g => selectorComparisonCount (SelectorPayloadLength C.pairing (C.groupIndex I))
          g node.digitBase) eq.symm) j
    simpa only [Fintype.card_fin, k, Fin.val_cast] using selectorRowsView_comparison aux run k
  · dsimp only [view] at rows placed
    rw [rows, placed]
    exact selectorRowsView_all (node := node) aux run digitsFit

end Obfuscation.FE1

end
