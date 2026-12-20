module

public import Obfuscation.Lib.FE1.SelectorSuffixLevel
public import Obfuscation.Lib.FE1.QuadSimulatorTape
public import Obfuscation.Defs.FE1.OrderTerminal

/-!
Checks the shared bounded suffix sampler. Its tape can be fixed before the
starting view is received, and the distance from exact sampling is the sum
of the field-slot counts of the remaining levels.
Outside Lean: cslib's `PMF.dist_bind_le`, Mathlib's PMF bind and map laws,
and Lean's list fold equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

abbrev OrderSuffixLevelTape (P : PublicPlan C I) (t : Fin C.levels) :=
  SelectorSuffixTapes C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (P.instructions.incoming t) ×
    (QuadSimulatorSlot (P.firstWidth t) (P.secondWidth t) → def_bits (C.scalarTapeWidth I))

abbrev OrderSuffixTapes (P : PublicPlan C I) : List (Fin C.levels) → Type
  | [] => Unit
  | t :: ts => OrderSuffixLevelTape P t × OrderSuffixTapes P ts

namespace SetupPlan

variable (S : SetupPlan C I o)

abbrev suffixState := Option S.plan.CompleteLevelWords

/-- Fixed independent selector and quadratic tapes for one subsequent level. -/
def orderSuffixLevelTapeLaw (t : Fin C.levels) : PMF (OrderSuffixLevelTape S.plan t) :=
  (selectorSuffixTapesLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    (S.plan.instructions.incoming t)).bind fun sel =>
      (PMF.uniformOfFintype (QuadSimulatorSlot (S.plan.firstWidth t) (S.plan.secondWidth t) →
        def_bits (C.scalarTapeWidth I))).map (Prod.mk sel)

/-- The entire independent fair-tape law, before reading the starting view. -/
def orderSuffixTapesLaw : (levels : List (Fin C.levels)) → PMF (OrderSuffixTapes S.plan levels)
  | [] => PMF.pure ()
  | t :: ts => (S.orderSuffixLevelTapeLaw t).bind fun tape => (orderSuffixTapesLaw ts).map (Prod.mk tape)

/-- Draw once for every subsequent selector output coordinate and quadratic scalar slot. -/
def orderSuffixLevelDraws (t : Fin C.levels) : ℕ :=
  selectorSuffixLevelDraws C.pairing (C.groupIndex I) (S.plan.instructions.incoming t) +
    (9 + 9 * (S.plan.firstWidth t + S.plan.secondWidth t))

/-- The exact one-level transition used by the frozen suffix. -/
def orderSuffixStep (current : S.suffixState) (t : Fin C.levels) : PMF S.suffixState :=
  match current, InstructionList.previousLevel t with
  | some words, some old =>
    let ct := (S.plan.splitCompleteLevel old (words old)).ciphertext
    (selectorLevelFromOmissions (u := S.plan.firstWidth old) (v := S.plan.secondWidth old)
      (S.groups old) (S.groups t) ct (S.plan.instructions.incoming t)).bind fun powers =>
        (quadOrderFromPowers (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t)
          (fun j => powers[j.val]?.getD 0)).map fun result =>
            Option.map (fun word => Function.update words t word) result
  | _, _ => PMF.pure none

/-- The same transition using the supplied bounded tapes. -/
def orderSuffixStepOnTape (current : S.suffixState) (t : Fin C.levels)
    (tape : OrderSuffixLevelTape S.plan t) : S.suffixState :=
  match current, InstructionList.previousLevel t with
  | some words, some old =>
    let ct := (S.plan.splitCompleteLevel old (words old)).ciphertext
    let powers := selectorSuffixLevelOnTapes (u := S.plan.firstWidth old) (v := S.plan.secondWidth old)
      (S.groups old) (S.groups t) ct (S.plan.instructions.incoming t) tape.1
    (quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t)
      (fun j => powers[j.val]?.getD 0) tape.2).map fun word => Function.update words t word
  | _, _ => none

/-- Evaluate all subsequent levels on the fixed tape. -/
def orderSuffixOnTapes : (levels : List (Fin C.levels)) → OrderSuffixTapes S.plan levels →
    S.suffixState → S.suffixState
  | [], _, current => current
  | t :: ts, tape, current => orderSuffixOnTapes ts tape.2 (S.orderSuffixStepOnTape current t tape.1)

set_option maxHeartbeats 1000000 in
/-- Replace one level by bounded draws before any randomized continuation. -/
theorem orderSuffixStep_bounded_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (groupsGood : ∀ t, S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support)
    (t : Fin C.levels) (current : S.suffixState) (finish : S.suffixState → BitLaw n) :
    dist ((S.orderSuffixStep current t).bind finish)
      ((S.orderSuffixLevelTapeLaw t).bind fun tape => finish (S.orderSuffixStepOnTape current t tape)) ≤
      (S.orderSuffixLevelDraws t : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  cases current with
  | none => simp [orderSuffixStep, orderSuffixStepOnTape, PMF.bind_const]; positivity
  | some words =>
    cases hprev : InstructionList.previousLevel t with
    | none => simp [orderSuffixStep, orderSuffixStepOnTape, hprev, PMF.bind_const]; positivity
    | some old =>
      let ct := (S.plan.splitCompleteLevel old (words old)).ciphertext
      let sel := S.plan.instructions.incoming t
      let form := S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t
      let appendWord := fun (result : Option (S.plan.CompleteLevelWord t)) =>
        finish (result.map (Function.update words t))
      let next := fun (powers : List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) =>
        (quadOrderFromPowers form (fun j => powers[j.val]?.getD 0)).bind appendWord
      let boundedSel := selectorSuffixTapesLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) sel
      let mid := boundedSel.bind fun tape => next (selectorSuffixLevelOnTapes (u := S.plan.firstWidth old)
        (S.groups old) (S.groups t) ct sel tape)
      simp only [orderSuffixStep, orderSuffixStepOnTape, hprev, orderSuffixLevelTapeLaw, PMF.bind_bind,
        PMF.bind_map, Function.comp_def]
      change dist ((selectorLevelFromOmissions (u := S.plan.firstWidth old) (S.groups old) (S.groups t) ct sel).bind next)
        (boundedSel.bind _) ≤ _
      refine (dist_triangle _ mid _).trans ?_
      simp only [orderSuffixLevelDraws, Nat.cast_add, add_mul]
      apply add_le_add
      · exact selectorSuffixLevel_bounded_dist valid shape sel (S.groups old) (S.groups t)
          (groupsGood old) (groupsGood t) ct next
      · apply bind_dist_le_const
        intro tape _
        let powers := selectorSuffixLevelOnTapes (u := S.plan.firstWidth old) (S.groups old) (S.groups t) ct sel tape
        have h := C.quadSimulatorBounded_dist I valid shape (groupsGood t) form (fun j => powers[j.val]?.getD 0)
        rw [dist_comm]
        have post := (PMF.dist_bind_le ((PMF.uniformOfFintype _).map
          (quadSimulatorBounded form (fun j => powers[j.val]?.getD 0))) _ appendWord).trans h
        simpa only [PMF.bind_map, Function.comp_def, appendWord, powers, next, Nat.cast_add, add_mul] using post

set_option maxHeartbeats 800000 in
/-- The full suffix uses one independent tape; all approximations pass through a shared readout. -/
theorem orderSuffixOnTapes_bounded_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (groupsGood : ∀ t, S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support)
    (levels : List (Fin C.levels)) (current : S.suffixState) (finish : S.suffixState → BitLaw n) :
    dist ((levels.foldlM (m := PMF) S.orderSuffixStep current).bind finish)
      ((S.orderSuffixTapesLaw levels).bind fun tape => finish (S.orderSuffixOnTapes levels tape current)) ≤
      ((levels.map S.orderSuffixLevelDraws).sum : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  induction levels generalizing current with
  | nil => simp [orderSuffixTapesLaw, orderSuffixOnTapes, List.foldlM]
  | cons t levels ih =>
    simp only [List.foldlM_cons, bind, orderSuffixTapesLaw, orderSuffixOnTapes, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    let next := fun state => (levels.foldlM (m := PMF) S.orderSuffixStep state).bind finish
    let mid := (S.orderSuffixLevelTapeLaw t).bind fun tape => next (S.orderSuffixStepOnTape current t tape)
    refine (dist_triangle _ mid _).trans (add_le_add ?_ ?_)
    · exact S.orderSuffixStep_bounded_dist valid shape groupsGood t current next
    · apply bind_dist_le_const
      intro tape _
      exact ih (S.orderSuffixStepOnTape current t tape)

/-- Exact suffix reduction to the list fold used in the bounded-sampling analysis. -/
theorem simulateOrderSuffix_eq_fold (start : ℕ) (words : S.plan.CompleteLevelWords) :
    S.plan.simulateOrderSuffix S.groups (C.rows I S.wirings) S.sharing start words =
      ((List.finRange C.levels).drop start).foldlM (m := PMF) S.orderSuffixStep (some words) := by
  unfold PublicPlan.simulateOrderSuffix
  congr 1
  funext current t
  unfold orderSuffixStep
  cases current <;> cases InstructionList.previousLevel t <;> rfl

end SetupPlan

end Obfuscation.FE1

end
