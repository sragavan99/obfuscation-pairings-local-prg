module

public import Obfuscation.Lib.FE1.SelectiveSelectorCharges
public import Obfuscation.Defs.FE1.OrderLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `Game.advantage_triangle`, Mathlib's
`Fin.sum_univ_eq_sum_range`, `Finset.sum_range_succ`, `Finset.sum_add_distrib`,
and `Finset.sum_le_sum_of_subset_of_nonneg`.

Checks the deepest-first hybrid accounting of lem:fe-selective from the
native draw change through the terminal law. The computation charges for
the comparison links are premises supplied by the size-bounded reductions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto Theorem
open scoped NNReal

variable {C : Configuration} {I : Instance} {o n : ℕ}

abbrev orderNodes (P : PublicPlan C I) (t : Fin C.levels) :=
  (P.instructions.levels t).selectors

abbrev orderNodeComparisons (P : PublicPlan C I) (t : Fin C.levels) : ℕ :=
  ((orderNodes P t).map (fun node => node.rowComparisonCount C.pairing (C.groupIndex I))).sum

private abbrev orderNodeDraws (P : PublicPlan C I) (t : Fin C.levels) : ℕ :=
  ((orderNodes P t).map (fun node => node.nativeFieldDrawCount C.pairing (C.groupIndex I))).sum

/-- The quadratic and selector comparisons before the share switch and garbling. -/
def PublicPlan.orderPairingComparisons (P : PublicPlan C I) : ℕ :=
  3 * C.levels + ∑ t : Fin C.levels, orderNodeComparisons P t

private theorem sum_flatMap {α : Type} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem PublicPlan.pairingComparisons_eq (P : PublicPlan C I) (hasRoot : 0 < C.levels) :
    (C.securityCounts I hasRoot).pairingComparisons P.toFECounts = P.orderPairingComparisons +
      (C.securityCounts I hasRoot).tracks * (C.securityCounts I hasRoot).matrixWidth ^ 2 := by
  unfold SecurityCounts.pairingComparisons PublicPlan.orderPairingComparisons
  congr 2
  unfold PublicPlan.toFECounts LengthChoice.toFECounts
  simp only [List.map_map, List.map_flatMap, InstructionList.lengthChoice, SelectionInstructions.lengthCounts,
    SelectionInstructions.counts, sum_flatMap]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- The per-link charges after circuit sizes and bounded draws have been verified. -/
structure PublicPlan.OrderComparisonBounds (P : PublicPlan C I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (D : def_circuit n 1) (comparisonError rankError : ℝ≥0) : Prop where
  stack : ∀ t, def_adv D
    (orderQuadViewGiven f x hasRoot indices t .honest)
    (orderQuadViewGiven f x hasRoot indices t .uniformStack) ≤ comparisonError
  first : ∀ t, def_adv D
    (orderQuadViewGiven f x hasRoot indices t .abortSingular)
    (orderQuadViewGiven f x hasRoot indices t .uniformFirstRow) ≤ comparisonError + rankError
  second : ∀ t, def_adv D
    (orderQuadViewGiven f x hasRoot indices t .uniformFirstRow)
    (orderQuadViewGiven f x hasRoot indices t .uniformSecondRow) ≤ comparisonError + rankError
  selectorRows : ∀ (t old : Fin C.levels), InstructionList.previousLevel t = some old →
    ∀ (i : Fin (P.instructions.incoming t).length) (j : ℕ),
      j < ((P.instructions.incoming t).get i).rowComparisonCount C.pairing (C.groupIndex I) →
        def_adv D (orderSelectorViewGiven f x hasRoot indices t i.val (.rows j))
          (orderSelectorViewGiven f x hasRoot indices t i.val (.rows (j + 1))) ≤ comparisonError + rankError

private theorem quadOrderAdv_le (valid : C.Valid) (shape : C.ValidInstance I) (D : def_circuit n 1)
    {u v Q : ℕ} (view : QuadOrderPhase → BitLaw n) (comparisonError : ℝ≥0)
    (links : QuadOrderLinks C.pairing (C.groupIndex I) u v Q view)
    (step₀ : def_adv D (view .honest) (view .uniformStack) ≤ comparisonError)
    (step₁ : def_adv D (view .abortSingular) (view .uniformFirstRow) ≤
      comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I))
    (step₂ : def_adv D (view .uniformFirstRow) (view .uniformSecondRow) ≤
      comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I)) :
    def_adv D (view .honest) (view .uniformSecondRow) ≤
      3 * (comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I)) := by
  let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
  have abort : def_adv D (view .uniformStack) (view .abortSingular) ≤ δ := by
    apply testAdvantage_le_of_dist D
    refine links.abort.trans ((C.groupAverage_inverse_order_le_fieldErrorUnit I valid shape).trans ?_)
    change (δ : ℝ) / 2 ≤ (δ : ℝ)
    linarith [NNReal.coe_nonneg δ]
  have first := (Game.advantage_triangle _ (testGame D (view .uniformStack)) _).trans (add_le_add step₀ abort)
  have next := (Game.advantage_triangle _ (testGame D (view .abortSingular)) _).trans (add_le_add first step₁)
  refine ((Game.advantage_triangle _ (testGame D (view .uniformFirstRow)) _).trans (add_le_add next step₂)).trans_eq ?_
  change comparisonError + δ + (comparisonError + δ) + (comparisonError + δ) = 3 * (comparisonError + δ)
  ring

private theorem eq_chain {α : Type} (laws : ℕ → α) (length : ℕ)
    (steps : ∀ j : Fin length, laws j.val = laws (j.val + 1)) : laws 0 = laws length := by
  induction length with
  | zero => rfl
  | succ n ih => exact (ih fun j => steps j.castSucc).trans (steps (Fin.last n))

private theorem previousLevel_step (j : ℕ) (h : j + 1 < C.levels) :
    InstructionList.previousLevel (⟨j + 1, h⟩ : Fin C.levels) = some ⟨j, by omega⟩ := by
  unfold InstructionList.previousLevel
  simp only [Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]

/-- The native endpoint and the selector repairs each use one field-operation budget. -/
theorem PublicPlan.orderChain_adv_le (P : PublicPlan C I) (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (D : def_circuit n 1) (comparisonError : ℝ≥0)
    (hchoice : P.toFECounts ∈ (C.securityCounts I hasRoot).choices)
    (chain : P.OrderChain f x hasRoot indices n)
    (reductions : P.OrderComparisonBounds f x hasRoot indices D comparisonError
      (SecurityCounts.fieldErrorUnit (C.groupW I))) :
    def_adv D (orderBoundedViewGiven f x hasRoot indices) (orderTerminalViewGiven f x hasRoot indices) ≤
      (P.orderPairingComparisons : ℝ≥0) * (comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I)) +
      2 * ((C.securityCounts I hasRoot).fieldOperationBound : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
  let rowCost := comparisonError + δ
  let quadCost := 3 * rowCost
  let budget (j : ℕ) := if hj : j < C.levels then
    (orderNodeComparisons P ⟨j, hj⟩ : ℝ≥0) * rowCost + (orderNodeDraws P ⟨j, hj⟩ : ℝ≥0) * δ else 0
  let fieldBound := (C.securityCounts I hasRoot).fieldOperationBound
  let quad := orderQuadViewGiven (n := n) f x hasRoot indices
  let sel := orderSelectorViewGiven (n := n) f x hasRoot indices
  let reshare := orderReshareViewGiven (n := n) f x hasRoot indices
  let terminal := orderTerminalViewGiven (n := n) f x hasRoot indices
  let bottom := orderBoundedViewGiven (n := n) f x hasRoot indices
  obtain ⟨hreal, hstart, hquad, hselect, hterminal⟩ := chain
  have quadStep (t : Fin C.levels) : def_adv D (quad t .honest) (quad t .uniformSecondRow) ≤ quadCost :=
    quadOrderAdv_le valid shape D (quad t) comparisonError (hquad t)
      (reductions.stack t) (reductions.first t) (reductions.second t)
  have selectorStep (t old : Fin C.levels) (hprev : InstructionList.previousLevel t = some old) :
      def_adv D (quad t .uniformSecondRow) (quad old .honest) ≤
        (orderNodeComparisons P old : ℝ≥0) * rowCost + (orderNodeDraws P old : ℝ≥0) * δ := by
    obtain ⟨hentry, hnodes, hreshare, hshared, hnext⟩ := hselect t old hprev
    let nodes := P.instructions.incoming t
    let omissions := (nodes.map SelectionInstructions.triples).sum
    have shared : reshare t 0 = reshare t omissions := eq_chain (reshare t) omissions hshared
    have beyond : sel t nodes.length .repaired = quad old .honest :=
      hreshare.trans (shared.trans hnext)
    have hblock := selectorOrderBlockAdv_le C I valid shape D nodes (sel t) rowCost hnodes
      (reductions.selectorRows t old hprev)
    have hincoming : nodes = orderNodes P old := by
      simp only [nodes, InstructionList.incoming, hprev, Option.elim_some]
    have bound := (congrArg₂ (def_adv D) hentry beyond.symm).trans_le hblock
    simpa only [hincoming, orderNodeComparisons, orderNodeDraws, Nat.cast_list_sum, List.map_map,
      Function.comp_def, δ] using bound
  have descend (j : ℕ) (hj : j < C.levels) : def_adv D (quad ⟨j, hj⟩ .honest) terminal ≤
      ((j + 1 : ℕ) : ℝ≥0) * quadCost + ∑ u ∈ Finset.range j, budget u := by
    induction j with
    | zero =>
      change quad ⟨0, hasRoot⟩ .uniformSecondRow = terminal at hterminal
      rw [← hterminal]
      simpa only [Nat.zero_add, Nat.cast_one, one_mul, Finset.range_zero, Finset.sum_empty, add_zero] using
        quadStep (⟨0, hasRoot⟩ : Fin C.levels)
    | succ j ih =>
      have hj' : j < C.levels := by omega
      have first := quadStep ⟨j + 1, hj⟩
      have second := selectorStep ⟨j + 1, hj⟩ ⟨j, hj'⟩ (previousLevel_step j hj)
      have step := (Game.advantage_triangle _ (testGame D (quad ⟨j + 1, hj⟩ .uniformSecondRow)) _).trans
        (add_le_add first second)
      refine ((Game.advantage_triangle _ (testGame D (quad ⟨j, hj'⟩ .honest)) _).trans
        (add_le_add step (ih hj'))).trans_eq ?_
      rw [Finset.sum_range_succ]
      simp only [budget, dite_eq_left hj', Nat.cast_add, Nat.cast_one]
      ring
  have hdeep : C.levels - 1 < C.levels := Nat.sub_lt hasRoot (by decide)
  have fieldBound_ge := P.orderFieldDrawCount_le_fieldOperationBound (C.securityCounts I hasRoot) hchoice
  have realStep : def_adv D bottom (orderExactViewGiven f x hasRoot indices) ≤ (fieldBound : ℝ≥0) * δ := by
    apply testAdvantage_le_of_dist D
    refine hreal.trans ?_
    rw [div_eq_mul_inv, ← SecurityCounts.coe_fieldErrorUnit, NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fieldBound_ge) (NNReal.coe_nonneg _)
  have moved := descend (C.levels - 1) hdeep
  change orderExactViewGiven f x hasRoot indices = quad ⟨C.levels - 1, hdeep⟩ .honest at hstart
  rw [← hstart, Nat.sub_add_cancel (by omega : 1 ≤ C.levels)] at moved
  have extend : (∑ u ∈ Finset.range (C.levels - 1), budget u) ≤ ∑ u ∈ Finset.range C.levels, budget u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun _ _ _ => zero_le
  have allCosts : (∑ u ∈ Finset.range C.levels, budget u) =
      (∑ t : Fin C.levels, (orderNodeComparisons P t : ℝ≥0)) * rowCost +
      (∑ t : Fin C.levels, (orderNodeDraws P t : ℝ≥0)) * δ := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [budget, Fin.isLt, dite_true, Finset.sum_add_distrib, Finset.sum_mul]
  have allDraws : (∑ t : Fin C.levels, orderNodeDraws P t) ≤ fieldBound := by
    refine le_trans ?_ fieldBound_ge
    unfold PublicPlan.orderFieldDrawCount
    apply Finset.sum_le_sum
    intro t _
    exact Nat.le_add_left _ _
  have draws_cast : (∑ t : Fin C.levels, (orderNodeDraws P t : ℝ≥0)) ≤ fieldBound := by exact_mod_cast allDraws
  have selectorBudget : (∑ u ∈ Finset.range (C.levels - 1), budget u) ≤
      ((∑ t : Fin C.levels, orderNodeComparisons P t) : ℝ≥0) * rowCost + (fieldBound : ℝ≥0) * δ := by
    rw [allCosts] at extend
    exact extend.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right draws_cast zero_le))
  calc
    _ ≤ (fieldBound : ℝ≥0) * δ + ((C.levels : ℝ≥0) * quadCost + ∑ u ∈ Finset.range (C.levels - 1), budget u) :=
      (Game.advantage_triangle _ (testGame D (orderExactViewGiven f x hasRoot indices)) _).trans
        (add_le_add realStep moved)
    _ ≤ (fieldBound : ℝ≥0) * δ + ((C.levels : ℝ≥0) * quadCost +
      (((∑ t : Fin C.levels, orderNodeComparisons P t) : ℝ≥0) * rowCost + (fieldBound : ℝ≥0) * δ)) :=
      add_le_add le_rfl (add_le_add le_rfl selectorBudget)
    _ = _ := by
      unfold PublicPlan.orderPairingComparisons quadCost
      push_cast
      ring

end Obfuscation.FE1

end
