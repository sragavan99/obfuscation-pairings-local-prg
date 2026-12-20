module

public import Obfuscation.Lib.FE1.OrderSuffixCircuit
public import Obfuscation.Lib.FE1.OrderViewComputedReadout
public import Obfuscation.Defs.FE1.OrderLaws
public import Obfuscation.Lib.FE1.OrderFormWidth
import Obfuscation.Lib.FE1.OrderFormWidthBound
import Obfuscation.Lib.FE1.OrderSuffixLaw
import Mathlib.Data.Fintype.Sigma

/-!
Checks the native continuation after a single active level, including
the independent bounded suffix tape and the readout on abort.
Outside Lean: Mathlib's PMF bind and map equations, and Lean's dependent
function update and list fold equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability ExpGarbling
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

/-- The suffix after the active level in the protocol order. -/
abbrev orderAfterLevels (_S : SetupPlan C I o) (t : Fin C.levels) := (List.finRange C.levels).drop (t.val + 1)

/-- The partial view obtained from the saved earlier words and the active result. -/
def orderContinuationState (t : Fin C.levels) (prior : S.plan.CompleteLevelWords)
    (active : Option (S.plan.CompleteLevelWord t)) : S.suffixState :=
  active.map (Function.update prior t)

/-- The exact continuation after the active result. -/
def orderContinuation (t : Fin C.levels) (prior : S.plan.CompleteLevelWords)
    (matrix : MatrixBWord C I) (active : Option (S.plan.CompleteLevelWord t)) : BitLaw n :=
  active.elim (PMF.pure fun _ => false) fun word =>
    (S.plan.simulateOrderSuffix S.groups (C.rows I S.wirings) S.sharing (t.val + 1)
      (Function.update prior t word)).map (S.packOrderView matrix)

/-- Encoding of the root matrix and the already prepared level words. -/
def orderContinuationAdvice (matrix : MatrixBWord C I) (prior : S.plan.CompleteLevelWords) :
    def_bits S.orderViewInputWidth :=
  fun i => match (Fintype.equivFin S.OrderViewInputWire).symm i with
    | .inl j => matrix j
    | .inr ⟨t, j⟩ => prior t j

theorem orderContinuationAdvice_matrix (matrix : MatrixBWord C I) (prior : S.plan.CompleteLevelWords)
    (j : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)))) :
    S.orderContinuationAdvice matrix prior (Fintype.equivFin S.OrderViewInputWire (.inl j)) = matrix j := by
  simp only [orderContinuationAdvice, Equiv.symm_apply_apply]

theorem orderContinuationAdvice_level (matrix : MatrixBWord C I) (prior : S.plan.CompleteLevelWords)
    (t : Fin C.levels) (j : S.LevelViewAddress t) :
    S.orderContinuationAdvice matrix prior (Fintype.equivFin S.OrderViewInputWire (.inr ⟨t, j⟩)) = prior t j := by
  simp only [orderContinuationAdvice, Equiv.symm_apply_apply]

theorem orderContinuationAdvice_computes {α : Type} {src : α → def_bits n} {cap : ℕ}
    {matrix : α → MatrixBWord C I} {prior : α → S.plan.CompleteLevelWords}
    (hMatrix : QuadComputes src matrix cap)
    (hPrior : ∀ t, QuadComputes src (fun x => prior x t) cap) :
    QuadComputes src (fun x => S.orderContinuationAdvice (matrix x) (prior x)) (S.orderViewInputWidth * cap) := by
  let ordinal := Fintype.equivFin S.OrderViewInputWire
  let bit : S.OrderViewInputWire → α → def_bits 1 := fun pos x _ =>
    match pos with
    | .inl j => matrix x j
    | .inr ⟨t, j⟩ => prior x t j
  have h (pos : S.OrderViewInputWire) : QuadComputes src (bit pos) cap := by
    rcases pos with j | ⟨t, j⟩
    · exact hMatrix.select (fun _ => j)
    · exact (hPrior t).select (fun _ => j)
  exact QuadComputes.family_uniform bit (fun i => (ordinal.symm i, 0)) h

theorem orderContinuation_congr_before (t : Fin C.levels) (prior other : S.plan.CompleteLevelWords)
    (matrix : MatrixBWord C I) (active : Option (S.plan.CompleteLevelWord t))
    (same : ∀ j, j < t → prior j = other j) :
    S.orderContinuation (n := n) t prior matrix active = S.orderContinuation t other matrix active := by
  classical
  cases active with
  | none => rfl
  | some word =>
    simp only [orderContinuation, Option.elim_some]
    apply congrArg (PMF.map _)
    apply S.plan.simulateOrderSuffix_congr
    intro j hj
    by_cases hit : j = t
    · subst j
      simp only [Function.update_self]
    · rw [Function.update_of_ne hit, Function.update_of_ne hit]
      apply same
      have hne : j.val ≠ t.val := fun h => hit (Fin.ext h)
      change j.val < t.val
      omega

/-- The continuation with independently supplied bounded randomness. -/
def orderContinuationOnTape (t : Fin C.levels) (prior : S.plan.CompleteLevelWords)
    (matrix : MatrixBWord C I) (active : Option (S.plan.CompleteLevelWord t))
    (tape : OrderSuffixTapes S.plan (S.orderAfterLevels t)) : def_bits n :=
  S.packOrderView matrix (S.orderSuffixOnTapes (S.orderAfterLevels t) tape (S.orderContinuationState t prior active))

private theorem orderSuffixOnTapes_none (levels : List (Fin C.levels))
    (tape : OrderSuffixTapes S.plan levels) : S.orderSuffixOnTapes levels tape none = none := by
  induction levels with
  | nil => rfl
  | cons t ts ih =>
    change S.orderSuffixOnTapes ts tape.2 (S.orderSuffixStepOnTape none t tape.1) = none
    rw [show S.orderSuffixStepOnTape none t tape.1 = none from rfl]
    exact ih tape.2

/-- Both active endpoints can use the same continuation tape law. -/
theorem orderContinuationOnTape_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (good : ∀ j, S.groups j ∈ (C.pairing.setup (C.groupIndex I)).support)
    (t : Fin C.levels) (prior : S.plan.CompleteLevelWords) (matrix : MatrixBWord C I)
    (active : Option (S.plan.CompleteLevelWord t)) :
    dist (S.orderContinuation (n := n) t prior matrix active)
      ((S.orderSuffixTapesLaw (S.orderAfterLevels t)).map (S.orderContinuationOnTape t prior matrix active)) ≤
      (((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum : ℝ) *
        (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  cases active with
  | none =>
    unfold orderContinuationOnTape orderContinuation
    simp only [Option.elim_none, orderContinuationState, Option.map_none, orderSuffixOnTapes_none]
    change dist (PMF.pure (fun _ : Fin n => false))
      ((S.orderSuffixTapesLaw (S.orderAfterLevels t)).map (Function.const _ (fun _ : Fin n => false))) ≤ _
    rw [PMF.map_const, dist_self]
    positivity
  | some word =>
    let finish := fun state : S.suffixState => PMF.pure (S.packOrderView (n := n) matrix state)
    have h := S.orderSuffixOnTapes_bounded_dist valid shape good (S.orderAfterLevels t)
      (some (Function.update prior t word)) finish
    unfold orderContinuation
    rw [Option.elim_some, S.simulateOrderSuffix_eq_fold]
    exact h

theorem orderContinuation_eq_finishOrderLevel (H : OrderHonestState S)
    (t : Fin C.levels) (active : Option (S.plan.CompleteLevelWord t)) :
    S.orderContinuation (n := n) t H.completeLevel H.encryption.powerB active = H.finishOrderLevel t active := by
  cases active <;> rfl

/-- Wire the active word and its abort bit into the initial suffix state. -/
def orderContinuationStateComputes {α : Type} {src : α → def_bits n} {cap : ℕ}
    (t : Fin C.levels) {prior : α → S.plan.CompleteLevelWords} {active : α → Option (S.plan.CompleteLevelWord t)}
    (hPrior : ∀ j, QuadComputes src (fun x => prior x j) cap)
    (hWord : QuadComputes src (fun x => (active x).getD (fun _ => false)) cap)
    (hOk : QuadComputes src (fun x (_ : Fin 1) => (active x).isSome) cap) :
    OrderSuffixStateComputes S src (fun x => S.orderContinuationState t (prior x) (active x)) cap := by
  let words x := Function.update (prior x) t ((active x).getD (fun _ => false))
  refine ⟨fun x => (active x).isSome, words, ?_, hOk, ?_⟩
  · intro x
    cases h : active x <;> simp [orderContinuationState, h, words]
  · intro j
    by_cases h : j = t
    · subst j
      exact hWord.eq_output (fun x => by simp [words])
    · exact (hPrior j).eq_output (fun x => by simp [words, h])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- Extend the active-level circuit to the complete native view. -/
theorem orderContinuationOnTape_computes {α : Type} {src : α → def_bits n} {cap w : ℕ}
    (K : Fin C.levels → QuadProcessor C.pairing (C.groupIndex I) src) (t : Fin C.levels)
    {prior : α → S.plan.CompleteLevelWords} {active : α → Option (S.plan.CompleteLevelWord t)}
    {matrix : α → MatrixBWord C I} (tape : OrderSuffixTapes S.plan (S.orderAfterLevels t))
    (hPrior : ∀ j, QuadComputes src (fun x => prior x j) cap)
    (hWord : QuadComputes src (fun x => (active x).getD (fun _ => false)) cap)
    (hOk : QuadComputes src (fun x (_ : Fin 1) => (active x).isSome) cap)
    (hMatrix : QuadComputes src matrix (S.orderSuffixGateBound (orderFormWidth C I) (S.orderAfterLevels t) cap)) :
    let suffix := S.orderSuffixGateBound (orderFormWidth C I) (S.orderAfterLevels t) cap
    QuadComputes src (fun x => (S.suffixWithGroups (fun j => (K j).desc x)).orderContinuationOnTape (n := w)
      t (prior x) (matrix x) (active x) tape)
      (suffix + (S.orderViewInputWidth * suffix + 3) + 4 * w) := by
  let initial := S.orderContinuationStateComputes t hPrior hWord hOk
  let result := S.orderSuffixOnTapes_computes K (S.plan.orderForm_fits (C.rows I S.wirings) S.sharing)
    (S.orderAfterLevels t) tape initial
  refine (S.packOrderViewComputedReadout_computes hMatrix result.word_computes result.ok_computes).eq_output ?_
  intro x
  change S.packOrderView (matrix x) (if result.ok x then some (result.words x) else none) =
    S.packOrderView (matrix x) ((S.suffixWithGroups (fun j => (K j).desc x)).orderSuffixOnTapes
      (S.orderAfterLevels t) tape (S.orderContinuationState t (prior x) (active x)))
  exact congrArg (S.packOrderView (matrix x)) (result.state_eq x).symm

end Obfuscation.FE1.SetupPlan

end
