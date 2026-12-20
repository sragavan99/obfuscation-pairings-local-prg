module

public import Obfuscation.Lib.FE1.OrderContinuation
public import Obfuscation.Lib.FE1.QuadOrderLocalInput

/-!
Checks a bounded circuit continuation on the encoded active description,
earlier views, root matrix and optional active result. The descriptions
at the other levels and the fair suffix tape are independent advice.
Outside Lean: Lean's finite append projections, Mathlib's
`Fintype.equivFin` and `PMF.map_comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

/-- The active description, packed prefix, and optional active word. -/
abbrev OrderContinuationInput (t : Fin C.levels) :=
  C.pairing.Desc (C.groupIndex I) × def_bits S.orderViewInputWidth × Option (S.plan.CompleteLevelWord t)

abbrev orderContinuationInputWidth (t : Fin C.levels) :=
  orderLocalResultWidth C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)
    (S.plan.columns t) S.orderViewInputWidth

def orderContinuationSource (t : Fin C.levels) (X : S.OrderContinuationInput t) :
    def_bits (S.orderContinuationInputWidth t) :=
  encodeOrderLocalResult X.1 X.2.1 X.2.2

def orderContinuationMatrix (word : def_bits S.orderViewInputWidth) : MatrixBWord C I :=
  fun j => word (Fintype.equivFin S.OrderViewInputWire (.inl j))

def orderContinuationPrior (word : def_bits S.orderViewInputWidth) : S.plan.CompleteLevelWords :=
  fun t j => word (Fintype.equivFin S.OrderViewInputWire (.inr ⟨t, j⟩))

theorem orderContinuationMatrix_advice (matrix : MatrixBWord C I) (prior : S.plan.CompleteLevelWords) :
    S.orderContinuationMatrix (S.orderContinuationAdvice matrix prior) = matrix :=
  funext fun j => S.orderContinuationAdvice_matrix matrix prior j

theorem orderContinuationPrior_advice (matrix : MatrixBWord C I) (prior : S.plan.CompleteLevelWords) :
    S.orderContinuationPrior (S.orderContinuationAdvice matrix prior) = prior :=
  funext fun t => funext fun j => S.orderContinuationAdvice_level matrix prior t j

/-- Only the active group follows the challenge. -/
def orderContinuationGroups (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) : C.LevelDescriptions I :=
  fun j => if j = t then d else S.groups j

theorem orderContinuationGroups_self (t : Fin C.levels) :
    S.orderContinuationGroups t (S.groups t) = S.groups := by
  funext j
  by_cases h : j = t
  · subst j
    simp [orderContinuationGroups]
  · simp [orderContinuationGroups, h]

abbrev orderContinuationPlan (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) : SetupPlan C I o :=
  S.suffixWithGroups (S.orderContinuationGroups t d)

abbrev orderContinuationGroupAdviceWidth : ℕ := C.levels * C.pairing.descriptionLength (C.groupIndex I)

private def groupAdvice : def_bits (orderContinuationGroupAdviceWidth (C := C) (I := I)) :=
  quadEncodeVector (C.pairing.encodeDesc (C.groupIndex I)) S.groups

private def continuationCircuitSource (t : Fin C.levels) (X : S.OrderContinuationInput t) :
    def_bits (S.orderContinuationInputWidth t + orderContinuationGroupAdviceWidth (C := C) (I := I)) :=
  bitsAppend (S.orderContinuationSource t X) S.groupAdvice

private def continuationProcessor (t j : Fin C.levels) :
    QuadProcessor C.pairing (C.groupIndex I) (S.continuationCircuitSource t) where
  desc := fun X => S.orderContinuationGroups t X.1 j
  readDesc := by
    by_cases h : j = t
    · refine (QuadComputes.project (fun i => Fin.castAdd _ (Fin.castAdd _ i))).eq_output ?_
      intro X
      funext i
      simp only [continuationCircuitSource, orderContinuationSource, encodeOrderLocalResult, bitsAppend,
        Fin.append_left, orderContinuationGroups, h, ite_true]
    · refine (QuadComputes.project (fun i => Fin.natAdd _ (finProdFinEquiv (j, i)))).eq_output ?_
      intro X
      funext i
      simp only [continuationCircuitSource, groupAdvice, quadEncodeVector, Equiv.symm_apply_apply,
        bitsAppend, Fin.append_right, orderContinuationGroups, h, ite_false]

private theorem continuationAdvice_project (t : Fin C.levels) :
    QuadComputes (S.continuationCircuitSource t) (fun X => X.2.1) 0 := by
  refine (QuadComputes.project (fun i => Fin.castAdd _ (Fin.natAdd _ (Fin.castAdd _ i)))).eq_output ?_
  intro X
  funext i
  simp only [continuationCircuitSource, orderContinuationSource, encodeOrderLocalResult, bitsAppend,
    Fin.append_left, Fin.append_right]

private theorem continuationActive_project (t : Fin C.levels) :
    QuadComputes (S.continuationCircuitSource t) (fun X => encodeQuadSimulatorResult X.2.2) 0 := by
  refine (QuadComputes.project (fun i => Fin.castAdd _ (Fin.natAdd _ (Fin.natAdd _ i)))).eq_output ?_
  intro X
  funext i
  simp only [continuationCircuitSource, orderContinuationSource, encodeOrderLocalResult, bitsAppend,
    Fin.append_left, Fin.append_right]

/-- The size allowance includes both port counts. -/
def orderContinuationCircuitSize (t : Fin C.levels) (w : ℕ) : ℕ :=
  let cap := S.orderSuffixGateBound (orderFormWidth C I) (S.orderAfterLevels t) 0
  S.orderContinuationInputWidth t + 2 * w +
    3 * (orderContinuationGroupAdviceWidth (C := C) (I := I) + (cap + (S.orderViewInputWidth * cap + 3) + 4 * w) + 2)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem exists_orderContinuationCircuit (t : Fin C.levels) (tape : OrderSuffixTapes S.plan (S.orderAfterLevels t)) :
    ∃ A : def_circuit (S.orderContinuationInputWidth t) n, circuitSize A ≤ S.orderContinuationCircuitSize t n ∧
      ∀ X : S.OrderContinuationInput t, evalCircuit A (S.orderContinuationSource t X) =
        (S.orderContinuationPlan t X.1).orderContinuationOnTape t (S.orderContinuationPrior X.2.1)
          (S.orderContinuationMatrix X.2.1) X.2.2 tape := by
  let cap := S.orderSuffixGateBound (orderFormWidth C I) (S.orderAfterLevels t) 0
  have hPrior (j : Fin C.levels) : QuadComputes (S.continuationCircuitSource t)
      (fun X => S.orderContinuationPrior X.2.1 j) 0 :=
    (S.continuationAdvice_project t).select (fun i => Fintype.equivFin S.OrderViewInputWire (.inr ⟨j, i⟩))
  have hMatrix : QuadComputes (S.continuationCircuitSource t) (fun X => S.orderContinuationMatrix X.2.1) cap :=
    ((S.continuationAdvice_project t).select
      (fun i => Fintype.equivFin S.OrderViewInputWire (.inl i))).budget (Nat.zero_le _)
  have hWord := ((S.continuationActive_project t).select (Fin.natAdd 1)).eq_output
    (f' := fun X => X.2.2.getD (fun _ => false)) (fun X => funext (result_word X.2.2))
  have hOk := ((S.continuationActive_project t).select (Fin.castAdd _)).eq_output
    (f' := fun X (_ : Fin 1) => X.2.2.isSome) (fun X => funext (result_ok X.2.2))
  obtain ⟨A, hA, hEval⟩ := (S.orderContinuationOnTape_computes
    (S.continuationProcessor t) t tape hPrior hWord hOk hMatrix).exists_circuit
  have hAdvice : QuadComputes (S.orderContinuationSource t) (S.continuationCircuitSource t)
      (orderContinuationGroupAdviceWidth (C := C) (I := I)) := by
    have h := ((QuadComputes.project (src := S.orderContinuationSource t) id).append
      (QuadComputes.const S.groupAdvice)).eq_output (f' := S.continuationCircuitSource t) (fun X => rfl)
    simpa only [Nat.zero_add] using h
  obtain ⟨R, hR, hRun⟩ := (hAdvice.via_bounded A hA hEval).exists_circuit
  exact ⟨R, circuitSize_le_of_gateCount R hR, hRun⟩

/-- Independent circuit randomness for both active endpoints. -/
def orderContinuationCircuitLaw (t : Fin C.levels) : PMF (def_circuit (S.orderContinuationInputWidth t) n) :=
  (S.orderSuffixTapesLaw (S.orderAfterLevels t)).map fun tape => (S.exists_orderContinuationCircuit (n := n) t tape).choose

theorem orderContinuationCircuitLaw_size (t : Fin C.levels)
    (A : def_circuit (S.orderContinuationInputWidth t) n) (h : A ∈ (S.orderContinuationCircuitLaw t).support) :
    circuitSize A ≤ S.orderContinuationCircuitSize t n := by
  obtain ⟨tape, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact (S.exists_orderContinuationCircuit t tape).choose_spec.1

private theorem continuationTapeLaw_eq (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I))
    (levels : List (Fin C.levels)) : (S.orderContinuationPlan t d).orderSuffixTapesLaw levels = S.orderSuffixTapesLaw levels := by
  induction levels with
  | nil => rfl
  | cons j js ih =>
    simp only [orderSuffixTapesLaw]
    change (S.orderSuffixLevelTapeLaw j).bind (fun tape =>
      ((S.orderContinuationPlan t d).orderSuffixTapesLaw js).map (Prod.mk tape)) = _
    rw [ih]
    rfl

/-- The bounded circuit law approximates the exact continuation for each supported group. -/
theorem orderContinuationCircuitLaw_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (t : Fin C.levels) (X : S.OrderContinuationInput t)
    (good : ∀ j, S.orderContinuationGroups t X.1 j ∈ (C.pairing.setup (C.groupIndex I)).support) :
    dist ((S.orderContinuationPlan t X.1).orderContinuation (n := n) t (S.orderContinuationPrior X.2.1)
      (S.orderContinuationMatrix X.2.1) X.2.2)
      ((S.orderContinuationCircuitLaw t).map fun A => evalCircuit A (S.orderContinuationSource t X)) ≤
      (((S.orderAfterLevels t).map S.orderSuffixLevelDraws).sum : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  unfold orderContinuationCircuitLaw
  rw [PMF.map_comp]
  have hEval : (fun A => evalCircuit A (S.orderContinuationSource t X)) ∘
      (fun tape => (S.exists_orderContinuationCircuit (n := n) t tape).choose) =
      (S.orderContinuationPlan t X.1).orderContinuationOnTape t (S.orderContinuationPrior X.2.1)
        (S.orderContinuationMatrix X.2.1) X.2.2 :=
    funext fun tape => (S.exists_orderContinuationCircuit t tape).choose_spec.2 X
  rw [hEval, ← S.continuationTapeLaw_eq t X.1 (S.orderAfterLevels t)]
  exact (S.orderContinuationPlan t X.1).orderContinuationOnTape_dist valid shape good t
    (S.orderContinuationPrior X.2.1) (S.orderContinuationMatrix X.2.1) X.2.2

end Obfuscation.FE1.SetupPlan

end
