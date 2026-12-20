module

public import Obfuscation.Lib.FE1.OrderSuffixCircuit
public import Obfuscation.Lib.FE1.OrderTerminalTape
public import Obfuscation.Lib.FE1.OrderRootWires
public import Obfuscation.Lib.FE1.OrderFormWidth
public import Obfuscation.Lib.FE1.OrderViewComputedReadout

/-!
Checks the fixed-plan terminal circuit from a live encoded group description and
root powers. Other descriptions are supplied by constant advice. The tape law
induces a distribution on bounded circuits independent of the root input.
Outside Lean: Lean's finite append and update laws, Mathlib's dependent casts,
and cslib-frontier's `PMF.map_comp` and finite word reindexing.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

/-- Retain fixed public setup fields and use the input description at level zero. -/
def terminalDescriptions (d : C.pairing.Desc (C.groupIndex I)) : C.LevelDescriptions I :=
  fun t => if t = S.rootLevel then d else S.groups t

theorem terminalDescriptions_root (d : C.pairing.Desc (C.groupIndex I)) :
    S.terminalDescriptions d S.rootLevel = d := ite_eq_left rfl

abbrev terminalLivePlan (d : C.pairing.Desc (C.groupIndex I)) : SetupPlan C I o :=
  S.suffixWithGroups (S.terminalDescriptions d)

def terminalLivePowers (X : RootOrderInput C I) :
    RootPowerView C I ((S.terminalLivePlan X.1).groups S.rootLevel) :=
  cast (congrArg (RootPowerView C I) (S.terminalDescriptions_root X.1).symm) X.2

private theorem rootSimulator_transport {d e : C.pairing.Desc (C.groupIndex I)} (h : d = e)
    (powers : RootPowerView C I d) (tape : S.rootQuadTape) :
    quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing e S.rootLevel)
      (S.plan.rootOrderPowers S.hk (cast (congrArg (RootPowerView C I) h) powers)) tape =
    quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing d S.rootLevel)
      (S.plan.rootOrderPowers S.hk powers) tape := by
  cases h
  rfl

private theorem terminalLiveRoot_eq (X : RootOrderInput C I) (tape : S.rootQuadTape) :
    (S.terminalLivePlan X.1).orderRootOnTape (S.terminalLivePowers X) tape =
      quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing X.1 S.rootLevel)
        (S.plan.rootOrderPowers S.hk X.2) tape :=
  S.rootSimulator_transport (S.terminalDescriptions_root X.1).symm X.2 tape

private theorem terminalMatrix_transport {d e : C.pairing.Desc (C.groupIndex I)} (h : d = e)
    (p : RootPowerView C I d) :
    encodeGroupMatrix C.pairing (C.groupIndex I) .two e
        (cast (congrArg (RootPowerView C I) h) p).matrixPower =
      encodeGroupMatrix C.pairing (C.groupIndex I) .two d p.matrixPower := by
  cases h
  rfl

private theorem terminalLiveMatrix_eq (X : RootOrderInput C I) :
    encodeGroupMatrix C.pairing (C.groupIndex I) .two ((S.terminalLivePlan X.1).groups S.rootLevel)
      (S.terminalLivePowers X).matrixPower =
      encodeGroupMatrix C.pairing (C.groupIndex I) .two X.1 X.2.matrixPower :=
  terminalMatrix_transport (S.terminalDescriptions_root X.1).symm X.2

private abbrev terminalAdviceWidth : ℕ :=
  C.levels * C.pairing.descriptionLength (C.groupIndex I)

private def terminalAdvice : def_bits (terminalAdviceWidth (C := C) (I := I)) :=
  quadEncodeVector (C.pairing.encodeDesc (C.groupIndex I)) S.groups

private def terminalCircuitSource (X : RootOrderInput C I) :
    def_bits (rootOrderInputWidth C I + terminalAdviceWidth (C := C) (I := I)) :=
  bitsAppend (rootOrderSource X) S.terminalAdvice

private def terminalProcessor (t : Fin C.levels) :
    QuadProcessor C.pairing (C.groupIndex I) S.terminalCircuitSource where
  desc := fun X => S.terminalDescriptions X.1 t
  readDesc := by
    by_cases ht : t = S.rootLevel
    · refine (QuadComputes.project (fun j => Fin.castAdd _ (Fin.castAdd _ j))).eq_output ?_
      intro X
      funext j
      simp only [terminalCircuitSource, bitsAppend, Fin.append_left, rootOrderSource, encodeRootPowerInput,
        terminalDescriptions, ht, ite_true]
    · refine (QuadComputes.project (fun j => Fin.natAdd _ (finProdFinEquiv (t, j)))).eq_output ?_
      intro X
      funext j
      simp only [terminalCircuitSource, terminalAdvice, bitsAppend, Fin.append_right, quadEncodeVector,
        Equiv.symm_apply_apply, terminalDescriptions, ht, ite_false]

private theorem terminalMatrix_project :
    QuadComputes S.terminalCircuitSource
      (fun X => encodeGroupMatrix C.pairing (C.groupIndex I) .two X.1 X.2.matrixPower) 0 := by
  refine (QuadComputes.project (fun i =>
    Fin.castAdd (terminalAdviceWidth (C := C) (I := I)) (rootOrderMatrixWire C I i))).eq_output ?_
  intro X
  funext i
  simp only [terminalCircuitSource, bitsAppend, Fin.append_left]
  exact congrFun (rootOrderMatrixWire_read X) i

/-- Root simulation gate charge before appending the fixed later descriptions. -/
def orderRootGateBound : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let w := C.scalarTapeWidth I
  let t := S.rootLevel
  quadSimulatorGates F κ (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t)
    (quadProcessorUnit F κ + orderFormScalarGates F κ (orderFormWidth C I) +
      (w + F.gateBound κ + (F.scalarLength κ + w * (22 * (F.scalarLength κ + 1) + 3))))

private abbrev terminalRootWordWidth : ℕ :=
  quadViewLength C.pairing (C.groupIndex I) (S.plan.firstWidth S.rootLevel)
    (S.plan.secondWidth S.rootLevel) (S.plan.columns S.rootLevel)

private theorem terminalRootResult_computes (tape : S.rootQuadTape) :
    QuadComputes S.terminalCircuitSource
      (fun X => encodeQuadSimulatorResult (w := S.terminalRootWordWidth)
        ((S.terminalLivePlan X.1).orderRootOnTape (S.terminalLivePowers X) tape))
      (S.orderRootGateBound + 1) := by
  have h := S.plan.rootSimulatorOnInput_computes (width := orderFormWidth C I)
    (C.rows I S.wirings) S.sharing S.hk (S.plan.orderForm_fits (C.rows I S.wirings) S.sharing S.rootLevel) tape
  obtain ⟨c, hc, hEval⟩ := h.exists_circuit
  have hIn : QuadComputes S.terminalCircuitSource rootOrderSource 0 := by
    refine (QuadComputes.project (Fin.castAdd _)).eq_output ?_
    exact fun X => funext (Fin.append_left (rootOrderSource X) S.terminalAdvice)
  have hOut := hIn.via_bounded c hc
    (g := fun X => encodeQuadSimulatorResult (w := S.terminalRootWordWidth)
      ((S.terminalLivePlan X.1).orderRootOnTape (S.terminalLivePowers X) tape))
    (fun X => by rw [hEval X, S.terminalLiveRoot_eq])
  simpa only [Nat.zero_add, orderRootGateBound] using hOut

private theorem rootResult_ok {w : ℕ} (result : Option (def_bits w)) (i : Fin 1) :
    encodeQuadSimulatorResult result (Fin.castAdd w i) = result.isSome := by
  cases result with
  | none => rfl
  | some word => exact Fin.append_left (fun _ : Fin 1 => true) word i

private theorem rootResult_payload {w : ℕ} (result : Option (def_bits w)) (i : Fin w) :
    encodeQuadSimulatorResult result (Fin.natAdd 1 i) = (result.getD (fun _ => false)) i := by
  cases result with
  | none => rfl
  | some word => exact Fin.append_right (fun _ : Fin 1 => true) word i

private def terminalRootState_computes (tape : S.rootQuadTape) :
    OrderSuffixStateComputes S S.terminalCircuitSource
      (fun X => ((S.terminalLivePlan X.1).orderRootOnTape (S.terminalLivePowers X) tape).map S.orderStartWords)
      (S.orderRootGateBound + 1) := by
  let result : RootOrderInput C I → Option (def_bits S.terminalRootWordWidth) :=
    fun X => (S.terminalLivePlan X.1).orderRootOnTape (S.terminalLivePowers X) tape
  let words := fun X => S.orderStartWords ((result X).getD (fun _ => false))
  have computed := S.terminalRootResult_computes tape
  have hPayload := (computed.select (Fin.natAdd 1)).eq_output
    (f' := fun X => (result X).getD (fun _ => false)) (fun X => funext (rootResult_payload (result X)))
  refine ⟨fun X => (result X).isSome, words, ?_, ?_, ?_⟩
  · intro X
    change (result X).map _ = _
    dsimp only [words]
    cases result X <;> rfl
  · exact (computed.select (Fin.castAdd _)).eq_output (fun X => funext (rootResult_ok (result X)))
  · intro t
    by_cases ht : t = S.rootLevel
    · subst t
      exact hPayload.eq_output (fun X => by simp [words, orderStartWords])
    · exact QuadComputes.zero.budget (Nat.zero_le _) |>.eq_output
        (fun X => by simp [words, orderStartWords, Function.update_of_ne ht])

/-- One gate bound for the suffix success bit and each completed word. -/
def orderTerminalStateGates : ℕ :=
  S.orderSuffixGateBound (orderFormWidth C I) S.orderLaterLevels (S.orderRootGateBound + 1)

def orderTerminalGates (outputWidth : ℕ) : ℕ :=
  C.levels * C.pairing.descriptionLength (C.groupIndex I) +
    (S.orderTerminalStateGates + (S.orderViewInputWidth * S.orderTerminalStateGates + 3) + 4 * outputWidth + 1)

theorem orderTerminalOnInput_computes (tape : S.orderTerminalTape) :
    QuadComputes rootOrderSource
      (fun X => (S.terminalLivePlan X.1).orderTerminalOnTape (n := n) (S.terminalLivePowers X) tape)
      (S.orderTerminalGates n) := by
  let state := S.orderSuffixOnTapes_computes S.terminalProcessor
    (S.plan.orderForm_fits (C.rows I S.wirings) S.sharing) S.orderLaterLevels tape.2
    (S.terminalRootState_computes tape.1)
  have hMatrix := S.terminalMatrix_project.budget (Nat.zero_le S.orderTerminalStateGates)
  have hFinish := S.packOrderViewComputedReadout_computes (w := n) hMatrix state.word_computes state.ok_computes
  have hMain := hFinish.eq_output (f' := fun X =>
    (S.terminalLivePlan X.1).orderTerminalOnTape (n := n) (S.terminalLivePowers X) tape) (fun X => by
      unfold orderTerminalOnTape
      rw [S.terminalLiveMatrix_eq]
      change S.packOrderView _ (if state.ok X then some (state.words X) else none) =
        S.packOrderView _ ((S.terminalLivePlan X.1).orderSuffixOnTapes S.orderLaterLevels tape.2
          (((S.terminalLivePlan X.1).orderRootOnTape (S.terminalLivePowers X) tape.1).map S.orderStartWords))
      rw [← state.state_eq X]
      rfl)
  obtain ⟨c, hc, hEval⟩ := hMain.exists_circuit
  have hAdvice : QuadComputes rootOrderSource S.terminalCircuitSource (terminalAdviceWidth (C := C) (I := I)) := by
    have h := (QuadComputes.project (src := rootOrderSource (C := C) (I := I)) id).append
      (QuadComputes.const S.terminalAdvice)
    simpa only [Nat.zero_add] using h.eq_output (f' := S.terminalCircuitSource) (fun X => rfl)
  exact hAdvice.via_bounded c hc hEval

/-- Circuit size when both port counts are included. -/
def orderTerminalCircuitSize (outputWidth : ℕ) : ℕ :=
  rootOrderInputWidth C I + 2 * outputWidth + 3 * (S.orderTerminalGates outputWidth + 1)

theorem exists_orderTerminalCircuit (tape : S.orderTerminalTape) :
    ∃ c : def_circuit (rootOrderInputWidth C I) n, circuitSize c ≤ S.orderTerminalCircuitSize n ∧
      ∀ X : RootOrderInput C I, evalCircuit c (rootOrderSource X) =
        (S.terminalLivePlan X.1).orderTerminalOnTape (n := n) (S.terminalLivePowers X) tape := by
  obtain ⟨c, h, hEval⟩ := (S.orderTerminalOnInput_computes (n := n) tape).exists_circuit
  exact ⟨c, circuitSize_le_of_gateCount c h, hEval⟩

def orderTerminalCircuit (tape : S.orderTerminalTape) : def_circuit (rootOrderInputWidth C I) n :=
  (S.exists_orderTerminalCircuit tape).choose

def orderTerminalCircuitLaw : PMF (def_circuit (rootOrderInputWidth C I) n) :=
  S.orderTerminalTapeLaw.map (S.orderTerminalCircuit (n := n))

theorem orderTerminalCircuitLaw_size
    (c : def_circuit (rootOrderInputWidth C I) n) (hc : c ∈ (S.orderTerminalCircuitLaw (n := n)).support) :
    circuitSize c ≤ S.orderTerminalCircuitSize n := by
  obtain ⟨tape, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  exact (S.exists_orderTerminalCircuit tape).choose_spec.1

def orderTerminalFromInput (X : RootOrderInput C I) : BitLaw n :=
  (S.terminalLivePlan X.1).orderTerminalFromPowers (n := n) (S.terminalLivePowers X)

def orderBoundedTerminalFromInput (X : RootOrderInput C I) : BitLaw n :=
  (S.orderTerminalCircuitLaw (n := n)).map fun c => evalCircuit c (rootOrderSource X)

private theorem liveSuffixTapeLaw_eq (d : C.pairing.Desc (C.groupIndex I)) (levels : List (Fin C.levels)) :
    (S.terminalLivePlan d).orderSuffixTapesLaw levels = S.orderSuffixTapesLaw levels := by
  induction levels with
  | nil => rfl
  | cons t ts ih =>
    simp only [orderSuffixTapesLaw]
    rw [← show (S.terminalLivePlan d).orderSuffixLevelTapeLaw t = S.orderSuffixLevelTapeLaw t from rfl]
    apply congrArg ((S.terminalLivePlan d).orderSuffixLevelTapeLaw t).bind
    funext tape
    rw [ih]
    rfl

private theorem liveTerminalTapeLaw_eq (d : C.pairing.Desc (C.groupIndex I)) :
    (S.terminalLivePlan d).orderTerminalTapeLaw = S.orderTerminalTapeLaw := by
  unfold orderTerminalTapeLaw
  have h := S.liveSuffixTapeLaw_eq d S.orderLaterLevels
  change ((S.terminalLivePlan d).orderRootTapeLaw.bind fun root =>
    ((S.terminalLivePlan d).orderSuffixTapesLaw S.orderLaterLevels).map (Prod.mk root)) = _
  rw [h]
  rfl

set_option maxHeartbeats 800000 in
theorem orderTerminalCircuitLaw_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (X : RootOrderInput C I)
    (groupsGood : ∀ t, S.terminalDescriptions X.1 t ∈ (C.pairing.setup (C.groupIndex I)).support) :
    dist (S.orderBoundedTerminalFromInput (n := n) X) (S.orderTerminalFromInput (n := n) X) ≤
      (S.orderTerminalDraws : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  have eval_eq (tape : S.orderTerminalTape) : evalCircuit (S.orderTerminalCircuit (n := n) tape) (rootOrderSource X) =
      (S.terminalLivePlan X.1).orderTerminalOnTape (S.terminalLivePowers X) tape :=
    (S.exists_orderTerminalCircuit (n := n) tape).choose_spec.2 X
  have hMap :
      (fun c => evalCircuit c (rootOrderSource X)) ∘ S.orderTerminalCircuit (n := n) =
        fun tape => (S.terminalLivePlan X.1).orderTerminalOnTape (n := n) (S.terminalLivePowers X) tape :=
    funext eval_eq
  unfold orderBoundedTerminalFromInput orderTerminalFromInput
  rw [orderTerminalCircuitLaw, PMF.map_comp, hMap, dist_comm]
  have h := (S.terminalLivePlan X.1).orderTerminalOnTape_bounded_dist (n := n)
    valid shape groupsGood (S.terminalLivePowers X)
  have hDraws : (S.terminalLivePlan X.1).orderTerminalDraws = S.orderTerminalDraws := rfl
  rw [S.liveTerminalTapeLaw_eq, hDraws] at h
  exact h

end SetupPlan

end Obfuscation.FE1

end
