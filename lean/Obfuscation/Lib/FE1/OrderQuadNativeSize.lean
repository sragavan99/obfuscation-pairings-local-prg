module

public import Obfuscation.Lib.FE1.OrderQuadAuxSizes
public import Obfuscation.Lib.FE1.QuadOrderSize
import Obfuscation.Lib.FE1.PublicWorkSelectorBounds
import Obfuscation.Lib.FE1.PublicWorkSizes
import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import Obfuscation.Lib.FE1.OrderFormWidthBound
import Obfuscation.Lib.FE1.OrderOmittedCircuit
import Obfuscation.Lib.FE1.SelectorHonestCircuit
import Obfuscation.Lib.FE1.SelectorHonestIncoming
import Obfuscation.Lib.FE1.SelectiveSelectorRowCircuit

/-!
Outside Lean: Mathlib's `Nat.clog_le_of_le_pow`, `Nat.pow_le_pow_left`,
`Finset.sum_le_sum`, `Polynomial.eval_add`, `Polynomial.eval_mul`,
`Polynomial.eval_pow`, and Lean's list sum and map laws.
Checks a configuration-fixed polynomial for native quadratic auxiliary and
continuation circuits, including the earlier honest words and group operations.
-/

public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

private def quadNativeUnit {R : Type*} [Semiring R] (b : R) : R := b + 1024 * (b + 1) ^ 4

private def quadNativeDraw {R : Type*} [Semiring R] (b w : R) : R :=
  w + b + (b + w * (22 * (b + 1) + 3))

private def quadNativeWeight {R : Type*} [Semiring R] (b : R) : R :=
  let U := quadNativeUnit b
  let draw := quadNativeDraw b b
  (5 * draw + 5 * U + 4 * b) + (3 * draw + 3 * U + 4 + 4 * b)

private def quadNativeIncoming {R : Type*} [Semiring R] (b : R) : R :=
  (quadNativeWeight b + quadNativeDraw b (b + 1) + quadNativeUnit b) * b

private def quadNativeEntry {R : Type*} [Semiring R] (b degree : R) : R :=
  let U := quadNativeUnit b
  let bitProduct := degree * (1 + quadNativeWeight b + 4) + 1 + U + 4 * b
  bitProduct + quadNativeIncoming b + b * (bitProduct + U)

private def quadNativePad {R : Type*} [Semiring R] (b : R) : R := 6 * 32 * (2 * b + 1)

private def quadNativePublicKey {R : Type*} [Semiring R] (b : R) : R :=
  b + (2 * 3 * b + (2 * (2 * b + 2 * b) * b + (2 * b * b + (2 * b * b + 2 * b * b))))

private def quadNativeWord {R : Type*} [Semiring R] (b : R) : R :=
  quadNativePublicKey b + (b * 3 * b + (3 * b + (b * b + ((2 * b + 2 * b) * b + b * b))))

private def quadNativeAdvice {R : Type*} [Semiring R] (b levels : R) : R :=
  2 * quadNativePad b * b + levels * quadNativeWord b

private def quadNativeEarlier {R : Type*} [Semiring R] (b degree : R) : R :=
  quadNativePublicKey b + b * 3 * b +
    (3 + (b + ((2 * b + 2 * b) + b))) *
      (quadNativeEntry b degree + b + 2 * b + b + 5 * quadNativeUnit b)

private def quadNativePrefix {R : Type*} [Semiring R] (b levels degree : R) : R :=
  levels * quadNativeEarlier b degree + 2 * quadNativePad b * (quadNativeDraw b b + 2 * quadNativeUnit b)

private def quadNativeAux {R : Type*} [Semiring R] (b levels degree : R) : R :=
  let m := levels * b
  let advice := quadNativeAdvice b levels
  let entry := quadNativeEntry b degree
  let form := quadNativeDraw b b + quadNativeUnit b
  let auxGates := advice * quadNativePrefix b levels degree + (b * entry + (b * entry + b * (b * b) * form))
  let out := advice + (b * b + (b * b + b * (b * b) * b))
  b + 3 * m + 2 * out + 3 * (m + auxGates + 2)

private def quadNativeContinuation {R : Type*} [Semiring R] (b levels suffix out : R) : R :=
  let advice := quadNativeAdvice b levels
  let input := b + (advice + (1 + quadNativeWord b))
  input + 2 * out + 3 * (levels * b + (suffix + (advice * suffix + 3) + 4 * out) + 2)

private theorem quadNativeWord_le (F : def_pairing) {κ u v Q b : ℕ}
    (hu : u ≤ b) (hv : v ≤ b) (hQ : Q ≤ b) (hD : F.descriptionLength κ ≤ b)
    (hE : ∀ side, F.elementLength side κ ≤ b) :
    quadViewLength F κ u v Q ≤ quadNativeWord b := by
  unfold quadNativeWord quadNativePublicKey quadViewLength quadPublicKeyLength quadCiphertextLength groupMatrixLength
  gcongr
  all_goals exact hE _

private theorem quadNativeAdvice_le (S : SetupPlan C I o) {width b : ℕ}
    (h : SuffixGateDimensions S width b) :
    S.orderViewInputWidth ≤ quadNativeAdvice b C.levels := by
  have pad : wB (C.scalarTapeWidth I) ≤ quadNativePad b := by
    unfold quadNativePad wB ellM
    gcongr
    exact h.tape
  rw [S.orderViewInputWidth_eq]
  unfold quadNativeAdvice groupMatrixLength
  apply Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 pad) (h.element .two))
  calc
    _ ≤ ∑ _ : Fin C.levels, quadNativeWord b := Finset.sum_le_sum fun j _ =>
      quadNativeWord_le C.pairing (h.first j) (h.second j) (h.columns j) h.description h.element
    _ = _ := by simp

private theorem quadNativeDraw_le (F : def_pairing) {κ w wb b : ℕ}
    (hW : w ≤ wb) (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b) :
    quadOrderTapeGateCost F κ w ≤ quadNativeDraw b wb := by
  unfold quadOrderTapeGateCost quadNativeDraw
  gcongr

private theorem quadNativeUnit_le (F : def_pairing) {κ b : ℕ}
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b) :
    quadProcessorUnit F κ ≤ quadNativeUnit b := by
  unfold quadProcessorUnit quadNativeUnit
  gcongr

private theorem quadNativeWeight_le (S : SetupPlan C I o) {width b : ℕ} (h : SuffixGateDimensions S width b) :
    SelectorPointerCircuit.weightCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤ quadNativeWeight b := by
  have hDraw := quadNativeDraw_le C.pairing h.tape h.scalar h.gate
  have hUnit := quadNativeUnit_le C.pairing h.scalar h.gate
  unfold SelectorPointerCircuit.weightCost SelectorHonestCircuit.matrixCost SelectorHonestCircuit.columnCost
    quadNativeWeight
  change (5 * quadOrderTapeGateCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I) +
    5 * quadProcessorUnit C.pairing (C.groupIndex I) + 4 * C.pairing.scalarLength (C.groupIndex I)) +
    (3 * quadOrderTapeGateCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I) +
     3 * quadProcessorUnit C.pairing (C.groupIndex I) + 4 + 4 * C.pairing.scalarLength (C.groupIndex I)) ≤ _
  dsimp only
  gcongr <;> exact h.scalar

private theorem quadNativeIncoming_le (S : SetupPlan C I o) {width b : ℕ} (h : SuffixGateDimensions S width b)
    (correct : S.plan.InstructionsCorrect) (mass : S.plan.instructions.publicWorkMass ≤ b)
    (matrix : C.matrixSide I ≤ b) (t : Fin C.levels) :
    SelectorHonestAdvice.incomingEntryCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
      (S.plan.instructions.incoming t) ≤ quadNativeIncoming b := by
  let ins := S.plan.instructions
  let nodes := ins.incoming t
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let budget := quadNativeWeight b + quadNativeDraw b (b + 1) + quadNativeUnit b
  have hNode (node : SelectionInstructions) (hNode : node ∈ nodes) :
      SelectorHonestCircuit.listEntryCost F κ node.matchingCap ell ≤ budget * node.publicWorkMass := by
    have hMatrix : node.matchingCap ≤ C.matrixSide I := by
      unfold nodes InstructionList.incoming at hNode
      cases hPrev : InstructionList.previousLevel t with
      | none => simp [hPrev] at hNode
      | some j => exact SelectorNetwork.selectors_matchCap_le correct j node (by simpa only [hPrev, Option.elim_some] using hNode)
    have hDigit : Bilinear.digitExponent node.matchingCap ≤ b + 1 := by
      unfold Bilinear.digitExponent
      apply Nat.clog_le_of_le_pow
      exact (Nat.add_le_add_right (hMatrix.trans matrix) 1).trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
    have hWeight := quadNativeWeight_le S h
    have hDraw := quadNativeDraw_le F hDigit h.scalar h.gate
    have hUnit := quadNativeUnit_le F h.scalar h.gate
    have hCost : SelectorHonestCircuit.listEntryCost F κ node.matchingCap ell ≤ budget :=
      Nat.add_le_add (Nat.add_le_add hWeight hDraw) hUnit
    have hPositive := node.publicWorkMass_pos (ins.incoming_triples_pos correct.selectors_triples_pos t node hNode)
    exact hCost.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left budget hPositive)
  calc
    _ ≤ (nodes.map (fun node => budget * node.publicWorkMass)).sum := List.sum_le_sum hNode
    _ = budget * (nodes.map SelectionInstructions.publicWorkMass).sum := by
      rw [← List.sum_map_mul_left]
    _ ≤ _ := Nat.mul_le_mul_left _ ((ins.incomingMass_le_publicWorkMass t).trans mass)

private theorem quadNativeEntry_le (S : SetupPlan C I o) {width b : ℕ} (h : SuffixGateDimensions S width b)
    (correct : S.plan.InstructionsCorrect) (mass : S.plan.instructions.publicWorkMass ≤ b)
    (matrix : C.matrixSide I ≤ b) (t : Fin C.levels) :
    OrderHonestState.quadInputEntryGates S t S.nativeQuadReadCost ≤
      quadNativeEntry b (4 * (C.levels + 1) ^ 2) := by
  have hRead := quadNativeWeight_le S h
  have hUnit := quadNativeUnit_le C.pairing h.scalar h.gate
  have hIncoming := quadNativeIncoming_le S h correct mass matrix t
  unfold OrderHonestState.quadInputEntryGates SetupPlan.nativeQuadReadCost
    ProbeSum.scalarCost SelectorPointerCircuit.bitProductScalarCost quadNativeEntry
  dsimp only
  gcongr <;> exact h.scalar

private theorem quadNativePrefix_le (S : SetupPlan C I o) {width b : ℕ} (h : SuffixGateDimensions S width b)
    (correct : S.plan.InstructionsCorrect) (mass : S.plan.instructions.publicWorkMass ≤ b)
    (matrix : C.matrixSide I ≤ b) :
    S.nativeQuadPrefixGates ≤ quadNativePrefix b C.levels (4 * (C.levels + 1) ^ 2) := by
  have pad : wB (C.scalarTapeWidth I) ≤ quadNativePad b := by
    unfold quadNativePad wB ellM
    gcongr
    exact h.tape
  have hCost := quadNativeDraw_le C.pairing h.tape h.scalar h.gate
  have hUnit := quadNativeUnit_le C.pairing h.scalar h.gate
  unfold SetupPlan.nativeQuadPrefixGates quadNativePrefix
  dsimp only
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _ : Fin C.levels, quadNativeEarlier b (4 * (C.levels + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hEntry := quadNativeEntry_le S h correct mass matrix j
        have hu := h.first j
        have hv := h.second j
        have hq := h.columns j
        have hd := h.description
        have hs := h.scalar
        unfold earlierQuadGates quadNativeEarlier quadNativePublicKey quadPublicKeyLength groupMatrixLength
        gcongr <;> exact h.element _
      _ = _ := by simp
  · gcongr

set_option maxHeartbeats 1000000 in
private theorem quadNativeAux_le (S : SetupPlan C I o) {b : ℕ}
    (h : SuffixGateDimensions S (orderFormWidth C I) b)
    (correct : S.plan.InstructionsCorrect) (mass : S.plan.instructions.publicWorkMass ≤ b)
    (matrix : C.matrixSide I ≤ b) (t : Fin C.levels) :
    S.nativeQuadAuxSize t ≤ quadNativeAux b C.levels (4 * (C.levels + 1) ^ 2) := by
  have hEntry := quadNativeEntry_le S h correct mass matrix t
  have hAdvice := quadNativeAdvice_le S h
  have hPrefix := quadNativePrefix_le S h correct mass matrix
  have hDraw := quadNativeDraw_le C.pairing h.form h.scalar h.gate
  have hUnit := quadNativeUnit_le C.pairing h.scalar h.gate
  have hForm : orderFormScalarGates C.pairing (C.groupIndex I) (orderFormWidth C I) ≤
      quadNativeDraw b b + quadNativeUnit b := add_le_add hDraw hUnit
  have hu := h.first t
  have hv := h.second t
  have hq := h.columns t
  have hd := h.description
  have hs := h.scalar
  unfold SetupPlan.nativeQuadAuxSize quadNativeAux quadAuxLength quadFormsLength SetupPlan.nativeQuadAuxGates
    OrderHonestState.quadAuxGateBound
  dsimp only
  gcongr

private theorem quadNativeContinuation_le (S : SetupPlan C I o) {width b suffix out : ℕ}
    (h : SuffixGateDimensions S width b) (t : Fin C.levels)
    (hSuffix : S.orderSuffixGateBound (orderFormWidth C I) (S.orderAfterLevels t) 0 ≤ suffix) :
    S.orderContinuationCircuitSize t out ≤ quadNativeContinuation b C.levels suffix out := by
  have hAdvice := quadNativeAdvice_le S h
  have hWord := quadNativeWord_le C.pairing (h.first t) (h.second t) (h.columns t) h.description h.element
  have hD := h.description
  unfold SetupPlan.orderContinuationCircuitSize quadNativeContinuation SetupPlan.orderContinuationInputWidth
    SetupPlan.orderContinuationGroupAdviceWidth orderLocalResultWidth
  dsimp only
  gcongr

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- One polynomial bounds each auxiliary width, one its size, and one the continuation. -/
theorem exists_nativeQuadReadoutReserves (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ) :
    ∃ advice aux continuation : Polynomial ℕ,
      ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect → ∀ t : Fin C.levels,
      let Y := I.innerY C.generator C.compression C.constants
      S.orderViewInputWidth ≤ advice.eval Y ∧ S.nativeQuadAuxSize t ≤ aux.eval Y ∧
        S.orderContinuationCircuitSize t (viewWidth.eval Y) ≤ continuation.eval Y := by
  by_cases h : ∃ I, C.ValidInstance I
  · obtain ⟨_, shape₀⟩ := h
    have hc := shape₀.2.2.2.2.2.1
    have hfloor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨mass, dm, hMass⟩ := exists_instructionMass_monomial valid hc hfloor hH
    obtain ⟨forms, hForms⟩ := exists_orderFormWidth_poly C valid
    obtain ⟨dims, hDims⟩ := exists_suffixGateDimensions C valid (orderFormWidth C) forms hForms
    obtain ⟨suffix, hSuffix⟩ := exists_orderSuffixGateReserve C valid 0
    let p := dims + monomial dm mass + Polynomial.X ^ C.constants.functionRootDegree
    let levels := Polynomial.C C.levels
    let degree := Polynomial.C (4 * (C.levels + 1) ^ 2)
    refine ⟨quadNativeAdvice p levels, quadNativeAux p levels degree,
      quadNativeContinuation p levels suffix viewWidth, fun I shape o S hPlan correct t => ?_⟩
    let Y := I.innerY C.generator C.compression C.constants
    let b := p.eval Y
    have hb : dims.eval Y ≤ b := by
      simp only [b, p, Polynomial.eval_add]
      omega
    have h0 := hDims I shape S hPlan correct
    have hd : SuffixGateDimensions S (orderFormWidth C I) b :=
      ⟨fun j => (h0.first j).trans hb, fun j => (h0.second j).trans hb,
        fun j => (h0.columns j).trans hb, h0.description.trans hb, fun s => (h0.element s).trans hb,
        h0.scalar.trans hb, h0.gate.trans hb, h0.tape.trans hb, h0.form.trans hb⟩
    have hm : S.plan.instructions.publicWorkMass ≤ b := by
      have h := hMass I shape (C.rows I S.wirings) S.hk
      rw [← hPlan] at h
      change S.plan.instructions.publicWorkMass ≤ mass * Y ^ dm at h
      simp only [b, p, Polynomial.eval_add, Polynomial.eval_monomial]
      exact h.trans (by omega)
    have hg : C.matrixSide I ≤ b := by
      have h := publicWork_matrixSide_le C I shape
      simp only [b, p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
      exact h.trans (Nat.le_add_left _ _)
    have hs : (S.orderAfterLevels t).length ≤ C.levels := by
      simp only [SetupPlan.orderAfterLevels, List.length_drop, List.length_finRange]
      exact Nat.sub_le _ _
    have hSafe := hSuffix I shape S hPlan correct (S.orderAfterLevels t) hs 0 (Nat.zero_le _)
    have hAdvice := quadNativeAdvice_le S hd
    have hAux := quadNativeAux_le S hd correct hm hg t
    have hCont := quadNativeContinuation_le S hd t hSafe (out := viewWidth.eval Y)
    change _ ≤ (quadNativeAdvice p levels).eval Y ∧ _ ≤ (quadNativeAux p levels degree).eval Y ∧
      _ ≤ (quadNativeContinuation p levels suffix viewWidth).eval Y
    simp only [quadNativeAdvice, quadNativeAux, quadNativeContinuation, quadNativePad, quadNativeDraw,
      quadNativeWord, quadNativePublicKey, quadNativeEntry, quadNativePrefix, quadNativeUnit, quadNativeEarlier,
      quadNativeIncoming, quadNativeWeight, levels, degree, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact ⟨hAdvice, hAux, hCont⟩
  · exact ⟨0, 0, 0, fun I shape => (h ⟨I, shape⟩).elim⟩

/-- Bound the auxiliary, comparison and continuation circuits by a shared reserve. -/
theorem exists_nativeQuadReserve (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect → ∀ t : Fin C.levels,
      let Y := I.innerY C.generator C.compression C.constants
      let u := S.plan.firstWidth t
      let v := S.plan.secondWidth t
      let Q := S.plan.columns t
      let F := C.pairing
      let κ := C.groupIndex I
      let ell := C.scalarTapeWidth I
      let cap := S.orderContinuationCircuitSize t (viewWidth.eval Y)
      let a := S.orderViewInputWidth
      let c := S.nativeQuadAuxSize t
      quadOrderResponseReductionSize F κ u v Q a c ell + cap ≤ reserve.eval Y ∧
        quadOrderFirstReductionSize F κ u v Q a c ell + cap ≤ reserve.eval Y ∧
        quadOrderSecondReductionSize F κ u v Q a c ell + cap ≤ reserve.eval Y := by
  obtain ⟨a, c, continuation, hWidths⟩ := exists_nativeQuadReadoutReserves C valid viewWidth
  obtain ⟨localReserve, hLocal⟩ := exists_quadOrderReductionReserve C valid a c
  refine ⟨localReserve + continuation, fun I shape o S hPlan correct t => ?_⟩
  dsimp only
  obtain ⟨ha, hc, hCont⟩ := hWidths I shape S hPlan correct t
  obtain ⟨hResponse, hFirst, hSecond⟩ := hLocal I shape S hPlan correct t _ _ ha hc
  simp only [Polynomial.eval_add]
  exact ⟨Nat.add_le_add hResponse hCont, Nat.add_le_add hFirst hCont, Nat.add_le_add hSecond hCont⟩

end Obfuscation.FE1

end
