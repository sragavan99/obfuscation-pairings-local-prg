module

public import Obfuscation.Lib.FE1.OrderTerminalCircuit
public import Obfuscation.Lib.FE1.OrderSuffixSize
public import Obfuscation.Lib.FE1.OrderFormWidthBound

/-!
Checks a configuration-fixed polynomial for the terminal continuation's
circuit size, including the description advice and native view readout.
Outside Lean: Mathlib's polynomial evaluation laws, finite sums and natural
number monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

/-- Uniform word lengths for one quadratic level. -/
def orderQuadWordMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let pk := b + (2 * 3 * b +
    (2 * (2 * b + 2 * b) * b + (2 * b * b + (2 * b * b + 2 * b * b))))
  let ct := 3 * b + (b * b + ((2 * b + 2 * b) * b + b * b))
  pk + (b * 3 * b + ct)

def orderPadWordMajorant {R : Type*} [Semiring R] (b : R) : R :=
  2 * (6 * 32 * (2 * b + 1)) * b

theorem SetupPlan.quadViewLength_le_majorant {b : ℕ}
    (dims : SuffixGateDimensions S (orderFormWidth C I) b) (t : Fin C.levels) :
    quadViewLength C.pairing (C.groupIndex I) (S.plan.firstWidth t)
      (S.plan.secondWidth t) (S.plan.columns t) ≤ orderQuadWordMajorant b := by
  dsimp only [orderQuadWordMajorant, quadViewLength, quadPublicKeyLength,
    quadCiphertextLength, groupMatrixLength]
  gcongr <;> first | exact dims.description | exact dims.first t | exact dims.second t |
    exact dims.columns t | exact dims.element _

theorem SetupPlan.orderViewInputWidth_le_majorant {b : ℕ}
    (dims : SuffixGateDimensions S (orderFormWidth C I) b) :
    S.orderViewInputWidth ≤ orderPadWordMajorant b + C.levels * orderQuadWordMajorant b := by
  rw [S.orderViewInputWidth_eq]
  apply Nat.add_le_add
  · have hPad : wB (C.scalarTapeWidth I) ≤ 6 * 32 * (2 * b + 1) :=
      Nat.mul_le_mul_left (6 * 32) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 dims.tape) 1)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPad) (dims.element .two)
  · calc
      _ ≤ ∑ _ : Fin C.levels, orderQuadWordMajorant b :=
        Finset.sum_le_sum fun t _ => S.quadViewLength_le_majorant dims t
      _ = _ := by simp

set_option maxHeartbeats 1000000 in
private theorem rootInputWidth_le_majorant {b : ℕ}
    (dims : SuffixGateDimensions S (orderFormWidth C I) b) :
    rootOrderInputWidth C I ≤ b + (orderPadWordMajorant b + b * b) := by
  have hCols : C.rootColumns I ≤ b := by
    change S.plan.columns S.rootLevel ≤ b
    exact dims.columns S.rootLevel
  have hPad : wB (C.scalarTapeWidth I) ≤ 6 * 32 * (2 * b + 1) :=
    Nat.mul_le_mul_left (6 * 32) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 dims.tape) 1)
  have hMatrix : groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) ≤
      orderPadWordMajorant b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPad) (dims.element .two)
  exact Nat.add_le_add dims.description
    (Nat.add_le_add hMatrix (Nat.mul_le_mul hCols (dims.element .two)))


private theorem rootGateBound_succ_le_step :
    S.orderRootGateBound + 1 ≤ S.orderSuffixStepGateBound (orderFormWidth C I) S.rootLevel 0 := by
  unfold SetupPlan.orderRootGateBound SetupPlan.orderSuffixStepGateBound
  dsimp only
  let F := C.pairing
  let κ := C.groupIndex I
  let w := C.scalarTapeWidth I
  let unit := quadProcessorUnit F κ + orderFormScalarGates F κ (orderFormWidth C I)
  have hCost : unit + reshareDrawCost F κ w ≤ unit + selectorSuffixPowerCost F κ w 0 + reshareDrawCost F κ w := by
    omega
  have hMono : quadSimulatorGates F κ (S.plan.firstWidth S.rootLevel) (S.plan.secondWidth S.rootLevel)
      (S.plan.columns S.rootLevel) (unit + reshareDrawCost F κ w) ≤
    quadSimulatorGates F κ (S.plan.firstWidth S.rootLevel) (S.plan.secondWidth S.rootLevel)
      (S.plan.columns S.rootLevel) (unit + selectorSuffixPowerCost F κ w 0 + reshareDrawCost F κ w) := by
    dsimp only [quadSimulatorGates, quadSimulatorKeyGates]
    gcongr
  change quadSimulatorGates F κ _ _ _ (unit + reshareDrawCost F κ w) + 1 ≤
    0 + 4 + quadSimulatorGates F κ _ _ _ (unit + selectorSuffixPowerCost F κ w 0 + reshareDrawCost F κ w)
  omega

/-- The whole terminal cost is polynomial in the public dimensions and output width. -/
private def orderTerminalSizeMajorant {R : Type*} [Semiring R] (levels : ℕ) (b width : R) : R :=
  let states := suffixGateMajorant b levels (suffixStepMajorant b 0)
  let input := b + (orderPadWordMajorant b + b * b)
  let view := orderPadWordMajorant b + (levels : R) * orderQuadWordMajorant b
  let gates := (levels : R) * b + (states + (view * states + 3) + 4 * width + 1)
  input + 2 * width + 3 * (gates + 1)

set_option maxHeartbeats 1000000 in
private theorem orderTerminalCircuitSize_le_majorant {b width : ℕ}
    (dims : SuffixGateDimensions S (orderFormWidth C I) b) :
    S.orderTerminalCircuitSize width ≤ orderTerminalSizeMajorant C.levels b width := by
  have initial : S.orderRootGateBound + 1 ≤ suffixStepMajorant b 0 :=
    (rootGateBound_succ_le_step S).trans (S.orderSuffixStepGateBound_le_majorant dims S.rootLevel)
  have len : S.orderLaterLevels.length ≤ C.levels := by
    rw [SetupPlan.orderLaterLevels, List.length_drop, List.length_finRange]
    exact Nat.sub_le ..
  have hState : S.orderTerminalStateGates ≤ suffixGateMajorant b C.levels (suffixStepMajorant b 0) := by
    unfold SetupPlan.orderTerminalStateGates
    exact (S.orderSuffixGateBound_le_majorant dims S.orderLaterLevels).trans
      ((suffixGateMajorant_mono _ le_rfl initial).trans (suffixGateMajorant_levels_mono _ _ len))
  have hInput := rootInputWidth_le_majorant S dims
  have hView := S.orderViewInputWidth_le_majorant dims
  unfold SetupPlan.orderTerminalCircuitSize SetupPlan.orderTerminalGates orderTerminalSizeMajorant
  dsimp only [Nat.cast_id]
  gcongr
  exact dims.description

private theorem eval_orderTerminalSizeMajorant (Y k : ℕ) (b width : Polynomial ℕ) :
    (orderTerminalSizeMajorant k b width).eval Y = orderTerminalSizeMajorant k (b.eval Y) (width.eval Y) := by
  simp only [orderTerminalSizeMajorant, eval_suffixGateMajorant, suffixStepMajorant, orderPadWordMajorant,
    orderQuadWordMajorant, eval_add, eval_mul, eval_pow, eval_natCast, eval_ofNat, eval_zero, eval_one,
    Nat.cast_id]

set_option maxRecDepth 4000 in
/-- The size polynomial is chosen before the instance, group descriptions or circuit class. -/
theorem exists_orderTerminalSizeReserve (C : Configuration) (valid : C.Valid) (width : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
        S.orderTerminalCircuitSize (width.eval (I.innerY C.generator C.compression C.constants)) ≤
          reserve.eval (I.innerY C.generator C.compression C.constants) := by
  obtain ⟨forms, hForms⟩ := exists_orderFormWidth_poly C valid
  obtain ⟨dims, hDims⟩ := exists_suffixGateDimensions C valid (orderFormWidth C) forms hForms
  refine ⟨orderTerminalSizeMajorant C.levels dims width, fun I shape o S hPlan hCorrect => ?_⟩
  rw [eval_orderTerminalSizeMajorant]
  exact orderTerminalCircuitSize_le_majorant S (hDims I shape S hPlan hCorrect)

end Obfuscation.FE1

end
