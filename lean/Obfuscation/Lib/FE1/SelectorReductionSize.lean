module

public import Obfuscation.Lib.FE1.SelectorReductionDimensions
public import Obfuscation.Lib.FE1.OrderTerminalSize
public import Obfuscation.Lib.FE1.FairWidthCircuit

/-!
Checks a circuit size reserve fixed by the configuration for the selector row reduction,
active quadratic circuit, suffix, readout and bilateral width change.
Outside Lean: Mathlib's polynomial evaluation laws, finite cardinalities,
and natural monotonicity, and Lean's list sum equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

/-- Total size overhead of the selector comparison after the public node is fixed. -/
def SetupPlan.selectorReductionSizeBound (t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) (n : ℕ) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let node := S.SelectorContinuationNode t i
  let count := Fintype.card (SelectorNodeSlot F κ node)
  let row := SelectorRowWidth node.matchingCap (Fin node.matchings)
  S.selectorActiveContinuationSize t i + S.orderContinuationCircuitSize t n +
    selectorRowCircuitSize F κ node.matchingCap (C.scalarTapeWidth I) count
      (Fin node.grids) (Fin node.matchings) +
    (fairWidthCircuitSize F κ row (C.scalarTapeWidth I) (some .two) + c_bilateral_projection F κ 3)

private def selectorUnitMajorant {R : Type*} [Semiring R] (b : R) : R :=
  b + 1024 * (b + 1) ^ 4

private def selectorDrawMajorant {R : Type*} [Semiring R] (b width : R) : R :=
  width + b + (b + width * (22 * (b + 1) + 3))

private def selectorOtherPowerMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let unit := selectorUnitMajorant b
  let draw := selectorDrawMajorant b b
  let matrix := 5 * draw + 5 * unit + 4 * b
  let column := 3 * draw + 3 * unit + 4 + 4 * b
  2 * matrix + 2 * column + 3 * selectorDrawMajorant b (2 * b) + 10 * unit

private def selectorColumnMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let unit := selectorUnitMajorant b
  unit + (selectorDrawMajorant b b + 3 * unit) + b * selectorOtherPowerMajorant b

private def selectorQuadGateFormula {R : Type*} [Semiring R] (u v columns view g : R) : R :=
  let key := 3 * (((2 * v + 2 * u) * (6 * (u * v) + 4) + 6 * (u * v) + 7) * g) + 220 * g
  31 * g + (1 + ((6 + 8 * u + 6 * v) * (3 * g) +
    (columns * 3 * key + (3 + 3 * u + 3 * v) * (3 * g)))) + 4 * (1 + view)

private theorem selectorQuadGateFormula_mono {u v c w g b w' g' : ℕ}
    (hU : u ≤ b) (hV : v ≤ b) (hC : c ≤ b) (hW : w ≤ w') (hG : g ≤ g') :
    selectorQuadGateFormula u v c w g ≤ selectorQuadGateFormula b b b w' g' := by
  dsimp only [selectorQuadGateFormula]
  gcongr

private def selectorQuadGateMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let unit := selectorUnitMajorant b
  let draw := selectorDrawMajorant b b
  let g := unit + (draw + unit) + selectorColumnMajorant b + draw
  selectorQuadGateFormula b b b (orderQuadWordMajorant b) g

private def selectorNodeReadoutMajorant {R : Type*} [Semiring R] (b : R) : R :=
  b + b * b

private def selectorViewMajorant {R : Type*} [Semiring R] (k : ℕ) (b : R) : R :=
  orderPadWordMajorant b + (k : R) * orderQuadWordMajorant b

private def selectorContinuationInputMajorant {R : Type*} [Semiring R] (k : ℕ) (b : R) : R :=
  b + (selectorViewMajorant k b + (1 + orderQuadWordMajorant b))

private def selectorActiveMajorant {R : Type*} [Semiring R] (k : ℕ) (b : R) : R :=
  selectorNodeReadoutMajorant b + 2 * selectorContinuationInputMajorant k b +
    3 * (selectorViewMajorant k b + selectorQuadGateMajorant b + 1)

private def selectorContinuationMajorant {R : Type*} [Semiring R] (k : ℕ) (b width : R) : R :=
  let cap := suffixGateMajorant b k 0
  let view := selectorViewMajorant k b
  selectorContinuationInputMajorant k b + 2 * width +
    3 * ((k : R) * b + (cap + (view * cap + 3) + 4 * width) + 2)

private def selectorRowMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let draw := selectorDrawMajorant b b
  let entry := 4 * draw + 2 * selectorDrawMajorant b (2 * b) + 13 * selectorUnitMajorant b
  (b + (b * 2 * b + b * 1 * b)) + 2 * selectorNodeReadoutMajorant b + 3 * (b * entry + 1)

private def selectorLiftMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let unit := selectorUnitMajorant b
  let entry := 3 * (selectorDrawMajorant b b + 2 * unit) + unit
  let full := b + (b * 2 * b + b * 1 * b)
  let base := b + (3 * 2 * b + 3 * 1 * b)
  base + 2 * full + 3 * (6 * b * entry + 2)

private def selectorProjectionMajorant {R : Type*} [Semiring R] (b : R) : R :=
  b + ((2 * 3 * b + 1 * 3 * b) + (2 * 3 * b + 1 * 3 * b))

private def selectorReductionMajorant {R : Type*} [Semiring R] (k : ℕ) (b width : R) : R :=
  selectorActiveMajorant k b + selectorContinuationMajorant k b width + selectorRowMajorant b +
    (selectorLiftMajorant b + selectorProjectionMajorant b)

variable {S} {b : ℕ} (dims : SuffixGateDimensions S (orderFormWidth C I) b)
include dims

private theorem otherPowerCost_le (node : SelectionInstructions) (hDigit : node.digitWidth ≤ b) :
    SelectorHonestCircuit.honestPowerCost C.pairing (C.groupIndex I) node.matchingCap
      (C.scalarTapeWidth I) ≤ selectorOtherPowerMajorant b := by
  unfold SelectorHonestCircuit.honestPowerCost SelectorHonestCircuit.matrixCost
    SelectorHonestCircuit.columnCost SelectorRowCircuit.drawCharge quadProcessorUnit
    selectorOtherPowerMajorant selectorUnitMajorant selectorDrawMajorant
  dsimp only
  gcongr <;> first | exact dims.gate | exact dims.scalar | exact dims.tape

private theorem selectorColumnCost_le (correct : S.plan.InstructionsCorrect) (t : Fin C.levels) :
    selectorContinuationColumnCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
      (S.plan.instructions.incoming t) ≤ selectorColumnMajorant b := by
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let nodes := S.plan.instructions.incoming t
  have hDims := S.selectorDimensions_le_columns correct t
  have hLen : nodes.length ≤ b := hDims.1.trans (dims.columns t)
  have hCost : (nodes.map fun node => SelectorHonestCircuit.honestPowerCost F κ node.matchingCap ell).sum
      ≤ b * selectorOtherPowerMajorant b := by
    calc
      _ ≤ (nodes.map fun _ => selectorOtherPowerMajorant b).sum :=
        List.sum_le_sum fun node h => otherPowerCost_le dims node ((hDims.2 node h).2.2.trans (dims.columns t))
      _ = nodes.length * selectorOtherPowerMajorant b := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hLen
  unfold selectorContinuationColumnCost selectorPlacedPowerCost SelectorRowCircuit.drawCharge quadProcessorUnit
    selectorColumnMajorant selectorUnitMajorant selectorDrawMajorant
  dsimp only
  gcongr <;> first | exact dims.gate | exact dims.scalar | exact dims.tape

private theorem viewWidth_le : S.orderViewInputWidth ≤ selectorViewMajorant C.levels b :=
  S.orderViewInputWidth_le_majorant dims

private theorem continuationInputWidth_le (t : Fin C.levels) :
    S.orderContinuationInputWidth t ≤ selectorContinuationInputMajorant C.levels b := by
  have hView := viewWidth_le dims
  have hWord := S.quadViewLength_le_majorant dims t
  exact Nat.add_le_add dims.description (Nat.add_le_add hView (Nat.add_le_add_left hWord 1))

private theorem nodeReadoutWidth_le (node : SelectionInstructions) (hCount :
    Fintype.card (SelectorNodeSlot C.pairing (C.groupIndex I) node) ≤ b) :
    selectorNodeReadoutWidth C.pairing (C.groupIndex I) node ≤ selectorNodeReadoutMajorant b :=
  Nat.add_le_add dims.description (Nat.mul_le_mul hCount (dims.element .two))

set_option maxHeartbeats 1000000 in
private theorem activeGates_le (correct : S.plan.InstructionsCorrect) (t : Fin C.levels) :
    S.selectorActiveContinuationGates t ≤ selectorViewMajorant C.levels b + selectorQuadGateMajorant b := by
  let F := C.pairing
  let κ := C.groupIndex I
  have hColumn := selectorColumnCost_le dims correct t
  have hView := viewWidth_le dims
  have hWord := S.quadViewLength_le_majorant dims t
  have hUnit : quadProcessorUnit F κ ≤ selectorUnitMajorant b := by
    unfold quadProcessorUnit selectorUnitMajorant
    gcongr <;> first | exact dims.gate | exact dims.scalar
  have hDraw (w : ℕ) (fits : w ≤ b) : reshareDrawCost F κ w ≤ selectorDrawMajorant b b := by
    unfold reshareDrawCost selectorDrawMajorant
    gcongr <;> first | exact dims.gate | exact dims.scalar
  have hForm : orderFormScalarGates F κ (orderFormWidth C I) ≤
      selectorDrawMajorant b b + selectorUnitMajorant b :=
    Nat.add_le_add (hDraw _ dims.form) hUnit
  have hG := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hUnit hForm) hColumn) (hDraw _ dims.tape)
  have hGates := selectorQuadGateFormula_mono (dims.first t) (dims.second t) (dims.columns t) hWord hG
  exact Nat.add_le_add hView hGates


set_option maxHeartbeats 1000000 in
private theorem activeSize_le (correct : S.plan.InstructionsCorrect) (t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) :
    S.selectorActiveContinuationSize t i ≤ selectorActiveMajorant C.levels b := by
  let node := S.SelectorContinuationNode t i
  have hCount := ((S.selectorDimensions_le_columns correct t).2 node
    (List.get_mem _ i)).1.trans (dims.columns t)
  exact Nat.add_le_add (Nat.add_le_add (nodeReadoutWidth_le dims node hCount)
    (Nat.mul_le_mul_left 2 (continuationInputWidth_le dims t)))
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (activeGates_le dims correct t) 1))

set_option maxHeartbeats 1000000 in
private theorem continuationSize_le (t : Fin C.levels) (width : ℕ) :
    S.orderContinuationCircuitSize t width ≤ selectorContinuationMajorant C.levels b width := by
  have hLen : (S.orderAfterLevels t).length ≤ C.levels := by
    rw [SetupPlan.orderAfterLevels, List.length_drop, List.length_finRange]
    exact Nat.sub_le ..
  have hCap := (S.orderSuffixGateBound_le_majorant dims (S.orderAfterLevels t) (cap := 0)).trans
    (suffixGateMajorant_levels_mono b 0 hLen)
  have hView := viewWidth_le dims
  have hInput := continuationInputWidth_le dims t
  unfold SetupPlan.orderContinuationCircuitSize selectorContinuationMajorant
  dsimp only [Nat.cast_id, SetupPlan.orderContinuationGroupAdviceWidth]
  gcongr
  exact dims.description

set_option maxHeartbeats 1000000 in
private theorem selectorRowSize_le (node : SelectionInstructions)
    (hCount : Fintype.card (SelectorNodeSlot C.pairing (C.groupIndex I) node) ≤ b)
    (hRow : SelectorRowWidth node.matchingCap (Fin node.matchings) ≤ b)
    (hDigit : node.digitWidth ≤ b) :
    selectorRowCircuitSize C.pairing (C.groupIndex I) node.matchingCap (C.scalarTapeWidth I)
      (Fintype.card (SelectorNodeSlot C.pairing (C.groupIndex I) node)) (Fin node.grids) (Fin node.matchings) ≤
      selectorRowMajorant b := by
  have hReadout := nodeReadoutWidth_le dims node hCount
  unfold selectorRowCircuitSize mddhLength groupMatrixLength SourceSide.groupSide
    SelectorRowCircuit.entryCharge SelectorRowCircuit.drawCharge quadProcessorUnit
    selectorRowMajorant selectorDrawMajorant selectorUnitMajorant
  dsimp only
  gcongr <;> first | exact dims.description | exact dims.element .two | exact dims.gate |
    exact dims.scalar | exact dims.tape

set_option maxHeartbeats 750000 in
private theorem liftSize_le {w : ℕ} (hRow : w ≤ b) :
    fairWidthCircuitSize C.pairing (C.groupIndex I) w (C.scalarTapeWidth I) (some .two) ≤
      selectorLiftMajorant b := by
  let F := C.pairing
  let κ := C.groupIndex I
  have hLength (u v : ℕ) (h : u ≤ v) :
      widthChallengeLength F κ u (some .two) ≤ b + (v * 2 * b + v * 1 * b) := by
    exact Nat.add_le_add dims.description
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right 2 h) (dims.element .two))
        (Nat.mul_le_mul (Nat.mul_le_mul_right 1 h) (dims.element .two)))
  have hUnit : quadProcessorUnit F κ ≤ selectorUnitMajorant b := by
    exact Nat.add_le_add dims.gate (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right dims.scalar 1) 4))
  have hDraw : quadOrderTapeGateCost F κ (C.scalarTapeWidth I) ≤ selectorDrawMajorant b b := by
    have width := Nat.add_le_add_right (Nat.mul_le_mul_left 22 (Nat.add_le_add_right dims.scalar 1)) 3
    exact Nat.add_le_add (Nat.add_le_add dims.tape dims.gate)
      (Nat.add_le_add dims.scalar (Nat.mul_le_mul dims.tape width))
  have hEntry : fairWidthEntryGates F κ (C.scalarTapeWidth I) ≤
      3 * (selectorDrawMajorant b b + 2 * selectorUnitMajorant b) + selectorUnitMajorant b :=
    Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.add_le_add hDraw (Nat.mul_le_mul_left 2 hUnit))) hUnit
  exact Nat.add_le_add
    (Nat.add_le_add (hLength 3 3 le_rfl) (Nat.mul_le_mul_left 2 (hLength w b hRow)))
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hRow) hEntry) 2))

private theorem projectionSize_le :
    c_bilateral_projection C.pairing (C.groupIndex I) 3 ≤ selectorProjectionMajorant b := by
  unfold c_bilateral_projection bilateralRowLength groupMatrixLength selectorProjectionMajorant
  gcongr <;> first | exact dims.description | exact dims.element _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem selectorReductionSize_le (correct : S.plan.InstructionsCorrect) (t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) (n : ℕ) :
    S.selectorReductionSizeBound t i n ≤ selectorReductionMajorant C.levels b n := by
  let node := S.SelectorContinuationNode t i
  obtain ⟨count, row, digit⟩ := (S.selectorDimensions_le_columns correct t).2 node (List.get_mem _ i)
  unfold SetupPlan.selectorReductionSizeBound selectorReductionMajorant
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (activeSize_le dims correct t i)
    (continuationSize_le dims t n)) (selectorRowSize_le dims node (count.trans (dims.columns t))
      (row.trans (dims.columns t)) (digit.trans (dims.columns t))))
    (Nat.add_le_add (liftSize_le dims (row.trans (dims.columns t))) (projectionSize_le dims))

omit dims

set_option maxRecDepth 4000 in
private theorem eval_selectorReductionMajorant (Y k : ℕ) (b width : Polynomial ℕ) :
    (selectorReductionMajorant k b width).eval Y =
      selectorReductionMajorant k (b.eval Y) (width.eval Y) := by
  simp only [selectorReductionMajorant, selectorActiveMajorant, selectorContinuationMajorant,
    selectorContinuationInputMajorant, selectorViewMajorant, selectorNodeReadoutMajorant,
    selectorQuadGateMajorant, selectorQuadGateFormula, selectorRowMajorant, selectorLiftMajorant, selectorProjectionMajorant,
    selectorOtherPowerMajorant, selectorColumnMajorant, selectorUnitMajorant, selectorDrawMajorant,
    orderPadWordMajorant, orderQuadWordMajorant, eval_suffixGateMajorant, eval_add, eval_mul, eval_pow,
    eval_natCast, eval_ofNat, eval_zero, eval_one, Nat.cast_id]

set_option maxRecDepth 4000 in
/-- Choose one size reserve before the instance, selector, advice, or test. -/
theorem exists_selectorReductionReserve (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
        ∀ (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length),
          S.selectorReductionSizeBound t i (viewWidth.eval (I.innerY C.generator C.compression C.constants)) ≤
            reserve.eval (I.innerY C.generator C.compression C.constants) := by
  obtain ⟨coeff, hCoeff⟩ := exists_orderFormWidth_poly C valid
  obtain ⟨dimReserve, hDims⟩ := exists_suffixGateDimensions C valid (orderFormWidth C) coeff hCoeff
  refine ⟨selectorReductionMajorant C.levels dimReserve viewWidth, fun I shape o S hPlan hCorrect t i => ?_⟩
  rw [eval_selectorReductionMajorant]
  exact selectorReductionSize_le (hDims I shape S hPlan hCorrect) hCorrect t i _

end Obfuscation.FE1

end
