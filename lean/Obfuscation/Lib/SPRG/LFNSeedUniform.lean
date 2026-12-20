module

public import Obfuscation.Lib.SPRG.LFNSeedEvaluation
public import Obfuscation.Lib.SPRG.LFNIndexGeometry
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial

/-!
Outside Lean: cslib-frontier's `Computability.Machines.Turing.MultiTape.Complexity.PolyTime`
modules `Nat.Factorial` (`binary_factorial`), `Nat.Binary` (`binary_two_pow`, `binary_sum`),
`Nat.BinaryDiv` (`binary_div'`), `Nat` (`binary_testBit`) and `List` (`mapWithInput`).
`CslibFrontier.Computability.Circuit.Encoding.Basic` supplies `Circuit.code_wiring_eq_map`,
and `CslibFrontier.Computability.Circuit.Boolean.EvaluationTime` supplies
`computableInPolyTime_evalCircuitOutputs` and `evalCircuitOutputs_code`.
The small-length budget uses `Mathlib.Analysis.SpecialFunctions.Log.Base`
(`Real.le_logb_iff_rpow_le`) and monotonicity of natural powers.

The exact integer thresholds and the gate and output lists print in polynomial
time from the unary native length.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNSeed

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem
open Obfuscation.SPRG.LFNIndex (computable_scaleBase computable_scaleLog computable_side
  computable_dimension computable_active)
open scoped BigOperators

private theorem computable_coordinateLength (A : ℕ) :
    ComputableInPolyTime (coordinateLength A) encUnary encUnary :=
  unary_mul' (const 2) (computable_scaleLog A)

private theorem computable_bucketCount (A : ℕ) :
    ComputableInPolyTime (bucketCount A) encUnary encUnary :=
  (unary_pow (A - 2)).comp (computable_scaleBase A)

private theorem computable_thresholdLength (A : ℕ) :
    ComputableInPolyTime (thresholdLength A) encUnary encUnary :=
  unary_mul' (const (4 * A)) (computable_scaleLog A)

private theorem computable_bucketTapeLength (A : ℕ) :
    ComputableInPolyTime (bucketTapeLength A) encUnary encUnary :=
  unary_add' (computable_thresholdLength A)
    (unary_mul' (const (2 * A)) (computable_coordinateLength A))

private theorem computable_comparisonGateCount (A : ℕ) :
    ComputableInPolyTime (comparisonGateCount A) encUnary encUnary :=
  unary_mul' (unary_mul' (computable_bucketCount A) (const A)) (computable_thresholdLength A)

private theorem computable_decoderCount (A : ℕ) :
    ComputableInPolyTime (decoderCount A) encUnary encUnary :=
  unary_mul' (unary_mul' (unary_mul' (computable_bucketCount A) (const A)) (const 2))
    (computable_side A)

private theorem computable_decoderWidth (A : ℕ) :
    ComputableInPolyTime (decoderWidth A) encUnary encUnary :=
  unary_mul' (const 2) (computable_coordinateLength A)

private theorem computable_decoderGateCount (A : ℕ) :
    ComputableInPolyTime (decoderGateCount A) encUnary encUnary :=
  unary_mul' (computable_decoderCount A) (computable_decoderWidth A)

private theorem computable_thresholdWeight {α : Type} {enc : α ↪ List Bool}
    {m v : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => thresholdWeight A (m a) (v a)) enc encNat :=
  binary_mul' (binary_div' (const A.factorial) (binary_factorial.comp hv))
    (binary_pow' (unary_to_binary.comp ((computable_scaleBase A).comp hm))
      (unary_mul' (const 8) (unary_sub' (const A) hv)))

private theorem sumWeights (A m n : ℕ) :
    ((List.range n).map (thresholdWeight A m)).sum = ∑ i ∈ Finset.range n, thresholdWeight A m i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private theorem computable_thresholdSum {α : Type} {enc : α ↪ List Bool}
    {m j : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => thresholdSum A (m a) (j a)) enc encNat :=
  (binary_sum.comp
    (mapWithInput (range.comp (unary_add' hj (const 1)))
      (computable_thresholdWeight A (hm.comp (fst enc encUnary)) (snd enc encUnary)))).of_enc_eq
    (fun a => congrArg encNat (sumWeights A (m a) (j a + 1)).symm)

private theorem computable_threshold {α : Type} {enc : α ↪ List Bool}
    {m j : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => threshold A (m a) (j a)) enc encNat :=
  binary_div' (binary_mul' (binary_two_pow.comp ((computable_thresholdLength A).comp hm))
    (computable_thresholdSum A hm hj)) (computable_thresholdSum A hm (const A))

private theorem computable_bucketTapeStart {α : Type} {enc : α ↪ List Bool}
    {m b : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun a => bucketTapeStart A (m a) (b a)) enc encUnary :=
  unary_add' ((computable_dimension A).comp hm)
    (unary_mul' hb ((computable_bucketTapeLength A).comp hm))

private theorem computable_comparisonWire {α : Type} {enc : α ↪ List Bool}
    {m b h j : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => comparisonWire A (m a) (b a) (h a) (j a)) enc encUnary := by
  have hc := unary_add' (unary_mul' hb (const A)) hh
  have hWire := unary_add' (unary_add' (unary_add' hm (const 2))
    (unary_mul' hc ((computable_thresholdLength A).comp hm))) (unary_sub' hj (const 1))
  simpa only [comparisonWire, decide_eq_true_eq, Function.comp_apply] using
    (hj.decide_eq' (const 0)).ite' (unary_add' hm (const 1)) hWire

private theorem computable_comparisonGate (A : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => comparisonGate A p.1 p.2) (encProd encUnary encUnary)
      (Circuit.encGate Boolean.encOp) := by
  have hm := fst encUnary encUnary
  have hj := snd encUnary encUnary
  have hu := (computable_thresholdLength A).comp hm
  have hc := unary_div' hj hu
  have hb := unary_div' hc (const A)
  have hh := unary_mod' hc (const A)
  have hbit := unary_mod' hj hu
  have hOp := (binary_testBit (computable_threshold A hm hh) hbit).ite'
    (const (encOut := Boolean.encOp) Boolean.Op.and) (const Boolean.Op.or)
  have hX := unary_to_binary.comp (unary_add' (computable_bucketTapeStart A hm hb) hbit)
  have hY := unary_to_binary.comp (computable_comparisonWire A hm hb hh hbit)
  exact hOp.prod (cons' hX (cons' hY (const [])))

private theorem computable_decoderPair {α : Type} {enc : α ↪ List Bool}
    {m slot : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime slot enc encUnary) :
    ComputableInPolyTime (fun a => slot a / side A (m a) / 2) enc encUnary :=
  unary_div' (unary_div' hs ((computable_side A).comp hm)) (const 2)

private theorem computable_decoderColumn {α : Type} {enc : α ↪ List Bool}
    {m slot : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime slot enc encUnary) :
    ComputableInPolyTime (fun a => decoderColumn A (m a) (slot a)) enc encBool :=
  (unary_mod' (unary_div' hs ((computable_side A).comp hm)) (const 2)).decide_eq' (const 1)

private theorem computable_coordinateTapeStart {α : Type} {enc : α ↪ List Bool}
    {m b h : α → ℕ} {column : α → Bool} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hc : ComputableInPolyTime column enc encBool) :
    ComputableInPolyTime (fun a => coordinateTapeStart A (m a) (b a) (h a) (column a))
      enc encUnary :=
  unary_add' (unary_add' (computable_bucketTapeStart A hm hb)
    ((computable_thresholdLength A).comp hm))
    (unary_mul' (unary_add' (unary_mul' (const 2) hh) (bool_toUnary.comp hc))
      ((computable_coordinateLength A).comp hm))

private theorem computable_decoderBase {α : Type} {enc : α ↪ List Bool}
    {m slot : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime slot enc encUnary) :
    ComputableInPolyTime (fun a => decoderBase A (m a) (slot a)) enc encUnary :=
  unary_add' (unary_add' (unary_add' hm (const 2)) ((computable_comparisonGateCount A).comp hm))
    (unary_mul' hs ((computable_decoderWidth A).comp hm))

private theorem computable_decoderWire {α : Type} {enc : α ↪ List Bool}
    {m slot j : α → ℕ} (A : ℕ) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime slot enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => decoderWire A (m a) (slot a) (j a)) enc encUnary := by
  have hp := computable_decoderPair A hm hs
  have hb := unary_div' hp (const A)
  have hh := unary_mod' hp (const A)
  have hEnable := computable_comparisonWire A hm hb hh ((computable_thresholdLength A).comp hm)
  have hWire := unary_add' (computable_decoderBase A hm hs)
    (unary_sub' (unary_mul' (const 2) hj) (const 1))
  simpa only [decoderWire, decoderBucket, decoderHit, decide_eq_true_eq, Function.comp_apply] using
    (hj.decide_eq' (const 0)).ite' hEnable hWire

private theorem computable_decoderGate (A : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => decoderGate A p.1 p.2) (encProd encUnary encUnary)
      (Circuit.encGate Boolean.encOp) := by
  have hm := fst encUnary encUnary
  have hj := snd encUnary encUnary
  have hWidth := (computable_decoderWidth A).comp hm
  have hSlot := unary_div' hj hWidth
  have hPosition := unary_mod' hj hWidth
  have hBit := unary_div' hPosition (const 2)
  have hPhase := unary_mod' hPosition (const 2)
  have hPair := computable_decoderPair A hm hSlot
  have hBucket := unary_div' hPair (const A)
  have hHit := unary_mod' hPair (const A)
  have hColumn := computable_decoderColumn A hm hSlot
  have hCoordinate := unary_mod' hSlot ((computable_side A).comp hm)
  have hCoin := unary_add' (computable_coordinateTapeStart A hm hBucket hHit hColumn) hBit
  have hNeg := unary_add' (computable_decoderBase A hm hSlot) (unary_mul' (const 2) hBit)
  have hLiteral := (unary_testBit' hCoordinate hBit).ite' hCoin hNeg
  have hPrev := computable_decoderWire A hm hSlot hBit
  have hNot := (const (encOut := Boolean.encOp) Boolean.Op.not).prod
    (cons' (unary_to_binary.comp hCoin) (const []))
  have hAnd := (const (encOut := Boolean.encOp) Boolean.Op.and).prod
    (cons' (unary_to_binary.comp hPrev) (cons' (unary_to_binary.comp hLiteral) (const [])))
  refine ((hPhase.decide_eq' (const 0)).ite' hNot hAnd).of_enc_eq ?_
  intro p
  apply congrArg (encProd Boolean.encOp (encList encNat))
  simp only [decoderGate, decoderGateAt, decoderBucket, decoderHit, decoderCoordinate,
    decide_eq_true_eq, Function.comp_apply]
  split <;> simp_all
  split <;> simp_all

private theorem computable_outputWire (A : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => outputWire A p.1 p.2) (encProd encUnary encUnary)
      encNat := by
  have hm := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have hn := (computable_dimension A).comp hm
  have hSlot := unary_sub' hi hn
  have hDecoded := computable_decoderWire A hm hSlot ((computable_coordinateLength A).comp hm)
  apply unary_to_binary.comp
  simpa only [outputWire, decide_eq_true_eq, Function.comp_apply] using
    (unary_lt' hi hn).ite' hi ((unary_lt' hSlot ((computable_decoderCount A).comp hm)).ite' hDecoded hm)

private theorem computable_activeCode (A : ℕ) :
    ComputableInPolyTime (activeCode A) encUnary Boolean.encCode := by
  have hCompare := mapWithInput (range.comp (computable_comparisonGateCount A))
    (computable_comparisonGate A)
  have hDecoder := mapWithInput (range.comp (computable_decoderGateCount A))
    (computable_decoderGate A)
  have hGates := listAppend' (listAppend' (const constantGates) hCompare) hDecoder
  exact hGates.prod (mapWithInput range (computable_outputWire A))

def samplerCode (A m : ℕ) : CircuitCode :=
  if lfnActivityOnset A ≤ m then activeCode A m else Compiler.wiresCode 0 m

theorem sampler_code (A : ℕ) (hA : 14 ≤ A) (m : ℕ) :
    (sampler A hA m).circuit.code = samplerCode A m := by
  by_cases ha : lfnActivityOnset A ≤ m
  · rw [sampler_circuit_active hA ha]
    change (activeCircuit hA ha).code = samplerCode A m
    rw [activeCircuit_code, samplerCode, ite_eq_left ha]
  · rw [sampler_circuit_inactive hA (Nat.lt_of_not_ge ha), samplerCode, ite_eq_right ha]
    exact Circuit.code_wiring_eq_map (fun _ => rfl)

theorem samplerCode_poly (A : ℕ) : ComputableInPolyTime (samplerCode A) encUnary Boolean.encCode := by
  change ComputableInPolyTime (fun m : ℕ => if lfnActivityOnset A ≤ m then activeCode A m
    else Compiler.wiresCode 0 m) encUnary Boolean.encCode
  simpa only [decide_eq_true_eq] using
    (computable_active A).ite' (computable_activeCode A)
      (Compiler.computable_wiresCode (const 0) (id' (encIn := encUnary)))

theorem sampler_printer (A : ℕ) (hA : 14 ≤ A) :
    ComputableInPolyTime (fun m : ℕ => samplerWord (sampler A hA m)) encUnary encBits := by
  have hCode := Compiler.computable_projectCodeWord.comp (samplerCode_poly A)
  have hUnary : ComputableInPolyTime (fun m : ℕ => encUnary m) encUnary encBits :=
    of_eq fun _ => rfl
  refine (cons' (const (encUnary (framedWidth 0))) (cons' hUnary (cons' hCode (const [])))).of_enc_eq ?_
  intro m
  change encList encBits [encUnary (framedWidth 0), encUnary m,
    Circuit.encCode circuitGateEncoding (sampler A hA m).circuit.code] =
    encList encBits [encUnary (framedWidth 0), encUnary m,
      Circuit.encCode circuitGateEncoding (samplerCode A m)]
  rw [sampler_code]

def runWord (A : ℕ) (p : ℕ × List Bool × List Bool) : List Bool :=
  evalCircuitOutputs (samplerCode A p.1) p.2.2

theorem runWord_poly (A : ℕ) :
    ComputableInPolyTime (runWord A) (encProd encUnary (encProd encBits encBits)) encBits :=
  computableInPolyTime_evalCircuitOutputs ((samplerCode_poly A).comp (fst _ _))
    ((snd encBits encBits).comp (snd _ _))

theorem runWord_eq (A : ℕ) (hA : 14 ≤ A) (m : ℕ)
    (p : List Bool) (v : def_bits (framedWidth 0)) (tape : def_bits m) :
    runWord A (m, p, List.ofFn tape) = List.ofFn ((sampler A hA m).run v tape) := by
  have hv : List.ofFn v = [] := List.eq_nil_of_length_eq_zero (by simp [emptyPublicWidth])
  have hInput : List.ofFn (bitsAppend v tape) = List.ofFn tape := by
    rw [List.ofFn_fin_append, hv, List.nil_append]
  change evalCircuitOutputs (samplerCode A m) (List.ofFn tape) =
    List.ofFn (evalCircuit (n := framedWidth 0 + m) (sampler A hA m).circuit (bitsAppend v tape))
  rw [← sampler_code A hA m, ← hInput]
  exact evalCircuitOutputs_code (sampler A hA m).circuit (bitsAppend v tape)

theorem sampler_cost (A : ℕ) (hA : 14 ≤ A) {m : ℕ} (hm : 0 < m) :
    let budget := (m : ℝ) * Real.logb 2 ((m : ℝ) + 2) ^ 4
    (m : ℝ) ≤ budget ∧ (circuitSize (sampler A hA m).circuit : ℝ) ≤ budget := by
  let logSize := Real.logb 2 ((m : ℝ) + 2)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hLog : (1 : ℝ) ≤ logSize :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 (by norm_num)
  have hPower : (1 : ℝ) ≤ logSize ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one hLog 4
  have hBudget : (m : ℝ) ≤ (m : ℝ) * logSize ^ 4 :=
    le_mul_of_one_le_right (by positivity) hPower
  refine ⟨hBudget, ?_⟩
  change _ ≤ (m : ℝ) * logSize ^ 4
  by_cases hTwo : 2 ≤ m
  · have hTwoR : (2 : ℝ) ≤ m := by exact_mod_cast hTwo
    have hLogTwo : (2 : ℝ) ≤ logSize :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2
        (by norm_num [Real.rpow_two]; linarith)
    have hPowerTwo : (16 : ℝ) ≤ logSize ^ 4 := calc
      _ = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hLogTwo 4
    calc
      _ ≤ 4 * (m : ℝ) + 2 := by exact_mod_cast sampler_size A hA m
      _ ≤ 16 * (m : ℝ) := by linarith
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hPowerTwo (by positivity : 0 ≤ (m : ℝ))
  · have hmOne : m = 1 := by omega
    have ha : m < lfnActivityOnset A := by
      rw [hmOne]
      unfold lfnActivityOnset
      change 2 ^ 0 < 2 ^ ((2 * A + 3) * (A + 1))
      exact Nat.pow_lt_pow_right (by decide) (by positivity)
    rw [sampler_circuit_inactive hA ha]
    change (circuitSize (copySeed m).circuit : ℝ) ≤ _
    rw [copySeed_size]
    have hLogThree : (3 : ℝ) ≤ logSize ^ 3 := copySeed_log_bound m hm
    have hLogFour : (3 : ℝ) ≤ logSize ^ 4 := by
      rw [pow_succ]
      exact hLogThree.trans (le_mul_of_one_le_right (by positivity) hLog)
    push_cast
    rw [mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left hLogFour (by positivity)

end Obfuscation.SPRG.LFNSeed

end
