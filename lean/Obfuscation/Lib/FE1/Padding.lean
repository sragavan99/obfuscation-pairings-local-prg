module

public import Obfuscation.Defs.FE1.Padded
public import Obfuscation.Lib.CircuitSize
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import CslibFrontier.Foundations.Data.BitString.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Outside Lean: cslib Circuit.eval_append and Circuit.code_injective,
cslib-frontier BitString.ofList_take, BitString.ofFn_ofList and
BitString.val_equivFin_testBit, and Mathlib's Nat.floor_le,
Nat.lt_floor_add_one, Nat.le_pow_clog and Real.one_le_rpow.

The native circuit size, the two sets of extra ports, the output wires,
and one shared zero together cost at most 4B+1.
After the exact port charge, every remaining gap of at least two can be
filled with gates that preserve every output.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

theorem length_padFunctionalKey (bound : ℕ) (word : List Bool) :
    (padFunctionalKey bound word).length = paddedFunctionalKeyWidth bound := by
  simp [padFunctionalKey, paddedFunctionalKeyWidth, Nat.add_comm]

private theorem readFixed_append {width : ℕ} (field : def_bits width) (tail : List Bool) :
    WordParser.readFixed width (List.ofFn field ++ tail) = some (field, tail) := by
  unfold WordParser.readFixed
  rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  simp

theorem read_padFunctionalKey {bound : ℕ} {word : List Bool} (fits : word.length ≤ bound) :
    readPaddedFunctionalKey bound (padFunctionalKey bound word) = some word := by
  have encodedFits : word.length < 2 ^ functionalKeyLengthWidth bound :=
    (Nat.lt_succ_of_le fits).trans_le (Nat.le_pow_clog (by decide) _)
  have readLength :
      OpenPower.unsigned (pairingNatWord (functionalKeyLengthWidth bound) word.length) = word.length :=
    Cslib.BitString.val_equivFin_testBit encodedFits
  have readPayload : (List.ofFn (Cslib.BitString.ofList bound word)).take word.length = word := by
    rw [Cslib.BitString.ofFn_ofList_eq_take, List.take_take, Nat.min_eq_left fits,
      List.take_left' rfl]
  unfold readPaddedFunctionalKey padFunctionalKey
  rw [readFixed_append]
  simp [readLength, readPayload, fits]

theorem w124_floor_margin {B : ℝ} (hB : 4 ≤ B) : 4 * B + 1 ≤ (Nat.floor (5 * B) : ℝ) - 2 := by
  have hFloor := Nat.lt_floor_add_one (5 * B)
  linarith

theorem w124_gap_decomposition {gap : ℕ} (large : 2 ≤ gap) :
    2 * paddingUnaryCount gap + 3 * (gap % 2) = gap := by
  unfold paddingUnaryCount
  omega

private theorem gateCost_unusedPaddingGate {n : ℕ} (input : Fin n) (b : Bool) :
    circuitGateCost (unusedPaddingGate input b) = if b then 3 else 2 := by
  cases b <;> rfl

private theorem cost_appendUnused {n o : ℕ} (C : def_circuit n o) (input : Fin n)
    (b : Bool) :
    circuitSize (C.append (unusedPaddingGate input b)) =
      circuitSize C + if b then 3 else 2 := by
  simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_append, gateCost_unusedPaddingGate]
  omega

private theorem eval_appendUnused {n o : ℕ} (C : def_circuit n o) (input : Fin n)
    (b : Bool) (x : def_bits n) :
    evalCircuit (C.append (unusedPaddingGate input b)) x = evalCircuit C x := by
  change (C.append (unusedPaddingGate input b)).eval Boolean.interpretation x =
    C.eval Boolean.interpretation x
  rw [Circuit.eval_append]
  funext j
  exact Fin.append_left _ _ j

private theorem size_addUnary {n o : ℕ} (C : def_circuit n o) (input : Fin n) (twos : ℕ) :
    circuitSize (appendUnaryGates C input twos) =
      circuitSize C + 2 * twos := by
  induction twos with
  | zero => simp [appendUnaryGates]
  | succ t ih =>
    rw [appendUnaryGates, cost_appendUnused, ih]
    change circuitSize C + 2 * t + 2 = _
    omega

private theorem eval_addUnary {n o : ℕ} (C : def_circuit n o) (input : Fin n) (twos : ℕ)
    (x : def_bits n) :
    evalCircuit (appendUnaryGates C input twos) x =
      evalCircuit C x := by
  induction twos with
  | zero => rfl
  | succ t ih => rw [appendUnaryGates, eval_appendUnused, ih]

theorem circuitSize_fillCircuitSize {n o gap : ℕ} (C : def_circuit n o) (input : Fin n)
    (large : 2 ≤ gap) : circuitSize (fillCircuitSize C input gap) = circuitSize C + gap := by
  have decomposition := w124_gap_decomposition large
  unfold fillCircuitSize
  dsimp only
  split
  · rw [size_addUnary]
    omega
  · rw [cost_appendUnused, size_addUnary]
    change circuitSize C + 2 * paddingUnaryCount gap + 3 = _
    omega

theorem eval_fillCircuitSize {n o : ℕ} (C : def_circuit n o) (input : Fin n) (gap : ℕ)
    (x : def_bits n) : evalCircuit (fillCircuitSize C input gap) x = evalCircuit C x := by
  unfold fillCircuitSize
  split <;> simp only [eval_appendUnused, eval_addUnary]

/-- Charging the added ports, incoming output wires and shared zero costs at most 3B+1. -/
theorem size_padEncryptionPorts_le {N tape ct : ℕ} {B : ℝ}
    (enc : def_circuit (N + tape) ct) (fits : tape ≤ Nat.floor B)
    (hB : 0 ≤ B) (hEnc : (circuitSize enc : ℝ) ≤ B) :
    (circuitSize (padEncryptionPorts enc fits (Nat.floor B)) : ℝ) ≤ 4 * B + 1 := by
  have hResize := Compiler.gateCost_resizeCircuit_le ct (Nat.floor B)
  have hBase : N + circuitGateCost enc ≤ circuitSize enc := by
    rw [circuitSize_eq_ports_add_gateCost]
    omega
  have hPad : circuitSize (padEncryptionPorts enc fits (Nat.floor B)) ≤
      circuitSize enc + 3 * Nat.floor B + 1 := by
    rw [circuitSize_eq_ports_add_gateCost]
    simp only [padEncryptionPorts, circuitGateCost_comp, circuitGateCost_mapInputs]
    omega
  have hPadReal : (circuitSize (padEncryptionPorts enc fits (Nat.floor B)) : ℝ) ≤
      (circuitSize enc : ℝ) + 3 * (Nat.floor B : ℝ) + 1 := by exact_mod_cast hPad
  have hFloor := Nat.floor_le hB
  linarith

theorem circuitSize_padEncryptionCircuit {N tape ct tapeWidth ctWidth cap : ℕ} {B : ℝ}
    (enc : def_circuit (N + tape) ct) (fits : tape ≤ tapeWidth) (input : Fin (N + tapeWidth))
    (hB : 4 ≤ B) (hEnc : (circuitSize enc : ℝ) ≤ B)
    (hTape : tapeWidth = Nat.floor B) (hCt : ctWidth = Nat.floor B) (hCap : cap = Nat.floor (5 * B)) :
    circuitSize (padEncryptionCircuit enc fits ctWidth cap input) = Nat.floor (5 * B) := by
  subst tapeWidth
  subst ctWidth
  subst cap
  let ports := padEncryptionPorts enc fits (Nat.floor B)
  have hPorts : (circuitSize ports : ℝ) ≤ 4 * B + 1 :=
    size_padEncryptionPorts_le enc fits (by linarith) hEnc
  have hRoom : circuitSize ports + 2 ≤ Nat.floor (5 * B) := by
    have hMargin := w124_floor_margin hB
    exact_mod_cast (show (circuitSize ports : ℝ) + 2 ≤ (Nat.floor (5 * B) : ℝ) by linarith)
  change circuitSize (fillCircuitSize ports input (Nat.floor (5 * B) - circuitSize ports)) = _
  rw [circuitSize_fillCircuitSize _ _ (by omega)]
  omega

theorem eval_padEncryptionCircuit {N tape ct tapeWidth ctWidth cap : ℕ}
    (enc : def_circuit (N + tape) ct) (fits : tape ≤ tapeWidth) (input : Fin (N + tapeWidth))
    (word : def_bits (N + tapeWidth)) :
    evalCircuit (padEncryptionCircuit enc fits ctWidth cap input) word =
      Compiler.resize (evalCircuit enc (word ∘ Fin.castLE (Nat.add_le_add_left fits N))) := by
  rw [padEncryptionCircuit, eval_fillCircuitSize, padEncryptionPorts, Compiler.eval_comp,
    Compiler.eval_resizeCircuit, Compiler.eval_mapInputs]

private theorem resize_eq_ofList {n out : ℕ} (word : def_bits n) :
    Compiler.resize (out := out) word = Cslib.BitString.ofList out (List.ofFn word) := by
  funext i
  by_cases fit : i.val < n <;>
    simp [Compiler.resize, Cslib.BitString.ofList, fit, List.getD_eq_getElem?_getD]

private theorem take_resize {n k : ℕ} (fit : k ≤ n) (word : def_bits n) :
    List.ofFn (Compiler.resize (out := k) word) = (List.ofFn word).take k := by
  rw [resize_eq_ofList, ← Cslib.BitString.ofList_take k (List.ofFn word), Cslib.BitString.ofFn_ofList]
  simp [fit]

/-- The padded encryptor reads the native tape prefix and zero-extends its native output. -/
theorem eval_padEncryptionCircuit_on_tape {N tape ct tapeWidth ctWidth cap : ℕ}
    (enc : def_circuit (N + tape) ct) (fits : tape ≤ tapeWidth) (input : Fin (N + tapeWidth))
    (nativeEncrypt : def_bits N → List Bool → List Bool)
    (hEnc : ∀ x r, List.ofFn (evalCircuit enc (bitsAppend x r)) = nativeEncrypt x (List.ofFn r))
    (x : def_bits N) (r : def_bits tapeWidth) :
    evalCircuit (padEncryptionCircuit enc fits ctWidth cap input) (bitsAppend x r) =
      Cslib.BitString.ofList ctWidth (nativeEncrypt x ((List.ofFn r).take tape)) := by
  have restrict : (bitsAppend x r) ∘ Fin.castLE (Nat.add_le_add_left fits N) =
      bitsAppend x (Compiler.resize (out := tape) r) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change bitsAppend x r (Fin.castAdd tapeWidth j) = bitsAppend x (Compiler.resize r) (Fin.castAdd tape j)
      simp only [Fin.append_left]
    · change bitsAppend x r (Fin.natAdd N (Fin.castLE fits j)) =
        bitsAppend x (Compiler.resize r) (Fin.natAdd N j)
      simp [Compiler.resize, j.isLt.trans_le fits]
      exact congrArg r (Fin.ext rfl)
  rw [eval_padEncryptionCircuit, restrict, resize_eq_ofList, hEnc, take_resize fits]

theorem w124_budget_ge_four {mu N tau A : ℕ} {delta : ℝ}
    (hMu : 0 < mu) (hN : 0 < N) (hTau : 0 < tau) (hA : 1 ≤ A) (hDelta : delta ≤ 1) :
    4 ≤ FEBudget mu N tau A delta := by
  unfold FEBudget
  let base : ℝ := (mu + N + 2 : ℕ)
  have hBase : 4 ≤ base := by
    dsimp [base]
    exact_mod_cast (show 4 ≤ mu + N + 2 by omega)
  have hTauReal : 1 ≤ (tau : ℝ) := by exact_mod_cast hTau
  calc
    4 ≤ base := hBase
    _ ≤ base ^ A := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ base) hA
    _ ≤ base ^ A * (tau : ℝ) ^ (1 - delta) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hTauReal (sub_nonneg.mpr hDelta))

/-- The padded implementation gives clause (ii) once its public widths are fixed. -/
theorem padded_fe_succinctness {C : Configuration} {I : Instance} {o A keyBound tailBound : ℕ}
    {E : def_fe_1key I.security I.messageWidth I.functionCap o} {delta : ℝ}
    {B : ℝ} (budget : B = FEBudget I.security I.messageWidth I.functionCap A delta)
    (hB : 4 ≤ B) (hPk : E.pkLen = Nat.floor B) (hCt : E.ctLen = Nat.floor B)
    (hTape : E.enc.coins = Nat.floor B) (hCap : E.encSizeCap = Nat.floor (5 * B))
    (hImplementation : PaddedFEImplementation C I o E B keyBound tailBound) :
    PaddedFESuccinctness E A delta := by
  rw [budget] at hB hPk hCt hTape hCap hImplementation
  refine ⟨hB, hPk, hCt, hTape, hCap, fun f j => ?_⟩
  obtain ⟨S, _, _, _, _, _, _, _, _, _, tapeFits, source, enc, size, compiled, computes, hRun⟩ :=
    hImplementation.2.2.2.2 f j
  dsimp only at compiled hRun ⊢
  rw [Circuit.code_injective compiled]
  refine ⟨circuitSize_padEncryptionCircuit enc tapeFits source hB size hTape hCt hCap, fun x r => ?_⟩
  rw [eval_padEncryptionCircuit_on_tape enc tapeFits source _ computes]
  exact (hRun x r).1.symm

/-- The FE compiler's common bound absorbs the fivefold encryption-circuit budget. -/
theorem w124_budget_lift (mu N tau A : ℕ) (delta : ℝ) :
    5 * FEBudget mu N tau A delta ≤ 8 * FEBudget mu N tau A delta ∧
    8 * FEBudget mu N tau A delta ≤ FEBudget mu N tau (A + 3) delta := by
  unfold FEBudget
  let base : ℝ := (mu + N + 2 : ℕ)
  have hBase : 2 ≤ base := by
    dsimp [base]
    exact_mod_cast (show 2 ≤ mu + N + 2 by omega)
  have hNonnegative : 0 ≤ base ^ A * (tau : ℝ) ^ (1 - delta) := by positivity
  have hPow : (8 : ℝ) ≤ base ^ (3 : ℕ) := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hBase (3 : ℕ) using 1
    norm_num
  change 5 * (base ^ A * (tau : ℝ) ^ (1 - delta)) ≤
      8 * (base ^ A * (tau : ℝ) ^ (1 - delta)) ∧
    8 * (base ^ A * (tau : ℝ) ^ (1 - delta)) ≤ base ^ (A + 3) * (tau : ℝ) ^ (1 - delta)
  refine ⟨by linarith, ?_⟩
  calc
    _ ≤ base ^ (3 : ℕ) * (base ^ A * (tau : ℝ) ^ (1 - delta)) :=
      mul_le_mul_of_nonneg_right hPow hNonnegative
    _ = _ := by rw [pow_add]; ring

end Obfuscation.FE1

end

