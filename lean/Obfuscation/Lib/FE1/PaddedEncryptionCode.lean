module

public import Obfuscation.Lib.FE1.Padding
public import Obfuscation.Lib.CompilerProof.UniformCircuitBuilders
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Checks the polynomial-time circuit-code transformation for port and
gate padding, including the exact unused NOT and AND gates.
Outside Lean: cslib-frontier's `Circuit.code_append`, `Circuit.code_comp`,
machine composition for code append and composition, and unary arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Compiler

/-- Circuit size as a function of the input width and the raw code. -/
def rawCircuitSize (n : ℕ) (code : RawCode) : ℕ :=
  n + 2 * code.2.length + code.1.length + (code.1.map (fun gate => gate.2.length)).sum

private theorem sum_gateInputs (gates : List (Boolean.Op × List ℕ)) (start : ℕ) :
    gates.foldl (fun sum gate => sum + gate.2.length) start =
      start + (gates.map (fun gate => gate.2.length)).sum := by
  induction gates generalizing start with
  | nil => simp
  | cons g gs ih => simp [ih, Nat.add_assoc]

theorem rawCircuitSize_code {n o : ℕ} (c : def_circuit n o) :
    rawCircuitSize n c.code = circuitSize c := by
  have hOut : c.code.2.length = o := List.length_ofFn
  unfold rawCircuitSize circuitSize
  rw [hOut, Circuit.length_code_fst, sum_gateInputs, Nat.zero_add]
  omega

theorem rawCircuitSize_polyTime {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {code : α → RawCode} (hN : ComputableInPolyTime n input encUnary)
    (hCode : ComputableInPolyTime code input Boolean.encCode) :
    ComputableInPolyTime (fun p => rawCircuitSize (n p) (code p)) input encUnary := by
  have hOut := (length_list encNat).comp hCode.snd'
  have hG := (length_list Boolean.encGate).comp hCode.fst'
  have arity := (length_list encNat).comp (snd Boolean.encOp (encList encNat))
  have incidences := unary_sum.comp ((map arity).comp hCode.fst')
  exact unary_add' (unary_add' (unary_add' hN (unary_mul' (const 2) hOut)) hG) incidences

/-- Append the prescribed list of dead gates, keeping all outputs. -/
def fillEncryptionRawCode (native : RawCode) (gap : ℕ) : RawCode :=
  (native.1 ++ List.replicate (paddingUnaryCount gap) (.not, [0]) ++
    (if gap % 2 = 0 then [] else [(.and, [0, 0])]), native.2)

private theorem append_unusedGate_zero {n o : ℕ} (c : def_circuit n o) (positive : 0 < n) (binary : Bool) :
    (c.append (unusedPaddingGate ⟨0, positive⟩ binary)).code =
      (c.code.1 ++ [if binary then (.and, [0, 0]) else (.not, [0])], c.code.2) := by
  rw [Circuit.code_append]
  cases binary
  · change Circuit.appendCode n c.code ([(Boolean.Op.not, [0])], []) = _
    simp [Circuit.appendCode, Circuit.shiftCodeWire, positive]
  · change Circuit.appendCode n c.code ([(Boolean.Op.and, [0, 0])], []) = _
    simp [Circuit.appendCode, Circuit.shiftCodeWire, positive]

private theorem appendUnaryGates_code_zero {n o : ℕ} (enc : def_circuit n o)
    (positive : 0 < n) (count : ℕ) :
    (appendUnaryGates enc ⟨0, positive⟩ count).code =
      (enc.code.1 ++ List.replicate count (.not, [0]), enc.code.2) := by
  induction count with
  | zero => simp [appendUnaryGates]
  | succ k ih =>
    rw [appendUnaryGates, append_unusedGate_zero, ih]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    simp [List.replicate_add]

theorem fillEncryptionRawCode_eq {n o : ℕ} (enc : def_circuit n o)
    (positive : 0 < n) (gap : ℕ) :
    fillEncryptionRawCode enc.code gap = (fillCircuitSize enc ⟨0, positive⟩ gap).code := by
  by_cases even : gap % 2 = 0
  · simp [fillEncryptionRawCode, fillCircuitSize, even, appendUnaryGates_code_zero]
  · simp [fillEncryptionRawCode, fillCircuitSize, even, append_unusedGate_zero, appendUnaryGates_code_zero]

theorem fillEncryptionRawCode_polyTime {α : Type} {input : α ↪ List Bool} {code : α → RawCode}
    {gap : α → ℕ} (hCode : ComputableInPolyTime code input Boolean.encCode)
    (hGap : ComputableInPolyTime gap input encUnary) :
    ComputableInPolyTime (fun p => fillEncryptionRawCode (code p) (gap p)) input Boolean.encCode := by
  have parity := unary_mod' hGap (const 2)
  have count := unary_div' (unary_sub' hGap (unary_mul' (const 3) parity)) (const 2)
  have unaries : ComputableInPolyTime (fun p => List.replicate (paddingUnaryCount (gap p))
      (Boolean.Op.not, [0])) input (encList Boolean.encGate) :=
    ((map (const (encIn := encUnary) (encOut := Boolean.encGate)
      (Boolean.Op.not, [0]))).comp (range.comp count)).of_enc_eq
      fun p => by simp [paddingUnaryCount, Function.comp_def]
  have binary : ComputableInPolyTime (fun p =>
      if gap p % 2 = 0 then [] else [(Boolean.Op.and, [0, 0])]) input (encList Boolean.encGate) :=
    by simpa only [beq_iff_eq] using ((unary_beq parity (const 0)).ite
      (const (encOut := encList Boolean.encGate) []) (const [(Boolean.Op.and, [0, 0])]))
  exact (listAppend' (listAppend' hCode.fst' unaries) binary).prod hCode.snd'

/-- The native input width includes the message and the native tape. The
new input width includes the same message and the full padded tape. -/
def padEncryptionRawCode (oldInputs newInputs ctWidth cap : ℕ) (native : RawCode) : RawCode :=
  let mapped := remapCodeInputs oldInputs newInputs (List.range oldInputs) native
  let ports := Circuit.compCode newInputs (resizeCode native.2.length ctWidth) mapped
  fillEncryptionRawCode ports (cap - rawCircuitSize newInputs ports)

theorem padEncryptionRawCode_eq {N tape ct tapeWidth ctWidth cap : ℕ} (enc : def_circuit (N + tape) ct)
    (fit : tape ≤ tapeWidth) (positive : 0 < N + tapeWidth) :
    padEncryptionRawCode (N + tape) (N + tapeWidth) ctWidth cap enc.code =
      (padEncryptionCircuit enc fit ctWidth cap ⟨0, positive⟩).code := by
  have hMap : List.ofFn (fun j : Fin (N + tape) => (Fin.castLE (Nat.add_le_add_left fit N) j).val) =
      List.range (N + tape) := by
    change List.ofFn (fun j : Fin (N + tape) => j.val) = List.range (N + tape)
    simpa only [List.map_id, id_eq] using (List.map_range_eq_ofFn (n := N + tape) (f := id)).symm
  have hPorts : Circuit.compCode (N + tapeWidth) (resizeCode enc.code.2.length ctWidth)
      (remapCodeInputs (N + tape) (N + tapeWidth) (List.range (N + tape)) enc.code) =
      (padEncryptionPorts enc fit ctWidth).code := by
    have hOut : enc.code.2.length = ct := List.length_ofFn
    rw [padEncryptionPorts, Circuit.code_comp, mapInputs_code, hMap, hOut, resizeCircuit_code]
  dsimp only [padEncryptionRawCode]
  rw [hPorts, rawCircuitSize_code, fillEncryptionRawCode_eq, padEncryptionCircuit]

theorem padEncryptionRawCode_polyTime {α : Type} {input : α ↪ List Bool}
    {oldInputs newInputs ctWidth cap : α → ℕ} {code : α → RawCode}
    (hold : ComputableInPolyTime oldInputs input encUnary)
    (hnew : ComputableInPolyTime newInputs input encUnary)
    (hct : ComputableInPolyTime ctWidth input encUnary)
    (hcap : ComputableInPolyTime cap input encUnary)
    (hCode : ComputableInPolyTime code input Boolean.encCode) :
    ComputableInPolyTime (fun p =>
      padEncryptionRawCode (oldInputs p) (newInputs p) (ctWidth p) (cap p) (code p)) input Boolean.encCode := by
  have hMap : ComputableInPolyTime (fun p => List.range (oldInputs p)) input (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hold)).of_enc_eq fun p => by simp [Function.comp_def]
  have mapped := computable_remapCodeInputs (unary_to_binary.comp hold) (unary_to_binary.comp hnew) hMap hCode
  have resize := computable_resizeCode ((length_list encNat).comp hCode.snd') hct
  have ports := Circuit.computableInPolyTime_compCode (unary_to_binary.comp hnew) resize mapped
  exact fillEncryptionRawCode_polyTime ports (unary_sub' hcap (rawCircuitSize_polyTime hnew ports))

end Obfuscation.FE1

end
