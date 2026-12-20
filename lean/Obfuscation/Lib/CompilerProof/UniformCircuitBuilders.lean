module

public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- A raw prefix or zero-extension circuit, with the same constant gate and
output-wire order as the frozen compiler operation. -/
def resizeCode (n m : ℕ) : RawCode :=
  if m ≤ n then wiresCode 0 m
  else
    remapCodeOutputs ((List.range m).map fun i => min i n)
      (Circuit.appendCode n (wiresCode 0 n) (literalCode n [false]))

@[simp]
theorem resizeCircuit_code (n m : ℕ) : (resizeCircuit n m).code = resizeCode n m := by
  rw [resizeCircuit, resizeCode]
  split
  · simp
  · rw [comapOutputs_code, Circuit.code_append, id_code, literal_code]
    congr 1
    · rw [List.map_range_eq_ofFn]
      congr
      funext i
      by_cases h : i.val < n
      · simp [h, Nat.min_eq_left h.le]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h)]

@[fun_prop]
theorem computable_resizeCode {α : Type} {input : α ↪ List Bool} {n m : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun p => resizeCode (n p) (m p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have hNB := unary_to_binary.comp hn
  have hMap : ComputableInPolyTime (fun p => (List.range (m p)).map fun i => min i (n p))
      input (encList encNat) := by
    have hBody := unary_to_binary.comp (unary_min.comp
      ((snd input encUnary).prod (hn.comp (fst input encUnary))))
    exact mapWithInput (range.comp hm) hBody
  apply ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' hm hn)
    (computable_wiresCode (ComputableInPolyTime.const 0) hm)
  exact computable_remapCodeOutputs hMap (Circuit.computableInPolyTime_appendCode hNB
    (computable_wiresCode (ComputableInPolyTime.const 0) hn)
    (computable_literalCode hNB (ComputableInPolyTime.const [false])))

/-- The two-wire formula template whose instances are the compiler's XOR gates. -/
def xorTemplate : Formula Boolean.signature 2 :=
  (Formula.input (σ := Boolean.signature) (0 : Fin 2)).xor (.input 1)

/-- The code of one coordinate's XOR inside an XOR circuit of width `w`. -/
def xorBitCode (w j : ℕ) : RawCode :=
  Circuit.formulaCode (w + w) xorTemplate (fun i => if i.val = 0 then j else w + j)

/-- Raw encoding of the compiler's parallel XOR circuit. -/
def xorCode (w : ℕ) : RawCode :=
  Circuit.appendCodes (w + w) ((List.range w).map (xorBitCode w))

theorem xorBit_eq_code {w : ℕ} (j : Fin w) :
    xorBitCode w j.val =
      ((Formula.input (Fin.castAdd w j)).xor (Formula.input (Fin.natAdd w j))).toCircuit.code := by
  let relabel : Fin 2 → Fin (w + w) := fun i => if i.val = 0 then Fin.castAdd w j else Fin.natAdd w j
  change Circuit.formulaCode (w + w) xorTemplate (fun i => if i.val = 0 then j.val else w + j.val) = _
  have hMap : (fun i : Fin 2 => if i.val = 0 then j.val else w + j.val) =
      fun i => (relabel i).val := by
    funext i
    simp only [relabel]
    split <;> rfl
  rw [hMap, Circuit.formulaCode_eq_code]
  rfl

@[simp]
theorem xorCircuit_code (w : ℕ) : (xorCircuit w).code = xorCode w := by
  rw [xorCircuit, xorCode, Circuit.code_pi, List.map_range_eq_ofFn]
  exact congrArg (Circuit.appendCodes (w + w)) (congrArg List.ofFn
    (funext fun j => (xorBit_eq_code j).symm))

@[fun_prop]
theorem computable_xorBitCode {α : Type} {input : α ↪ List Bool} {w j : α → ℕ}
    (hw : ComputableInPolyTime w input encNat) (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun p => xorBitCode (w p) (j p)) input Boolean.encCode := by
  apply Circuit.computableInPolyTime_formulaCode (F := xorTemplate)
    (ComputableInPolyTime.binary_add' hw hw)
  intro i
  fin_cases i
  · exact hj
  · exact ComputableInPolyTime.binary_add' hw hj

@[fun_prop]
theorem computable_xorCode : ComputableInPolyTime xorCode encUnary Boolean.encCode := by
  open ComputableInPolyTime in
  have hw := unary_to_binary.comp (id' (encIn := encUnary))
  exact Circuit.computableInPolyTime_appendCodes (binary_add' hw hw) (mapWithInput range
    (computable_xorBitCode (unary_to_binary.comp (fst encUnary encUnary))
      (unary_to_binary.comp (snd encUnary encUnary))))

/-- The fixed four-wire formula used in the multiplexer for each output bit. -/
def muxTemplate : Formula Boolean.signature 4 :=
  ((Formula.input 0).and (.input 1)).or ((Formula.input 2).and (.input 3))

/-- The code for output coordinate `j`, with original and negated selectors. -/
def muxBitCode (w j : ℕ) : RawCode :=
  Circuit.formulaCode (1 + (w + w) + 1) muxTemplate
    (fun i => if i.val = 0 then 0 else if i.val = 1 then 1 + j
      else if i.val = 2 then 1 + (w + w) else 1 + (w + j))

/-- Raw encoding of the library multiplexer used by the named compiler. -/
def muxCode (w : ℕ) : RawCode :=
  let n := 1 + (w + w)
  let withNegated := Circuit.appendCode n (wiresCode 0 n) ([(.not, [0])], [n])
  Circuit.compCode n (Circuit.appendCodes (n + 1) ((List.range w).map (muxBitCode w))) withNegated

theorem muxBit_eq_code {w : ℕ} (j : Fin w) :
    muxBitCode w j.val = (Boolean.muxBit j).toCircuit.code := by
  let f : Fin 4 → Fin (1 + (w + w) + 1) := fun i =>
    if i.val = 0 then Fin.castAdd 1 (Fin.castAdd (w + w) 0)
    else if i.val = 1 then Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd w j))
    else if i.val = 2 then Fin.natAdd (1 + (w + w)) 0
    else Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd w j))
  have hMap : (fun i : Fin 4 => if i.val = 0 then 0 else if i.val = 1 then 1 + j.val
      else if i.val = 2 then 1 + (w + w) else 1 + (w + j.val)) = fun i => (f i).val := by
    funext i
    fin_cases i <;> rfl
  rw [muxBitCode, hMap, Circuit.formulaCode_eq_code]
  rfl

@[simp]
theorem muxCircuit_code (w : ℕ) : (Boolean.muxCircuit w).code = muxCode w := by
  rw [Boolean.muxCircuit, muxCode, Circuit.code_comp, Circuit.code_append, Circuit.code_pi, id_code,
    Circuit.code_oneGate, List.map_range_eq_ofFn]
  congr 2
  exact congrArg List.ofFn (funext fun j => (muxBit_eq_code j).symm)

@[fun_prop]
theorem computable_muxBitCode {α : Type} {input : α ↪ List Bool} {w j : α → ℕ}
    (hw : ComputableInPolyTime w input encNat) (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun p => muxBitCode (w p) (j p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  apply Circuit.computableInPolyTime_formulaCode (F := muxTemplate)
    (binary_add' (binary_add' (const 1) (binary_add' hw hw)) (const 1))
  intro i
  fin_cases i
  · exact const 0
  · exact binary_add' (const 1) hj
  · exact binary_add' (const 1) (binary_add' hw hw)
  · exact binary_add' (const 1) (binary_add' hw hj)

@[fun_prop]
theorem computable_muxCode : ComputableInPolyTime muxCode encUnary Boolean.encCode := by
  open ComputableInPolyTime in
  let n := fun w : ℕ => 1 + (w + w)
  have hNU : ComputableInPolyTime n encUnary encUnary :=
    unary_add' (const 1) (unary_add' id' id')
  have hN := unary_to_binary.comp hNU
  have hBit := computable_muxBitCode (unary_to_binary.comp (fst encUnary encUnary))
    (unary_to_binary.comp (snd encUnary encUnary))
  have hMux := Circuit.computableInPolyTime_appendCodes (binary_add' hN (const 1))
    (mapWithInput range hBit)
  have hNeg : ComputableInPolyTime (fun w : ℕ => ([(Boolean.Op.not, [0])], [n w]))
      encUnary Boolean.encCode := by
    exact (const _).prod ((cons' hN (const [])))
  exact Circuit.computableInPolyTime_compCode hN hMux
    (Circuit.computableInPolyTime_appendCode hN (computable_wiresCode (const 0) hNU) hNeg)

/-- Raw selection with the same order of child circuits as `Compiler.select`. -/
def selectCode (n w : ℕ) (control left right : RawCode) : RawCode :=
  Circuit.compCode n (muxCode w) (Circuit.appendCode n control (Circuit.appendCode n right left))

@[simp]
theorem select_code {n w : ℕ} (control : def_circuit n 1) (left right : def_circuit n w) :
    (select control left right).code = selectCode n w control.code left.code right.code := by
  simp [select, selectCode, Circuit.code_comp, Circuit.code_append]

@[fun_prop]
theorem computable_selectCode {α : Type} {input : α ↪ List Bool} {n w : α → ℕ}
    {control left right : α → RawCode} (hn : ComputableInPolyTime n input encNat)
    (hw : ComputableInPolyTime w input encUnary)
    (hc : ComputableInPolyTime control input Boolean.encCode)
    (hl : ComputableInPolyTime left input Boolean.encCode)
    (hr : ComputableInPolyTime right input Boolean.encCode) :
    ComputableInPolyTime (fun p => selectCode (n p) (w p) (control p) (left p) (right p))
      input Boolean.encCode :=
  Circuit.computableInPolyTime_compCode hn (computable_muxCode.comp hw)
    (Circuit.computableInPolyTime_appendCode hn hc (Circuit.computableInPolyTime_appendCode hn hr hl))

end Obfuscation.Compiler
