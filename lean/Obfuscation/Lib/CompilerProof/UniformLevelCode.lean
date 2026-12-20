module

public import Obfuscation.Lib.CompilerProof.UniformExpansion
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-- The two fixed-width lists used as literals in a wrapper slot. -/
abbrev ProgramSlotWords := List Bool × List Bool

abbrev programSlotEncoding : ProgramSlotWords ↪ List Bool := encProd encBits encBits

/-- Create one slot using the evaluated expansion and a wordwise XOR. -/
def programSlotWords (k P : ℕ) (step : RawCode) (wiring secret program : List Bool) : ProgramSlotWords :=
  (wiring, BitString.listXor P [program, evalCircuitOutputs (expandCode k P wiring step) secret])

theorem programSlotWords_eq {k P : ℕ} (G : Generator k) (wiring : def_bits G.wiringWidth)
    (secret : def_bits k) (program : def_bits P) :
    programSlotWords k P G.step.code (List.ofFn wiring) (List.ofFn secret) (List.ofFn program) =
      (List.ofFn (ProgramSlot.make G wiring secret program).wiring,
        List.ofFn (ProgramSlot.make G wiring secret program).ciphertext) := by
  rw [programSlotWords, ← expandCircuit_code, evalCircuitOutputs_code, BitString.listXor_pair]
  simp only [ProgramSlot.make, expand, BitString.ofList_ofFn]
  rfl

@[fun_prop]
theorem computable_programSlotWords {α : Type} {input : α ↪ List Bool} {k P : α → ℕ}
    {step : α → RawCode} {wiring secret program : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hP : ComputableInPolyTime P input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hW : ComputableInPolyTime wiring input encBits) (hSec : ComputableInPolyTime secret input encBits)
    (hProgram : ComputableInPolyTime program input encBits) :
    ComputableInPolyTime (fun p => programSlotWords (k p) (P p) (step p)
      (wiring p) (secret p) (program p)) input programSlotEncoding := by
  open ComputableInPolyTime in
  have hPad := computableInPolyTime_evalCircuitOutputs (computable_expandCode hk hP hW hStep) hSec
  exact hW.prod (bitsXorWithInput hP (cons' hProgram (cons' hPad (const []))))

/-- Decode the seed-selected one-time pad from a wrapper slot. -/
def decryptSlotCode (k P i : ℕ) (step : RawCode) (slot : ProgramSlotWords) : RawCode :=
  let n := i + (k + 1)
  Circuit.compCode n (xorCode P) (Circuit.appendCode n (literalCode n slot.2)
    (Circuit.compCode n (expandCode k P slot.1 step) (wiresCode i k)))

/-- The exact code of the two-slot FE wrapper used by `issueLevel`. -/
def wrapperCode (k P i : ℕ) (step universal : RawCode) (left right : ProgramSlotWords) : RawCode :=
  let n := i + (k + 1)
  let stored := selectCode n P (wiresCode (i + k) 1)
    (decryptSlotCode k P i step left) (decryptSlotCode k P i step right)
  Circuit.compCode n universal (Circuit.appendCode n stored (wiresCode 0 i))

@[simp]
theorem wrapper_code {k P i o : ℕ} (G : Generator k) (U : def_circuit (P + i) o)
    (slots : Bool → ProgramSlot G.wiringWidth P) :
    (wrapper G U slots).code = wrapperCode k P i G.step.code U.code
      (List.ofFn (slots false).wiring, List.ofFn (slots false).ciphertext)
      (List.ofFn (slots true).wiring, List.ofFn (slots true).ciphertext) := by
  simp [wrapper, wrapperCode, decryptSlotCode, Circuit.code_comp, Circuit.code_append]

@[fun_prop]
theorem computable_decryptSlotCode {α : Type} {input : α ↪ List Bool} {k P i : α → ℕ}
    {step : α → RawCode} {slot : α → ProgramSlotWords}
    (hk : ComputableInPolyTime k input encUnary) (hP : ComputableInPolyTime P input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hSlot : ComputableInPolyTime slot input programSlotEncoding) :
    ComputableInPolyTime (fun p => decryptSlotCode (k p) (P p) (i p) (step p) (slot p))
      input Boolean.encCode := by
  open ComputableInPolyTime in
  have hN := unary_to_binary.comp (unary_add' hi (unary_add' hk (const 1)))
  have hSeed := computable_wiresCode (unary_to_binary.comp hi) hk
  have hPad := Circuit.computableInPolyTime_compCode hN
    (computable_expandCode hk hP hSlot.fst' hStep) hSeed
  exact Circuit.computableInPolyTime_compCode hN (computable_xorCode.comp hP)
    (Circuit.computableInPolyTime_appendCode hN (computable_literalCode hN hSlot.snd') hPad)

@[fun_prop]
theorem computable_wrapperCode {α : Type} {input : α ↪ List Bool} {k P i : α → ℕ}
    {step universal : α → RawCode} {left right : α → ProgramSlotWords}
    (hk : ComputableInPolyTime k input encUnary) (hP : ComputableInPolyTime P input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hU : ComputableInPolyTime universal input Boolean.encCode)
    (hLeft : ComputableInPolyTime left input programSlotEncoding)
    (hRight : ComputableInPolyTime right input programSlotEncoding) :
    ComputableInPolyTime (fun p => wrapperCode (k p) (P p) (i p) (step p) (universal p)
      (left p) (right p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have hN := unary_to_binary.comp (unary_add' hi (unary_add' hk (const 1)))
  have hSel := computable_wiresCode (unary_to_binary.comp (unary_add' hi hk)) (const 1)
  have hData := computable_wiresCode (const 0) hi
  have hStored := computable_selectCode hN hP hSel (computable_decryptSlotCode hk hP hi hStep hLeft)
    (computable_decryptSlotCode hk hP hi hStep hRight)
  exact Circuit.computableInPolyTime_compCode hN hU
    (Circuit.computableInPolyTime_appendCode hN hStored hData)

/-- Wrap the specialized public encryption code with the tape and message circuits. -/
def pencCode (i R coins ctLen : ℕ) (suffix : List Bool) (enc tape : RawCode) : RawCode :=
  let message := Circuit.appendCode i (wiresCode 0 i) (literalCode i suffix)
  let trimmedTape := Circuit.compCode i (resizeCode R coins) tape
  Circuit.compCode i (resizeCode ctLen R)
    (Circuit.compCode i enc (Circuit.appendCode i message trimmedTape))

@[simp]
theorem compilePEnc_code {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) :
    (compilePEnc I key).code = pencCode i d.R (I.feAt i).enc.coins (I.feAt i).ctLen
      (List.ofFn (bitsAppend key.seed (fun _ : Fin 1 => key.slot)))
      ((I.feAt i).compileEnc (resize key.publicKey)).code
      (key.tape.circuit I.generator d.R).code := by
  unfold compilePEnc pencCode
  dsimp only
  erw [Circuit.code_comp, Circuit.code_comp, Circuit.code_append, Circuit.code_append, id_code,
    literal_code, Circuit.code_comp, resizeCircuit_code, resizeCircuit_code]

@[fun_prop]
theorem computable_pencCode {α : Type} {input : α ↪ List Bool} {i R coins ctLen : α → ℕ}
    {suffix : α → List Bool} {enc tape : α → RawCode}
    (hi : ComputableInPolyTime i input encUnary) (hR : ComputableInPolyTime R input encUnary)
    (hCoins : ComputableInPolyTime coins input encUnary) (hCt : ComputableInPolyTime ctLen input encUnary)
    (hSuffix : ComputableInPolyTime suffix input encBits)
    (hEnc : ComputableInPolyTime enc input Boolean.encCode)
    (hTape : ComputableInPolyTime tape input Boolean.encCode) :
    ComputableInPolyTime (fun p => pencCode (i p) (R p) (coins p) (ctLen p) (suffix p)
      (enc p) (tape p)) input Boolean.encCode := by
  have hI := ComputableInPolyTime.unary_to_binary.comp hi
  polytime [pencCode]

/-- Specialize the next input bit `b` of a raw encryption code. -/
def onExtensionCode (i : ℕ) (b : Bool) (enc : RawCode) : RawCode :=
  Circuit.compCode i enc (Circuit.appendCode i (wiresCode 0 i) (literalCode i [b]))

/-- The child encryptions on both extensions of the input. -/
def childCode (i : ℕ) (enc : RawCode) : RawCode :=
  Circuit.appendCode i (onExtensionCode i false enc) (onExtensionCode i true enc)

@[simp]
theorem childCircuit_code {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (key : EncryptionKey d I.generator.wiringWidth (i + 1)) :
    (childCircuit I i key).code = childCode i (compilePEnc I key).code := by
  simp only [childCircuit, Circuit.code_append, Circuit.code_comp, id_code, literal_code,
    List.ofFn_succ, List.ofFn_zero, childCode, onExtensionCode]

@[fun_prop]
theorem computable_childCode {α : Type} {input : α ↪ List Bool} {i : α → ℕ}
    {enc : α → RawCode} (hi : ComputableInPolyTime i input encUnary)
    (hEnc : ComputableInPolyTime enc input Boolean.encCode) :
    ComputableInPolyTime (fun p => childCode (i p) (enc p)) input Boolean.encCode := by
  have hI := ComputableInPolyTime.unary_to_binary.comp hi
  polytime [childCode, onExtensionCode]

/-- Swap equal-width ciphertexts before providing them to the multiplexer. -/
def swapCiphertextOutputs (R : ℕ) : List ℕ :=
  (wiresCode R R).2 ++ (wiresCode 0 R).2

theorem swapCiphertextOutputs_eq (R : ℕ) :
    swapCiphertextOutputs R =
      List.ofFn (fun i : Fin (R + R) =>
        (Fin.addCases (Fin.natAdd R) (Fin.castAdd R) i : Fin (R + R)).val) := by
  simp only [swapCiphertextOutputs, wiresCode, List.map_range_eq_ofFn]
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (m := R) (n := R) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.addCases_left]
    rfl
  · rw [Fin.append_right, Fin.addCases_right]
    simp

/-- Append one level's decryptor to the previous evaluator. This preserves the exact
left-right ciphertext layout and uses the prior evaluator once. -/
def evaluatorStepCode (i R ctLen : ℕ) (key : List Bool) (prev dec : RawCode) : RawCode :=
  let n := i + 1
  let widened := remapCodeInputs i n (List.range i) prev
  let swapped := remapCodeOutputs (swapCiphertextOutputs R) widened
  let muxInput := Circuit.appendCode n (wiresCode i 1) swapped
  let ct := Circuit.compCode n (resizeCode R ctLen) (Circuit.compCode n (muxCode R) muxInput)
  Circuit.compCode n dec (Circuit.appendCode n (literalCode n key) ct)

@[fun_prop]
theorem computable_evaluatorStepCode {α : Type} {input : α ↪ List Bool} {i R ctLen : α → ℕ}
    {key : α → List Bool} {prev dec : α → RawCode}
    (hi : ComputableInPolyTime i input encUnary) (hR : ComputableInPolyTime R input encUnary)
    (hCt : ComputableInPolyTime ctLen input encUnary) (hKey : ComputableInPolyTime key input encBits)
    (hPrev : ComputableInPolyTime prev input Boolean.encCode)
    (hDec : ComputableInPolyTime dec input Boolean.encCode) :
    ComputableInPolyTime (fun p => evaluatorStepCode (i p) (R p) (ctLen p) (key p) (prev p) (dec p))
      input Boolean.encCode := by
  open ComputableInPolyTime in
  have hI := unary_to_binary.comp hi
  have hN := binary_add' hI (const 1)
  have hRange := (computable_wiresCode (const 0) hi).snd'
  have hRange' : ComputableInPolyTime (fun p => List.range (i p)) input (encList encNat) := by
    simpa [wiresCode] using hRange
  have hSwap : ComputableInPolyTime (fun p => swapCiphertextOutputs (R p)) input (encList encNat) :=
    listAppend' ((computable_wiresCode (unary_to_binary.comp hR) hR).snd')
      ((computable_wiresCode (const 0) hR).snd')
  have hWide := computable_remapCodeInputs hI hN hRange' hPrev
  have hPrefix := Circuit.computableInPolyTime_appendCode hN (computable_wiresCode hI (const 1))
    (computable_remapCodeOutputs hSwap hWide)
  have hCT := Circuit.computableInPolyTime_compCode hN (computable_resizeCode hR hCt)
    (Circuit.computableInPolyTime_compCode hN (computable_muxCode.comp hR) hPrefix)
  exact Circuit.computableInPolyTime_compCode hN hDec
    (Circuit.computableInPolyTime_appendCode hN (computable_literalCode hN hKey) hCT)

theorem evaluator_next_code {d : CompilerDimensions} {n o j : ℕ} (I : Input d n o)
    (hi : j + 2 ≤ n) (lower : Chain d n o (j + 1)) (padded : def_bits d.secretWidth)
    (key : def_bits (I.feAt (j + 2)).keyLen)
    (hKey : readSecret (I.feAt (j + 2)).keyLen padded = some key) :
    (I.evaluator (Chain.next hi lower padded)).code =
      evaluatorStepCode (j + 1) d.R (I.feAt (j + 2)).ctLen (List.ofFn key)
        (I.evaluator lower).code (I.feAt (j + 2)).dec.code := by
  rw [Input.evaluator]
  dsimp only
  rw [hKey]
  simp only [Circuit.code_comp, Circuit.code_append, literal_code, resizeCircuit_code, muxCircuit_code,
    inputs_code, evaluatorStepCode]
  rw [comapOutputs_code, mapInputs_code, comapOutputs_cast_code, ← swapCiphertextOutputs_eq]
  rw [show List.ofFn (fun i : Fin (j + 1) => i.castSucc.val) = List.range (j + 1) by
    simpa using (List.map_range_eq_ofFn (j + 1) id).symm]

/-- The table code at one input bit and the literal code at zero inputs. -/
def baseEvaluatorCode (i out : ℕ) (source : RawCode) : RawCode :=
  if i = 0 then literalCode 0 (evalCircuitOutputs source [])
  else selectCode 1 out (wiresCode 0 1)
    (literalCode 1 (evalCircuitOutputs source [false]))
    (literalCode 1 (evalCircuitOutputs source [true]))

@[fun_prop]
theorem computable_baseEvaluatorCode {α : Type} {input : α ↪ List Bool} {i out : α → ℕ}
    {source : α → RawCode} (hi : ComputableInPolyTime i input encUnary)
    (hOut : ComputableInPolyTime out input encUnary)
    (hSource : ComputableInPolyTime source input Boolean.encCode) :
    ComputableInPolyTime (fun p => baseEvaluatorCode (i p) (out p) (source p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have h0 := computable_literalCode (const 0)
    (computableInPolyTime_evalCircuitOutputs hSource (const []))
  have hL := computable_literalCode (const 1)
    (computableInPolyTime_evalCircuitOutputs hSource (const [false]))
  have hR := computable_literalCode (const 1)
    (computableInPolyTime_evalCircuitOutputs hSource (const [true]))
  exact ite_decide (decide_eq' hi (const 0)) h0
    (computable_selectCode (const 1) hOut (computable_wiresCode (const 0) (const 1)) hL hR)

end Obfuscation.Compiler
