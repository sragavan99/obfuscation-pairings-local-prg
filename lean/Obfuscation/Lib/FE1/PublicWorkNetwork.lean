module

public import Obfuscation.Lib.CircuitSize
public import Obfuscation.Lib.CompilerProof.UniformGrowth
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: Cslib and cslib-frontier's circuit composition, encoding, and
evaluation theorems (`Circuit.code_append`, `Circuit.code_comp`,
`Circuit.eval_append`, `Circuit.eval_comp`, `Circuit.eval_mapInputs`).
Uses the cslib-frontier polynomial-time composition and fold laws.

Checks compilation of successive local circuits with explicit references
to prior outputs and an additive bound on the gates and wire incidences.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM

/-- A local computation whose input wires name available registers. -/
structure Step (n o : ℕ) where
  inputs : ℕ
  wires : Fin inputs → Fin n
  circuit : def_circuit inputs o

/-- The registers start with the inputs and retain the outputs of each local computation. -/
inductive Network (inputs : ℕ) : ℕ → Type
  | start : Network inputs inputs
  | extend {n o : ℕ} : Network inputs n → Step n o → Network inputs (n + o)

namespace Step

variable {n o : ℕ} (S : Step n o)

def registerCircuit : def_circuit n (n + o) :=
  (Circuit.id Boolean.signature n).append (S.circuit.mapInputs S.wires)

theorem eval_registerCircuit (x : def_bits n) :
    evalCircuit S.registerCircuit x = bitsAppend x (evalCircuit S.circuit (x ∘ S.wires)) := by
  simp [registerCircuit, evalCircuit, bitsAppend]

theorem gateCost_registerCircuit :
    circuitGateCost S.registerCircuit = circuitGateCost S.circuit := by
  simp [registerCircuit, Circuit.id]

end Step

namespace Network

variable {inputs n o : ℕ}

def circuit : {n : ℕ} → Network inputs n → def_circuit inputs n
  | _, .start => Circuit.id Boolean.signature inputs
  | _, .extend previous step => step.registerCircuit.comp previous.circuit

def registers (x : def_bits inputs) : {n : ℕ} → Network inputs n → def_bits n
  | _, .start => x
  | _, .extend previous step =>
    let r := previous.registers x
    bitsAppend r (evalCircuit step.circuit (r ∘ step.wires))

def gateCost : {n : ℕ} → Network inputs n → ℕ
  | _, .start => 0
  | _, .extend previous step => previous.gateCost + circuitGateCost step.circuit

theorem eval_circuit (N : Network inputs n) (x : def_bits inputs) :
    evalCircuit N.circuit x = N.registers x := by
  induction N with
  | start => simp [circuit, registers, evalCircuit]
  | extend _ step ih =>
    rw [circuit, show evalCircuit (step.registerCircuit.comp _) x = evalCircuit step.registerCircuit (evalCircuit _ x) from Circuit.eval_comp .., ih, Step.eval_registerCircuit]
    rfl

theorem gateCost_circuit (N : Network inputs n) :
    circuitGateCost N.circuit = N.gateCost := by
  induction N with
  | start => simp [circuit, gateCost, Circuit.id]
  | extend _ step ih =>
    rw [circuit, circuitGateCost_comp, ih, Step.gateCost_registerCircuit]
    rfl

def outputCircuit (N : Network inputs n) (output : Fin o → Fin n) : def_circuit inputs o :=
  N.circuit.comapOutputs output

theorem eval_outputCircuit (N : Network inputs n) (output : Fin o → Fin n) (x : def_bits inputs) :
    evalCircuit (N.outputCircuit output) x = N.registers x ∘ output := by
  change evalCircuit N.circuit x ∘ output = _
  rw [eval_circuit]

theorem size_outputCircuit (N : Network inputs n) (output : Fin o → Fin n) :
    circuitSize (N.outputCircuit output) = inputs + 2 * o + N.gateCost := by
  rw [circuitSize_eq_ports_add_gateCost, outputCircuit, circuitGateCost_comapOutputs, gateCost_circuit]

end Network

/-- Input register numbers and the code of a local circuit. -/
abbrev RawStep := List ℕ × RawCode

abbrev rawStepEncoding : RawStep ↪ List Bool := encProd (encList encNat) Boolean.encCode

def Step.raw {n o : ℕ} (S : Step n o) : RawStep :=
  (List.ofFn fun i => (S.wires i).val, S.circuit.code)

def Network.rawSteps {i : ℕ} : {n : ℕ} → Network i n → List RawStep
  | _, .start => []
  | _, .extend previous step => previous.rawSteps ++ [step.raw]

def rawExtend (inputs : ℕ) (code : RawCode) (step : RawStep) : RawCode :=
  let n := code.2.length
  let localCode := remapCodeInputs step.1.length n step.1 step.2
  Circuit.compCode inputs (Circuit.appendCode n (wiresCode 0 n) localCode) code

private theorem rawExtend_code {inputs n o : ℕ} (C : def_circuit inputs n) (S : Step n o) :
    rawExtend inputs C.code S.raw = (S.registerCircuit.comp C).code := by
  have len : C.code.2.length = n := List.length_ofFn
  simp [rawExtend, Step.raw, Step.registerCircuit, Circuit.code_comp, Circuit.code_append,
    mapInputs_code, len, wiresCode]

theorem computable_rawExtend {α : Type} {input : α ↪ List Bool}
    {inputs : α → ℕ} {code : α → RawCode} {step : α → RawStep}
    (hInputs : ComputableInPolyTime inputs input encUnary)
    (hCode : ComputableInPolyTime code input Boolean.encCode)
    (hStep : ComputableInPolyTime step input rawStepEncoding) :
    ComputableInPolyTime (fun p => rawExtend (inputs p) (code p) (step p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have hWires := hStep.fst'
  have hLocal := hStep.snd'
  have n := (length_list encNat).comp hCode.snd'
  have localInputs := (length_list encNat).comp hWires
  have remapped := computable_remapCodeInputs (unary_to_binary.comp localInputs)
    (unary_to_binary.comp n) hWires hLocal
  exact Circuit.computableInPolyTime_compCode (unary_to_binary.comp hInputs)
    (Circuit.computableInPolyTime_appendCode (unary_to_binary.comp n)
      (computable_wiresCode (const 0) n) remapped) hCode

def rawNetwork (inputs cap : ℕ) (steps : List RawStep) : RawCode :=
  let limit := rawCodeLimit cap inputs cap
  steps.foldl (fun code step => clipCode limit (rawExtend inputs code step))
    (clipCode limit (wiresCode 0 inputs))

theorem rawNetwork_code {inputs n cap : ℕ} (N : Network inputs n)
    (fits : inputs + 2 * n + N.gateCost ≤ cap) :
    rawNetwork inputs cap N.rawSteps = N.circuit.code := by
  have hclip {n : ℕ} (N : Network inputs n) (fit : inputs + 2 * n + N.gateCost ≤ cap) :
      clipCode (rawCodeLimit cap inputs cap) N.circuit.code = N.circuit.code := by
    have hSize : circuitSize N.circuit ≤ cap := by
      simpa only [circuitSize_eq_ports_add_gateCost, Network.gateCost_circuit] using fit
    apply clipCode_eq ⟨N.circuit, hSize⟩
    unfold rawCodeLimit
    gcongr
    omega
  induction N with
  | start => simpa [rawNetwork, Network.rawSteps, Network.circuit, wiresCode] using hclip .start fits
  | extend previous step ih =>
    simp only [Network.gateCost] at fits
    have before := ih (by omega)
    unfold rawNetwork at before ⊢
    simp only [Network.rawSteps, List.foldl_append, List.foldl_cons, List.foldl_nil, before]
    rw [rawExtend_code]
    exact hclip (.extend previous step) fits

theorem computable_rawNetwork {α : Type} {input : α ↪ List Bool}
    {inputs cap : α → ℕ} {steps : α → List RawStep}
    (hInputs : ComputableInPolyTime inputs input encUnary)
    (hCap : ComputableInPolyTime cap input encUnary)
    (hSteps : ComputableInPolyTime steps input (encList rawStepEncoding)) :
    ComputableInPolyTime (fun p => rawNetwork (inputs p) (cap p) (steps p)) input Boolean.encCode := by
  unfold rawNetwork
  open ComputableInPolyTime in
  exact computable_clipFold (ctx := inputs) (step := rawExtend) hInputs hSteps
    (computable_rawCodeLimit hCap hInputs hCap) (computable_wiresCode (const 0) hInputs)
    (computable_rawExtend (fst _ _).fst' (fst _ _).snd' (snd _ _))

def rawOutput (inputs cap : ℕ) (steps : List RawStep) (outputs : List ℕ) : List Bool :=
  Circuit.encCode circuitGateEncoding (remapCodeOutputs outputs (rawNetwork inputs cap steps))

theorem rawOutput_word {inputs n o cap : ℕ} (N : Network inputs n) (output : Fin o → Fin n)
    (fits : inputs + 2 * n + N.gateCost ≤ cap) :
    rawOutput inputs cap N.rawSteps (List.ofFn fun i => (output i).val) =
      circuitWord (N.outputCircuit output) := by
  rw [rawOutput, rawNetwork_code N fits]
  rw [circuitWord, Network.outputCircuit, comapOutputs_code]

theorem computable_rawOutput {α : Type} {input : α ↪ List Bool}
    {inputs cap : α → ℕ} {steps : α → List RawStep} {outputs : α → List ℕ}
    (hInputs : ComputableInPolyTime inputs input encUnary)
    (hCap : ComputableInPolyTime cap input encUnary)
    (hSteps : ComputableInPolyTime steps input (encList rawStepEncoding))
    (hOutputs : ComputableInPolyTime outputs input (encList encNat)) :
    ComputableInPolyTime (fun p => rawOutput (inputs p) (cap p) (steps p) (outputs p)) input encBits :=
  computable_projectCodeWord.comp
    (computable_remapCodeOutputs hOutputs (computable_rawNetwork hInputs hCap hSteps))

end Obfuscation.FE1.PublicWorkNetwork

end
