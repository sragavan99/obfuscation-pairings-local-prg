module

public import Obfuscation.Lib.FE1.PublicWorkSeedPrinter
public import Obfuscation.Lib.FE1.PublicWorkStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
Outside Lean: cslib-frontier's circuit code lengths, finite sums,
and polynomial-time list-fold and arithmetic rules. Uses Lean's finite
append and cast laws.
Checks that later network phases preserve earlier register addresses,
the seed and constant register batches, and an encoding-derived cap for
uniform printing of a checked sequence of jobs.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM ComputableInPolyTime

namespace Network

/-- An extension retains each original register at its existing address. -/
structure Preserves {input n m : ℕ} (N : Network input n) (M : Network input m) : Prop where
  bound : n ≤ m
  registers (x : def_bits input) (i : Fin n) : M.registers x (i.castLE bound) = N.registers x i

theorem Preserves.refl {input n : ℕ} (N : Network input n) : Preserves N N :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem Preserves.trans {input n m l : ℕ} {N : Network input n} {M : Network input m}
    {L : Network input l} (h : Preserves N M) (h' : Preserves M L) : Preserves N L :=
  ⟨h.bound.trans h'.bound, fun x i => (h'.registers x (i.castLE h.bound)).trans (h.registers x i)⟩

theorem Preserves.extend {input n o : ℕ} (N : Network input n) (S : Step n o) :
    Preserves N (N.extend S) := by
  refine ⟨Nat.le_add_right .., fun x i => ?_⟩
  change bitsAppend (N.registers x) _ (Fin.castAdd o i) = _
  exact Fin.append_left _ _ i

theorem Preserves.batch {input n o k : ℕ} (N : Network input n) (jobs : Fin k → Step n o) :
    Preserves N (N.batch k jobs) :=
  ⟨le_batchWidth n o k, N.registers_batchInput k jobs⟩

theorem Preserves.start_registers {input n : ℕ} {N : Network input n}
    (h : Preserves .start N) (x : def_bits input) (i : Fin input) :
    N.registers x (i.castLE h.bound) = x i := h.registers x i

end Network

variable {C : Configuration} {I : Instance}

/-- The absolute tape address reads the appended input or the zero wire. -/
def absTapeWire {tapeWidth n : ℕ} (base : Fin (I.messageWidth + tapeWidth) → Fin n)
    (off : Fin n) (addr : ℕ) : Fin n :=
  if h : addr < tapeWidth then base (tapeInput I.messageWidth ⟨addr, h⟩) else off

theorem absTapeWire_registers {tapeWidth n : ℕ} {N : Network (I.messageWidth + tapeWidth) n}
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (off : Fin n)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth)
    (hBase : N.registers (bitsAppend x r) ∘ base = bitsAppend x r)
    (hOff : N.registers (bitsAppend x r) off = false) (addr : ℕ) :
    N.registers (bitsAppend x r) (absTapeWire base off addr) =
      (List.ofFn r)[addr]?.getD false := by
  by_cases h : addr < tapeWidth
  · rw [absTapeWire, dite_eq_left h]
    rw [show N.registers (bitsAppend x r) (base _) = bitsAppend x r _ from congrFun hBase _]
    simp only [tapeInput, bitsAppend, Fin.append_right, List.getElem?_ofFn, dite_eq_left h, Option.getD_some]
  · simp only [absTapeWire, dite_eq_right h, hOff, List.getElem?_ofFn, Option.getD_none]

theorem absTapeWire_val {tapeWidth n : ℕ} (base : Fin (I.messageWidth + tapeWidth) → Fin n)
    (hBase : ∀ i, (base i).val = i.val) (off : Fin n) (addr : ℕ) :
    (absTapeWire base off addr).val = if addr < tapeWidth then I.messageWidth + addr else off.val := by
  unfold absTapeWire
  split <;> simp only [hBase, tapeInput, Fin.val_natAdd]

def constJob (n : ℕ) (b : Bool) : Step n 1 := Step.noInputs (constBitCircuit 0 b)

def constantBatch {input n : ℕ} (N : Network input n) :
    Network input (Network.batchWidth n 1 2) :=
  N.batch 2 (fun i => constJob n (i = 1))

def constWire {n : ℕ} (b : Bool) : Fin (Network.batchWidth n 1 2) :=
  Network.batchOutputWire (if b then (1 : Fin 2) else 0) 0

theorem registers_constWire {input n : ℕ} (N : Network input n) (x : def_bits input) (b : Bool) :
    (constantBatch N).registers x (constWire b) = b := by
  rw [constantBatch, constWire, Network.registers_batchOutput]
  cases b <;> rfl

theorem constWire_val {n : ℕ} (b : Bool) : (constWire (n := n) b).val = n + b.toNat := by
  cases b <;> simp [constWire]

theorem gateCost_constantBatch {input n : ℕ} (N : Network input n) :
    (constantBatch N).gateCost = N.gateCost + 2 := by
  rw [constantBatch, Network.gateCost_batch]
  simp only [constJob, Step.noInputs, circuitGateCost_constBitCircuit, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

def constantsRawSteps : List RawStep := [(constJob 0 false).raw, (constJob 0 true).raw]

theorem rawSteps_constantBatch {input n : ℕ} (N : Network input n) :
    (constantBatch N).rawSteps = N.rawSteps ++ constantsRawSteps := by
  rw [constantBatch, Network.rawSteps_batch]
  rfl

/-- The seed jobs are independent, so the initial network evaluates each once. -/
def seedBatch (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) :
    Network (I.messageWidth + tapeWidth)
      (Network.batchWidth (I.messageWidth + tapeWidth) (C.nativeLength I) (C.seedBlockCount I)) :=
  Network.start.batch _ (seedJob pk fit prefixFits)

def seedWire (C : Configuration) (I : Instance) {tapeWidth : ℕ}
    (p : SeedLocation C I) (bit : Fin (C.nativeLength I)) :
    Fin (Network.batchWidth (I.messageWidth + tapeWidth) (C.nativeLength I) (C.seedBlockCount I)) :=
  Network.batchOutputWire (seedOrdinal C I p) bit

theorem seedWire_val (p : SeedLocation C I) (b : Fin (C.nativeLength I)) {tapeWidth : ℕ} :
    (seedWire C I (tapeWidth := tapeWidth) p b).val =
      I.messageWidth + tapeWidth +
        ((p.1.1.val * C.matrixTypes I + p.1.2.val) * C.matrixSide I + p.2.val) *
          C.nativeLength I + b.val := by
  rw [seedWire, Network.val_batchOutputWire, seedOrdinal_val]

theorem registers_seedWire (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth)
    {E : EncryptionState C I} (hE : encryptionState pk x (List.ofFn r) = some E)
    (p : SeedLocation C I) (b : Fin (C.nativeLength I)) :
    (seedBatch pk fit prefixFits).registers (bitsAppend x r) (seedWire C I p b) =
      E.seeds p.1.1 p.1.2 p.2 b := by
  rw [seedBatch, seedWire, Network.registers_batchOutput]
  exact congrFun (encryptionState_seeds pk fit prefixFits x r hE p) b

theorem rawSteps_seedBatch (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) :
    (seedBatch pk fit prefixFits).rawSteps =
      seedRawSteps C I (List.ofFn (List.ofFn ∘ pk.wirings)) := by
  rw [seedBatch, Network.rawSteps_batch, seedRawSteps_eq pk fit prefixFits]
  rfl

theorem gateCost_seedBatch (pk : PublicKey C I) (valid : C.Valid) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) :
    (seedBatch pk fit prefixFits).gateCost ≤ C.seedBlockCount I * (C.seedTapeWidth I + 2) := by
  rw [seedBatch, Network.gateCost_batch]
  change 0 + _ ≤ _
  rw [Nat.zero_add]
  exact (Finset.sum_le_sum fun i _ => gateCost_seedCircuit pk valid ((seedOrdinal C I).symm i).1.1).trans_eq
    (by simp)

def rawStepWidth (s : RawStep) : ℕ := s.2.2.length

def rawStepCharge (s : RawStep) : ℕ := 2 * rawStepWidth s + 3 * s.2.1.length

def rawStepCap (input : ℕ) (steps : List RawStep) : ℕ :=
  3 * input + (steps.map rawStepCharge).sum

theorem rawStepCap_fits {input n : ℕ} (N : Network input n) :
    input + 2 * n + N.gateCost ≤ rawStepCap input N.rawSteps := by
  induction N with
  | start =>
    simp only [Network.gateCost, Network.rawSteps, rawStepCap, List.map_nil, List.sum_nil, add_zero]
    omega
  | @extend n o N S ih =>
    have h := circuitSize_le_of_gateCount S.circuit le_rfl
    rw [circuitSize_eq_ports_add_gateCost] at h
    have hOutputs : S.circuit.code.2.length = o := List.length_ofFn
    have hGates := Circuit.length_code_fst S.circuit
    unfold rawStepCap at *
    simp only [Network.rawSteps, Network.gateCost, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, rawStepCharge, rawStepWidth,
      Step.raw, hGates, hOutputs] at *
    omega

theorem computable_rawStepCap {α : Type} {enc : α ↪ List Bool} {input : α → ℕ} {steps : α → List RawStep}
    (hIn : ComputableInPolyTime input enc encUnary)
    (hSteps : ComputableInPolyTime steps enc (encList rawStepEncoding)) :
    ComputableInPolyTime (fun a => rawStepCap (input a) (steps a)) enc encUnary := by
  let s : ComputableInPolyTime (fun s : RawStep => s) rawStepEncoding rawStepEncoding := id'
  have charge : ComputableInPolyTime rawStepCharge rawStepEncoding encUnary :=
    unary_add' (unary_mul' (const 2) ((length_list encNat).comp s.snd'.snd'))
      (unary_mul' (const 3) ((length_list _).comp s.snd'.fst'))
  have sum := unary_sum.comp ((map charge).comp hSteps)
  exact unary_add' (unary_mul' (const 3) hIn) sum

def printSteps (inputs : ℕ) (steps : List RawStep) (outputs : List ℕ) : List Bool :=
  rawOutput inputs (rawStepCap inputs steps) steps outputs

theorem computable_printSteps {α : Type} {enc : α ↪ List Bool} {input : α → ℕ}
    {steps : α → List RawStep} {outputs : α → List ℕ}
    (hIn : ComputableInPolyTime input enc encUnary)
    (hSteps : ComputableInPolyTime steps enc (encList rawStepEncoding))
    (hOut : ComputableInPolyTime outputs enc (encList encNat)) :
    ComputableInPolyTime (fun a => printSteps (input a) (steps a) (outputs a)) enc encBits :=
  computable_rawOutput hIn (computable_rawStepCap hIn hSteps) hSteps hOut

theorem printSteps_word {inputs n o : ℕ} (N : Network inputs n) (output : Fin o → Fin n) :
    printSteps inputs N.rawSteps (List.ofFn fun i => (output i).val) = circuitWord (N.outputCircuit output) :=
  rawOutput_word N output (rawStepCap_fits N)

end Obfuscation.FE1.PublicWorkNetwork

end
