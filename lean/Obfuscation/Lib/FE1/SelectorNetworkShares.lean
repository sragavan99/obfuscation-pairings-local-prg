module

public import Obfuscation.Lib.FE1.SelectorNetworkWeights
public import Obfuscation.Lib.FE1.PublicWorkStep

/-!
Outside Lean: Lean's `Fin.append_left`, `Fin.append_right`, `Fin.addCases`,
and Mathlib's `finProdFinEquiv` and finite sum laws.
This file checks the phase that produces the two written shares for each
selector pair and digit. The row scalars, omitted-entry bases and masks
are existing registers, and all future slots reuse the written outputs.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network

abbrev ShareIndex (S : SelectionInstructions) := Pair S × SelectorDigit S.matchingCap
abbrev shareCount (S : SelectionInstructions) := S.triples * S.digitBase

abbrev shareOrdinal (S : SelectionInstructions) (x : ShareIndex S) : Fin (shareCount S) :=
  finProdFinEquiv (finProdFinEquiv x.1, x.2)

def shareIndex (S : SelectionInstructions) (idx : Fin (shareCount S)) : ShareIndex S :=
  let x := finProdFinEquiv.symm idx
  (finProdFinEquiv.symm x.1, x.2)

@[simp] theorem shareIndex_ordinal (S : SelectionInstructions) (x : ShareIndex S) :
    shareIndex S (shareOrdinal S x) = x := by simp [shareIndex]

variable {F : def_pairing} {κ n : ℕ} (S : SelectionInstructions)

/-- The public tape references and the group data supplied by the previous quadratic phase. -/
structure ShareInputs (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) (n : ℕ) where
  tape : ℕ → Fin n
  row : Fin 2 → Fin (F.scalarLength κ) → Fin n
  baseTwo : Pair S → Fin (F.elementLength .two κ) → Fin n
  baseOne : Pair S → Fin 2 → Fin (F.elementLength .one κ) → Fin n

/-- The local scalar, digit and word operations used by the written shares. -/
structure ShareCircuits (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) where
  mul : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ)
  add : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ)
  sub : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ)
  digit : Bool → SelectorDigit S.matchingCap → def_circuit S.digitWidth (F.scalarLength κ)
  write : (s : PairingSide) → def_circuit (F.elementLength s κ) (F.elementLength s κ + 1)

structure ShareCircuits.Valid {S : SelectionInstructions} (A : ShareCircuits F κ S) (old : EncodedGroup F κ) : Prop where
  mul : ∀ a b : old.Scalar, evalCircuit A.mul (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a * b)
  add : ∀ a b : old.Scalar, evalCircuit A.add (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a + b)
  sub : ∀ a b : old.Scalar, evalCircuit A.sub (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a - b)
  digit : ∀ (high : Bool) (guess : SelectorDigit S.matchingCap) (word : def_bits S.digitWidth),
    evalCircuit (A.digit high guess) word = scalarWord (SelectorDigitCircuit.digitValue high S.digitWidth
      (xorSelectorDigit guess (BitString.equivFin _ word)).val : old.Scalar)
  write : ∀ (s : PairingSide) (w : def_bits (F.elementLength s κ)),
    evalCircuit (A.write s) w = selectorWriteEncodedElement F κ s w

/-- Decode a shift word in the same representation as the digit family. -/
theorem pairingNatWord_decode {e : ℕ} (word : def_bits e) : pairingNatWord e (BitString.equivFin e word).val = word := by
  funext i
  exact BitString.testBit_equivFin word i

/-- Form the three encoded fields in exactly the selector payload's order. -/
def joinWrittenSteps (two : Step n (F.elementLength .two κ + 1))
    (one₀ one₁ : Step n (F.elementLength .one κ + 1)) : Step n (SelectorPayWidth F κ) :=
  (two.parallel (one₀.parallel one₁)).outputMap (Fin.cast (by
    simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
    omega))

@[simp] theorem evaluate_joinWrittenSteps (two : Step n (F.elementLength .two κ + 1))
    (one₀ one₁ : Step n (F.elementLength .one κ + 1)) (r : def_bits n) :
    (joinWrittenSteps two one₀ one₁).evaluate r =
      selectorJoinShareFields (two.evaluate r) (one₀.evaluate r) (one₁.evaluate r) := by
  simp only [joinWrittenSteps, Step.evaluate_outputMap, Step.evaluate_parallel, selectorJoinShareFields,
    Function.comp_def]

@[simp] theorem gateCost_joinWrittenSteps (two : Step n (F.elementLength .two κ + 1))
    (one₀ one₁ : Step n (F.elementLength .one κ + 1)) :
    circuitGateCost (joinWrittenSteps two one₀ one₁).circuit = circuitGateCost two.circuit +
      (circuitGateCost one₀.circuit + circuitGateCost one₁.circuit) := by
  simp only [joinWrittenSteps, Step.gateCost_outputMap, Step.gateCost_parallel]

def combineExponent (A : ShareCircuits F κ S) (high : Bool)
    (digit mask : Step n (F.scalarLength κ)) : Step n (F.scalarLength κ) :=
  (digit.parallel mask).serial (if high then A.add else A.sub)

def rowExponent (A : ShareCircuits F κ S) (high : Bool)
    (row digit mask : Step n (F.scalarLength κ)) : Step n (F.scalarLength κ) :=
  combineExponent S A high ((row.parallel digit).serial A.mul) mask

def writeField (A : ShareCircuits F κ S) (old : EncodedGroup F κ) (high : Bool) (side : PairingSide)
    (base : Step n (F.elementLength side κ)) (exponent : Step n (F.scalarLength κ)) :
    Step n (F.elementLength side κ + 1) :=
  let group := exponent.serial (old.bracketCircuit side)
  (if high then (base.parallel group).serial (old.addCircuit side) else group).serial (A.write side)

/-- Circuit for one written share from references to its digit, row, mask and base words. -/
def writtenShareStep (A : ShareCircuits F κ S) (old : EncodedGroup F κ) (high : Bool)
    (digit : Step n (F.scalarLength κ)) (row : Fin 2 → Step n (F.scalarLength κ))
    (mask : Fin 3 → Step n (F.scalarLength κ))
    (base₂ : Step n (F.elementLength .two κ)) (base₁ : Fin 2 → Step n (F.elementLength .one κ)) :
    Step n (SelectorPayWidth F κ) :=
  let two := writeField S A old high .two base₂ (combineExponent S A high digit (mask 0))
  let one := fun i => writeField S A old high .one (base₁ i) (rowExponent S A high (row i) digit (mask i.succ))
  joinWrittenSteps two (one 0) (one 1)

theorem evaluate_writtenShareStep (A : ShareCircuits F κ S) (old : EncodedGroup F κ) (good : A.Valid old)
    (high : Bool) (digit : Step n (F.scalarLength κ)) (row : Fin 2 → Step n (F.scalarLength κ))
    (mask : Fin 3 → Step n (F.scalarLength κ))
    (base₂ : Step n (F.elementLength .two κ)) (base₁ : Fin 2 → Step n (F.elementLength .one κ))
    (regs : def_bits n) (d : SelectorDigit S.matchingCap) (r : Fin 2 → old.Scalar)
    (m : old.Scalar × (Fin 2 → old.Scalar)) (base : SelectorEncodedTriple F κ)
    (hDigit : digit.evaluate regs = scalarWord
      (SelectorDigitCircuit.digitValue high S.digitWidth d.val : old.Scalar))
    (hRow : ∀ i, (row i).evaluate regs = scalarWord (r i))
    (hMask₂ : (mask 0).evaluate regs = scalarWord m.1)
    (hMask₁ : ∀ i : Fin 2, (mask i.succ).evaluate regs = scalarWord (m.2 i))
    (hBase₂ : base₂.evaluate regs = base.1) (hBase₁ : ∀ i, (base₁ i).evaluate regs = base.2 i) :
    (writtenShareStep S A old high digit row mask base₂ base₁).evaluate regs =
      selectorWriteEncodedShare F κ (if high then selectorEncodedHighShare old base r m d
        else selectorEncodedLowShare old r m d) := by
  cases high
  · simp only [Bool.false_eq_true, ite_false, writtenShareStep, evaluate_joinWrittenSteps, writeField,
      Step.evaluate_serial, rowExponent, combineExponent, hDigit, Step.evaluate_parallel, hRow,
      hMask₂, hMask₁, good.mul, good.sub, EncodedGroup.eval_bracketCircuit, good.write,
      selectorEncodedLowShare_components, selectorWriteEncodedShare]
    rfl
  · simp only [ite_true, writtenShareStep, evaluate_joinWrittenSteps, writeField, Step.evaluate_serial,
      rowExponent, combineExponent, hDigit, Step.evaluate_parallel, hRow, hMask₂, hMask₁, hBase₂,
      hBase₁, good.mul, good.add, EncodedGroup.eval_bracketCircuit, EncodedGroup.eval_addCircuit,
      good.write, selectorEncodedHighShare_components, selectorWriteEncodedShare]
    rfl

def shareStep (A : ShareCircuits F κ S) (old : EncodedGroup F κ) (W : ShareInputs F κ S n)
    (j : Fin (shareCount S)) : Step (WeightsWidth S F κ n (F.scalarLength κ)) (columnWidth (SelectorPayWidth F κ)) :=
  let (pair, guess) := shareIndex S j
  let lift := weightsInputWire (F := F) (κ := κ) (n := n) (w := F.scalarLength κ) S
  let row := fun i => Step.read (lift ∘ W.row i)
  let mask := fun i => Step.read (maskWire S pair i)
  let base₂ := Step.read (lift ∘ W.baseTwo pair)
  let base₁ := fun i => Step.read (lift ∘ W.baseOne pair i)
  let write := fun high =>
    let shift := Step.read (fun i : Fin S.digitWidth =>
      lift (W.tape (S.shiftStart pair (if high then 0 else 1) + i.val)))
    let digit := shift.serial (A.digit high guess)
    writtenShareStep S A old high digit row mask base₂ base₁
  (write true).parallel (write false)

abbrev SharesWidth (F : def_pairing) (κ n : ℕ) :=
  batchWidth (WeightsWidth S F κ n (F.scalarLength κ)) (columnWidth (SelectorPayWidth F κ)) (shareCount S)

/-- Add the two serialized shares for every pair and every guess. -/
def sharesNetwork {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell) (B : ShareCircuits F κ S)
    (old : EncodedGroup F κ) (W : ShareInputs F κ S n) (N : Network input n) :
    Network input (SharesWidth S F κ n) :=
  (weightsNetwork S A N W.tape).batch _ (shareStep S B old W)

def writtenShareWire (index : ShareIndex S) (side : Fin 2) (bit : Fin (SelectorPayWidth F κ)) :
    Fin (SharesWidth S F κ n) :=
  batchOutputWire (shareOrdinal S index) (columnWire side bit)

theorem sharesNetwork_registers {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (old next : EncodedGroup F κ) (hA : A.Valid old next) (hB : B.Valid old)
    (W : ShareInputs F κ S n) (N : Network input n) (x : def_bits input) (bits : List Bool)
    (row : Fin 2 → old.Scalar) (base : Pair S → SelectorEncodedTriple F κ)
    (hTape : ∀ i, N.registers x (W.tape i) = bits[i]?.getD false)
    (hRow : ∀ i b, N.registers x (W.row i b) = scalarWord (row i) b)
    (hBase₂ : ∀ pair b, N.registers x (W.baseTwo pair b) = (base pair).1 b)
    (hBase₁ : ∀ pair i b, N.registers x (W.baseOne pair i b) = (base pair).2 i b)
    (idx : ShareIndex S) (side : Fin 2) (b : Fin (SelectorPayWidth F κ)) :
    let words := S.selectorDrawWords F κ ell bits
    (sharesNetwork S A B old W N).registers x (writtenShareWire S idx side b) =
      (if side = 0 then
        selectorWriteEncodedShare F κ (selectorEncodedHighShare old (base idx.1) row
          (words.encodedMasks old idx.1) (xorSelectorDigit idx.2 (words.decodedShifts idx.1).1))
       else selectorWriteEncodedShare F κ (selectorEncodedLowShare old row
          (words.encodedMasks old idx.1) (xorSelectorDigit idx.2 (words.decodedShifts idx.1).2))) b := by
  let words := S.selectorDrawWords F κ ell bits
  let regs := (weightsNetwork (F := F) (κ := κ) S A N W.tape).registers x
  let lift := weightsInputWire (F := F) (κ := κ) (n := n) (w := F.scalarLength κ) S
  let rowJob := fun i => Step.read (lift ∘ W.row i)
  let maskJob := fun i => Step.read (maskWire (F := F) (κ := κ) (n := n) (w := F.scalarLength κ) S idx.1 i)
  let base₂Job := Step.read (lift ∘ W.baseTwo idx.1)
  let base₁Job := fun i => Step.read (lift ∘ W.baseOne idx.1 i)
  let shiftWord := fun (high : Bool) => if high then (words.shifts idx.1).1 else (words.shifts idx.1).2
  let digitJob := fun high =>
    (Step.read (fun i : Fin S.digitWidth => lift (W.tape (S.shiftStart idx.1 (if high then 0 else 1) + i.val)))).serial
      (B.digit high idx.2)
  have hRowJob (i : Fin 2) : (rowJob i).evaluate regs = scalarWord (row i) := by
    funext t
    simp only [rowJob, Step.evaluate_read, Function.comp_apply, regs, lift, weightsNetwork_registers_input, hRow]
  have hBase₂Job : base₂Job.evaluate regs = (base idx.1).1 := by
    funext t
    simp only [base₂Job, Step.evaluate_read, Function.comp_apply, regs, lift, weightsNetwork_registers_input, hBase₂]
  have hBase₁Job (i : Fin 2) : (base₁Job i).evaluate regs = (base idx.1).2 i := by
    funext t
    simp only [base₁Job, Step.evaluate_read, Function.comp_apply, regs, lift, weightsNetwork_registers_input, hBase₁]
  have hMask₂Job : (maskJob 0).evaluate regs = scalarWord (words.encodedMasks old idx.1).1 := by
    funext t
    exact weightsNetwork_registers_mask S A N W.tape x bits hTape old next hA idx.1 0 t
  have hMask₁Job (i : Fin 2) : (maskJob i.succ).evaluate regs = scalarWord ((words.encodedMasks old idx.1).2 i) := by
    funext t
    exact weightsNetwork_registers_mask S A N W.tape x bits hTape old next hA idx.1 i.succ t
  have hDigitJob (high : Bool) : (digitJob high).evaluate regs = scalarWord
      (SelectorDigitCircuit.digitValue high S.digitWidth
        (xorSelectorDigit idx.2 (BitString.equivFin _ (shiftWord high))).val : old.Scalar) := by
    have h : (regs ∘ fun i : Fin S.digitWidth => lift (W.tape (S.shiftStart idx.1 (if high then 0 else 1) + i.val))) =
        shiftWord high := by
      funext t
      cases high <;> simp only [Function.comp_apply, regs, lift, weightsNetwork_registers_input, hTape,
        shiftWord, words, SelectionInstructions.selectorDrawWords, Bool.false_eq_true, ite_false, ite_true, get_tapeWord]
    simp only [digitJob, Step.evaluate_read, Step.evaluate_serial, h, hB.digit]
  intro _
  rw [sharesNetwork, writtenShareWire, registers_batchOutput]
  change (shareStep S B old W (shareOrdinal S idx)).evaluate regs (columnWire side b) = _
  simp only [shareStep, shareIndex_ordinal, Step.evaluate_parallel]
  have hHi := evaluate_writtenShareStep S B old hB true (digitJob true) rowJob maskJob base₂Job base₁Job regs
    (xorSelectorDigit idx.2 (words.decodedShifts idx.1).1) row (words.encodedMasks old idx.1) (base idx.1)
    (hDigitJob true) hRowJob hMask₂Job hMask₁Job hBase₂Job hBase₁Job
  have hLo := evaluate_writtenShareStep S B old hB false (digitJob false) rowJob maskJob base₂Job base₁Job regs
    (xorSelectorDigit idx.2 (words.decodedShifts idx.1).2) row (words.encodedMasks old idx.1) (base idx.1)
    (hDigitJob false) hRowJob hMask₂Job hMask₁Job hBase₂Job hBase₁Job
  change bitsAppend ((writtenShareStep S B old true (digitJob true) rowJob maskJob base₂Job base₁Job).evaluate regs)
    ((writtenShareStep S B old false (digitJob false) rowJob maskJob base₂Job base₁Job).evaluate regs)
      (columnWire side b) = _
  rw [hHi, hLo]
  fin_cases side
  · exact Fin.append_left ..
  · exact Fin.append_right ..

theorem sharesNetwork_rawSteps {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (old : EncodedGroup F κ) (W : ShareInputs F κ S n) (N : Network input n) :
    (sharesNetwork S A B old W N).rawSteps = (weightsNetwork (F := F) (κ := κ) S A N W.tape).rawSteps ++
      List.ofFn (fun i => (shareStep S B old W i).raw) := by
  simp only [sharesNetwork, rawSteps_batch]

theorem sharesNetwork_registers_weights {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (old : EncodedGroup F κ) (W : ShareInputs F κ S n) (N : Network input n)
    (x : def_bits input) (i : Fin (WeightsWidth S F κ n (F.scalarLength κ))) :
    (sharesNetwork S A B old W N).registers x (batchInputWire i) =
      (weightsNetwork (F := F) (κ := κ) S A N W.tape).registers x i := by
  exact registers_batchInput ..

/-- The charge for one pair and guess, including both written shares. -/
def writtenSharesCost (B : ShareCircuits F κ S) (digitBudget : ℕ) : ℕ :=
  6 * digitBudget + 4 * circuitGateCost B.mul + 3 * circuitGateCost B.add + 3 * circuitGateCost B.sub +
    9 * F.gateBound κ + 30 + 2 * circuitGateCost (B.write .two) + 4 * circuitGateCost (B.write .one)

theorem gateCost_shareStep_le (B : ShareCircuits F κ S) (old : EncodedGroup F κ) (W : ShareInputs F κ S n)
    (digitBudget : ℕ) (hDigit : ∀ h d, circuitGateCost (B.digit h d) ≤ digitBudget) (i : Fin (shareCount S)) :
    circuitGateCost (shareStep S B old W i).circuit ≤ writtenSharesCost S B digitBudget := by
  have add (s) := (circuitGateCost_le_circuitSize (old.addCircuit s)).trans (old.circuitSize_addCircuit_le s)
  have bracket (s) := (circuitGateCost_le_circuitSize (old.bracketCircuit s)).trans (old.circuitSize_bracketCircuit_le s)
  have high := hDigit true (shareIndex S i).2
  have low := hDigit false (shareIndex S i).2
  have a₁ := add .one
  have a₂ := add .two
  have b₁ := bracket .one
  have b₂ := bracket .two
  simp [shareStep, writtenShareStep, writeField, combineExponent, rowExponent, writtenSharesCost]
  omega

theorem sharesNetwork_gateCost_le {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (old : EncodedGroup F κ) (W : ShareInputs F κ S n) (N : Network input n)
    (digitBudget : ℕ) (hDigit : ∀ h d, circuitGateCost (B.digit h d) ≤ digitBudget) :
    (sharesNetwork S A B old W N).gateCost ≤ (weightsNetwork (F := F) (κ := κ) S A N W.tape).gateCost +
      shareCount S * writtenSharesCost S B digitBudget := by
  rw [sharesNetwork, gateCost_batch]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin (shareCount S), writtenSharesCost S B digitBudget :=
      Finset.sum_le_sum (fun i _ => gateCost_shareStep_le S B old W digitBudget hDigit i)
    _ = _ := by simp

end Obfuscation.FE1.SelectorNetwork

end
