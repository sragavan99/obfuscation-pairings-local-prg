module

public import Obfuscation.Lib.FE1.SelectorNetworkShares
import Obfuscation.Lib.FE1.SelectorOrderLaw

/-!
Outside Lean: Lean's `Fin.append_left`, `List.ofFn_getElem_eq_map`,
and Mathlib's finite-sum bounds and natural multiplication monotonicity.
This file checks the complete selector network. The last two batches read
shared repaired weights, shifted digits, and written payload bits and emit
the canonical scalar words of the two next-level lists in their public order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network

variable {F : def_pairing} {κ n : ℕ} (S : SelectionInstructions)

/-- Circuits for weights in a shifted slot and payload bits in the next group. -/
structure EntryCircuits (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) where
  mul : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ)
  digit : SelectorDigit S.matchingCap → def_circuit S.digitWidth (F.scalarLength κ)
  bit : def_circuit 1 (F.scalarLength κ)

structure EntryCircuits.Valid {S : SelectionInstructions} (A : EntryCircuits F κ S) (next : EncodedGroup F κ) : Prop where
  mul : ∀ a b : next.Scalar, evalCircuit A.mul (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a * b)
  digit : ∀ (guess : SelectorDigit S.matchingCap) (word : def_bits S.digitWidth),
    evalCircuit (A.digit guess) word = scalarWord
      ((xorSelectorDigit guess (BitString.equivFin _ word)).val : next.Scalar)
  bit : ∀ b : Bool, evalCircuit A.bit (fun _ => b) = scalarWord (selectorBitValue b : next.Scalar)

abbrev leftSlotCount (F : def_pairing) (κ : ℕ) := (S.leftOrder F κ).length
abbrev rightSlotCount (F : def_pairing) (κ : ℕ) := (S.rightOrder F κ).length

abbrev LeftRegisters (F : def_pairing) (κ n : ℕ) :=
  batchWidth (SharesWidth S F κ n) (F.scalarLength κ) (leftSlotCount S F κ)
abbrev EntryRegisters (F : def_pairing) (κ n : ℕ) :=
  batchWidth (LeftRegisters S F κ n) (F.scalarLength κ) (rightSlotCount S F κ)

/-- Reference to one of the original registers after the mask, weight and share batches. -/
def sharesInputWire (i : Fin n) : Fin (SharesWidth S F κ n) :=
  batchInputWire (weightsInputWire S i)

def shiftStep (W : ShareInputs F κ S n) (pair : Pair S) (side : Fin 2) : Step (SharesWidth S F κ n) S.digitWidth :=
  Step.read (fun b => sharesInputWire S (W.tape (S.shiftStart pair side + b.val)))

def weightEntryStep (A : EntryCircuits F κ S) (guess : SelectorDigit S.matchingCap) (shifted : Bool)
    (shift : Step n S.digitWidth) (weight : Step n (F.scalarLength κ)) : Step n (F.scalarLength κ) :=
  if shifted then ((shift.serial (A.digit guess)).parallel weight).serial A.mul else weight

theorem evaluate_weightEntryStep (A : EntryCircuits F κ S) (next : EncodedGroup F κ) (good : A.Valid next)
    (guess : SelectorDigit S.matchingCap) (shifted : Bool) (shift : Step n S.digitWidth)
    (weight : Step n (F.scalarLength κ)) (r : def_bits n) (word : def_bits S.digitWidth) (v : next.Scalar)
    (hShift : shift.evaluate r = word) (hWeight : weight.evaluate r = scalarWord v) :
    (weightEntryStep S A guess shifted shift weight).evaluate r =
      scalarWord (if shifted then ((xorSelectorDigit guess (BitString.equivFin _ word)).val : next.Scalar) * v else v) := by
  cases shifted <;> simp [weightEntryStep, hShift, hWeight, good.digit, good.mul]

/-- Emit the scalar value of one public left-list slot. -/
def leftEntryStep (A : EntryCircuits F κ S) (next : EncodedGroup F κ) (W : ShareInputs F κ S n) :
    SelectorLeftSlot F κ S.matchingCap (Fin S.grids) (Fin S.matchings) → Step (SharesWidth S F κ n) (F.scalarLength κ)
  | .one => Step.noInputs (Boolean.wordConstCircuit 0 (scalarWord (1 : next.Scalar)))
  | .matrix pair guess bit out inner shifted =>
      weightEntryStep S A guess shifted (shiftStep S W pair 0)
        (Step.read (fun b => batchInputWire (repairedMatrixWire S ((bit, pair.1), guess) out inner b)))
  | .payload pair guess bit =>
      (Step.read (fun _ : Fin 1 => writtenShareWire S (pair, guess) 0 bit)).serial A.bit

/-- Emit the scalar value of one public right-list slot. -/
def rightEntryStep (A : EntryCircuits F κ S) (next : EncodedGroup F κ) (W : ShareInputs F κ S n) :
    SelectorRightSlot F κ S.matchingCap (Fin S.grids) (Fin S.matchings) → Step (SharesWidth S F κ n) (F.scalarLength κ)
  | .one => Step.noInputs (Boolean.wordConstCircuit 0 (scalarWord (1 : next.Scalar)))
  | .column pair guess bit inner shifted =>
      weightEntryStep S A guess shifted (shiftStep S W pair 1)
        (Step.read (fun b => batchInputWire (repairedColumnWire S ((bit, pair.2), guess) inner b)))
  | .payload pair guess bit =>
      (Step.read (fun _ : Fin 1 => writtenShareWire S (pair, guess) 1 bit)).serial A.bit

/-- The complete network for one selector starts from named existing registers. -/
def selectorNetwork {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell) (B : ShareCircuits F κ S)
    (C : EntryCircuits F κ S) (old next : EncodedGroup F κ) (W : ShareInputs F κ S n) (N : Network input n) :
    Network input (EntryRegisters S F κ n) :=
  let shares := sharesNetwork S A B old W N
  let left := shares.batch _ (fun i => leftEntryStep S C next W ((S.leftOrder F κ).get i))
  left.batch _ (fun i => Network.Step.widen (le_batchWidth ..) (rightEntryStep S C next W ((S.rightOrder F κ).get i)))

/-- Refer to a repaired weight after both list batches have run. -/
def selectorWeightsWire (i : Fin (WeightsWidth S F κ n (F.scalarLength κ))) : Fin (EntryRegisters S F κ n) :=
  batchInputWire (batchInputWire (batchInputWire i))

/-- Refer to an original input after all selector batches have run. -/
def selectorInputWire (i : Fin n) : Fin (EntryRegisters S F κ n) :=
  selectorWeightsWire S (weightsInputWire S i)

def leftEntryWire (i : Fin (leftSlotCount S F κ)) (b : Fin (F.scalarLength κ)) : Fin (EntryRegisters S F κ n) :=
  batchInputWire (batchOutputWire i b)

def rightEntryWire (i : Fin (rightSlotCount S F κ)) (b : Fin (F.scalarLength κ)) : Fin (EntryRegisters S F κ n) :=
  batchOutputWire i b

section Semantics

variable {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell) (B : ShareCircuits F κ S)
    (C : EntryCircuits F κ S) (old next : EncodedGroup F κ) (hA : A.Valid old next) (hB : B.Valid old) (hC : C.Valid next)
    (W : ShareInputs F κ S n) (N : Network input n) (x : def_bits input) (bits : List Bool)
    (row : Fin 2 → old.Scalar) (base : Pair S → SelectorEncodedTriple F κ)
    (hTape : ∀ i, N.registers x (W.tape i) = bits[i]?.getD false)
    (hRow : ∀ i b, N.registers x (W.row i b) = scalarWord (row i) b)
    (hBase₂ : ∀ pair b, N.registers x (W.baseTwo pair b) = (base pair).1 b)
    (hBase₁ : ∀ pair i b, N.registers x (W.baseOne pair i b) = (base pair).2 i b)

private theorem sharesInputWire_eval (i : Fin n) :
    (sharesNetwork S A B old W N).registers x (sharesInputWire S i) = N.registers x i := by
  rw [sharesInputWire, sharesNetwork_registers_weights, weightsNetwork_registers_input]

include hTape in
private theorem evaluate_shiftStep (pair : Pair S) (i : Fin 2) :
    (shiftStep S W pair i).evaluate ((sharesNetwork S A B old W N).registers x) =
      tapeWord S.digitWidth (S.shiftStart pair i) bits := by
  funext b
  simp only [shiftStep, Step.evaluate_read, Function.comp_apply, sharesInputWire_eval, hTape, get_tapeWord]

include hA hB hC hTape hRow hBase₂ hBase₁

theorem evaluate_leftEntryStep (slot : SelectorLeftSlot F κ S.matchingCap (Fin S.grids) (Fin S.matchings)) :
    let words := S.selectorDrawWords F κ ell bits
    (leftEntryStep S C next W slot).evaluate ((sharesNetwork S A B old W N).registers x) =
      scalarWord (selectorLeftSlotValue words.decodedShifts (words.encodedMatrix next)
        (fun pair guess => selectorWriteEncodedShare F κ (selectorEncodedHighShare old (base pair) row
          (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).1))) slot) := by
  let words := S.selectorDrawWords F κ ell bits
  let regs := (sharesNetwork S A B old W N).registers x
  intro _
  cases slot with
  | one => simp [leftEntryStep, selectorLeftSlotValue]
  | matrix pair guess bit out inner shifted =>
    have weight : (Step.read (fun b => batchInputWire (repairedMatrixWire S ((bit, pair.1), guess) out inner b))).evaluate regs =
        scalarWord (words.encodedMatrix next bit pair.1 guess out inner) := by
      funext b
      simp only [Step.evaluate_read, Function.comp_apply, regs, sharesNetwork_registers_weights]
      exact weightsNetwork_registers_matrix S A N W.tape x bits hTape old next hA ((bit, pair.1), guess) out inner b
    have shift := evaluate_shiftStep S A B old W N x bits hTape pair 0
    exact evaluate_weightEntryStep S C next hC guess shifted _ _ regs _ _ shift weight
  | payload pair guess bit =>
    have payload : (Step.read (fun _ : Fin 1 => writtenShareWire S (pair, guess) 0 bit)).evaluate regs =
        fun _ => selectorWriteEncodedShare F κ (selectorEncodedHighShare old (base pair) row
          (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).1)) bit := by
      funext _
      exact sharesNetwork_registers S A B old next hA hB W N x bits row base hTape hRow hBase₂ hBase₁ (pair, guess) 0 bit
    simp only [leftEntryStep, Step.evaluate_serial, show (sharesNetwork S A B old W N).registers x = regs from rfl,
      payload, hC.bit, selectorLeftSlotValue]
    rfl

theorem evaluate_rightEntryStep (slot : SelectorRightSlot F κ S.matchingCap (Fin S.grids) (Fin S.matchings)) :
    let words := S.selectorDrawWords F κ ell bits
    (rightEntryStep S C next W slot).evaluate ((sharesNetwork S A B old W N).registers x) =
      scalarWord (selectorRightSlotValue words.decodedShifts (words.encodedColumn next)
        (fun pair guess => selectorWriteEncodedShare F κ (selectorEncodedLowShare old row
          (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).2))) slot) := by
  let words := S.selectorDrawWords F κ ell bits
  let regs := (sharesNetwork S A B old W N).registers x
  intro _
  cases slot with
  | one => simp [rightEntryStep, selectorRightSlotValue]
  | column pair guess bit inner shifted =>
    have weight : (Step.read (fun b => batchInputWire (repairedColumnWire S ((bit, pair.2), guess) inner b))).evaluate regs =
        scalarWord (words.encodedColumn next bit pair.2 guess inner) := by
      funext b
      simp only [Step.evaluate_read, Function.comp_apply, regs, sharesNetwork_registers_weights]
      exact weightsNetwork_registers_column S A N W.tape x bits hTape old next hA ((bit, pair.2), guess) inner b
    have shift := evaluate_shiftStep S A B old W N x bits hTape pair 1
    exact evaluate_weightEntryStep S C next hC guess shifted _ _ regs _ _ shift weight
  | payload pair guess bit =>
    have payload : (Step.read (fun _ : Fin 1 => writtenShareWire S (pair, guess) 1 bit)).evaluate regs =
        fun _ => selectorWriteEncodedShare F κ (selectorEncodedLowShare old row
          (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).2)) bit := by
      funext _
      exact sharesNetwork_registers S A B old next hA hB W N x bits row base hTape hRow hBase₂ hBase₁ (pair, guess) 1 bit
    simp only [rightEntryStep, Step.evaluate_serial, show (sharesNetwork S A B old W N).registers x = regs from rfl,
      payload, hC.bit, selectorRightSlotValue]
    rfl

/-- The two lists of circuit outputs are the ciphertext selector's scalar words, in order. -/
theorem selectorNetwork_registers_entries :
    let net := selectorNetwork S A B C old next W N
    let entries := selectorEncodedEntries old next S (S.selectorDrawWords F κ ell bits) base row
    (List.ofFn (fun i : Fin (leftSlotCount S F κ) => fun b => net.registers x (leftEntryWire S i b)),
      List.ofFn (fun i : Fin (rightSlotCount S F κ) => fun b => net.registers x (rightEntryWire S i b))) =
        (entries.1.map scalarWord, entries.2.map scalarWord) := by
  intro net entries
  change (_, _) = ((selectorEncodedEntries old next S (S.selectorDrawWords F κ ell bits) base row).1.map scalarWord,
    (selectorEncodedEntries old next S (S.selectorDrawWords F κ ell bits) base row).2.map scalarWord)
  rw [selectorEncodedEntries_eq_maps]
  refine Prod.ext ?_ ?_
  · simp only [List.map_map]
    rw [← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i b
    simp only [net, selectorNetwork, leftEntryWire, registers_batchInput, registers_batchOutput]
    exact congrFun (evaluate_leftEntryStep S A B C old next hA hB hC W N x bits row base hTape hRow hBase₂ hBase₁ _) b
  · simp only [List.map_map]
    rw [← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i b
    simp only [net, selectorNetwork, rightEntryWire, registers_batchOutput, Network.Step.widen]
    let R := rightEntryStep S C next W ((S.rightOrder F κ).get i)
    let left := (sharesNetwork S A B old W N).batch (leftSlotCount S F κ)
      (fun i => leftEntryStep S C next W ((S.leftOrder F κ).get i))
    change evalCircuit R.circuit (left.registers x ∘ fun j => batchInputWire (R.wires j)) b = _
    have input_eq : (left.registers x ∘ fun j => batchInputWire (R.wires j)) =
        ((sharesNetwork S A B old W N).registers x ∘ R.wires) :=
      funext fun j => registers_batchInput _ _ _ x (R.wires j)
    rw [input_eq]
    exact congrFun (evaluate_rightEntryStep S A B C old next hA hB hC W N x bits row base hTape hRow hBase₂ hBase₁ _) b

omit hA hB hC hTape hRow hBase₂ hBase₁ in
theorem selectorNetwork_registers_weights (i : Fin (WeightsWidth S F κ n (F.scalarLength κ))) :
    (selectorNetwork S A B C old next W N).registers x (selectorWeightsWire S i) =
      (weightsNetwork (F := F) (κ := κ) S A N W.tape).registers x i := by
  simp only [selectorNetwork, selectorWeightsWire, registers_batchInput, sharesNetwork_registers_weights]

omit hA hB hC hTape hRow hBase₂ hBase₁ in
theorem selectorNetwork_registers_input (i : Fin n) :
    (selectorNetwork S A B C old next W N).registers x (selectorInputWire S i) = N.registers x i := by
  rw [selectorInputWire, selectorNetwork_registers_weights, weightsNetwork_registers_input]

end Semantics

/-- The number of emitted entries on each side is its specified public size. -/
theorem slotCounts : leftSlotCount S F κ = S.leftCount F κ ∧ rightSlotCount S F κ = S.rightCount F κ := by
  have h := selectorOrder_lengths F κ S.matchingCap (List.finRange S.grids) (List.finRange S.matchings)
  constructor
  · simpa only [leftSlotCount, SelectionInstructions.leftOrder, SelectionInstructions.leftCount,
      SelectionInstructions.triples, List.length_finRange] using h.1
  · simpa only [rightSlotCount, SelectionInstructions.rightOrder, SelectionInstructions.rightCount,
      SelectionInstructions.triples, List.length_finRange] using h.2.1

/-- A single digit and multiplication suffice for a shifted weight. The unshifted weight
is a reference to the existing repaired register. -/
theorem gateCost_weightEntryStep_le (A : EntryCircuits F κ S) (guess : SelectorDigit S.matchingCap)
    (shifted : Bool) (shift : Step n S.digitWidth) (weight : Step n (F.scalarLength κ)) (digitBudget : ℕ)
    (hDigit : circuitGateCost (A.digit guess) ≤ digitBudget) :
    circuitGateCost (weightEntryStep S A guess shifted shift weight).circuit ≤
      circuitGateCost shift.circuit + circuitGateCost weight.circuit + digitBudget + circuitGateCost A.mul := by
  cases shifted <;> simp [weightEntryStep] <;> omega

def entryCost (C : EntryCircuits F κ S) (digitBudget : ℕ) : ℕ :=
  2 + digitBudget + circuitGateCost C.mul + circuitGateCost C.bit

private theorem gateCost_leftEntryStep_le (C : EntryCircuits F κ S) (next : EncodedGroup F κ)
    (W : ShareInputs F κ S n) (digitBudget : ℕ) (hDigit : ∀ d, circuitGateCost (C.digit d) ≤ digitBudget)
    (slot : SelectorLeftSlot F κ S.matchingCap (Fin S.grids) (Fin S.matchings)) :
    circuitGateCost (leftEntryStep S C next W slot).circuit ≤ entryCost S C digitBudget := by
  cases slot with
  | one =>
    change 2 ≤ _
    unfold entryCost
    omega
  | matrix pair guess bit out inner shifted =>
    simp only [leftEntryStep]
    have h := gateCost_weightEntryStep_le S C guess shifted (shiftStep S W pair 0)
      (Step.read (fun b => batchInputWire (repairedMatrixWire S ((bit, pair.1), guess) out inner b))) digitBudget (hDigit guess)
    simp only [shiftStep, Step.gateCost_read, Nat.zero_add] at h
    refine h.trans ?_
    unfold entryCost
    omega
  | payload pair guess bit =>
    simp [leftEntryStep, entryCost]

private theorem gateCost_rightEntryStep_le (C : EntryCircuits F κ S) (next : EncodedGroup F κ)
    (W : ShareInputs F κ S n) (digitBudget : ℕ) (hDigit : ∀ d, circuitGateCost (C.digit d) ≤ digitBudget)
    (slot : SelectorRightSlot F κ S.matchingCap (Fin S.grids) (Fin S.matchings)) :
    circuitGateCost (rightEntryStep S C next W slot).circuit ≤ entryCost S C digitBudget := by
  cases slot with
  | one =>
    change 2 ≤ _
    unfold entryCost
    omega
  | column pair guess bit inner shifted =>
    simp only [rightEntryStep]
    have h := gateCost_weightEntryStep_le S C guess shifted (shiftStep S W pair 1)
      (Step.read (fun b => batchInputWire (repairedColumnWire S ((bit, pair.2), guess) inner b))) digitBudget (hDigit guess)
    simp only [shiftStep, Step.gateCost_read, Nat.zero_add] at h
    refine h.trans ?_
    unfold entryCost
    omega
  | payload pair guess bit =>
    simp [rightEntryStep, entryCost]

theorem selectorNetwork_gateCost_le {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (C : EntryCircuits F κ S) (old next : EncodedGroup F κ)
    (W : ShareInputs F κ S n) (N : Network input n) (digitBudget : ℕ)
    (hDigit : ∀ d, circuitGateCost (C.digit d) ≤ digitBudget) :
    (selectorNetwork S A B C old next W N).gateCost ≤ (sharesNetwork S A B old W N).gateCost +
      (leftSlotCount S F κ + rightSlotCount S F κ) * entryCost S C digitBudget := by
  have hLeft : (∑ i : Fin (leftSlotCount S F κ), circuitGateCost (leftEntryStep S C next W ((S.leftOrder F κ).get i)).circuit)
      ≤ leftSlotCount S F κ * entryCost S C digitBudget := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (Finset.sum_le_sum (fun i _ => gateCost_leftEntryStep_le S C next W digitBudget hDigit ((S.leftOrder F κ).get i)) :
        _ ≤ ∑ _ : Fin (leftSlotCount S F κ), entryCost S C digitBudget)
  have hRight : (∑ i : Fin (rightSlotCount S F κ), circuitGateCost (rightEntryStep S C next W ((S.rightOrder F κ).get i)).circuit)
      ≤ rightSlotCount S F κ * entryCost S C digitBudget := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (Finset.sum_le_sum (fun i _ => gateCost_rightEntryStep_le S C next W digitBudget hDigit ((S.rightOrder F κ).get i)) :
        _ ≤ ∑ _ : Fin (rightSlotCount S F κ), entryCost S C digitBudget)
  simp only [selectorNetwork, gateCost_batch, Network.Step.widen, Nat.add_mul, ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_left hLeft _) hRight

theorem slotCount_le (active : 0 < S.triples) :
    leftSlotCount S F κ + rightSlotCount S F κ ≤ 32 * SelectorPayloadLength F κ * shareCount S := by
  have h := selectorOrder_length_bound F κ S.matchingCap (List.finRange S.grids) (List.finRange S.matchings)
    (by simpa only [List.length_finRange, SelectionInstructions.triples] using active)
  rw [show 32 * SelectorPayloadLength F κ * shareCount S =
    32 * SelectorPayloadLength F κ * S.digitBase * S.triples by dsimp [shareCount]; ring]
  simpa only [leftSlotCount, rightSlotCount, SelectionInstructions.leftOrder, SelectionInstructions.rightOrder,
    List.length_finRange, SelectionInstructions.triples] using h

/-- Bound all additional gate incidences of one selector by its field draws and public pair and
slot counts, leaving the original network's cost additive. -/
theorem selectorNetwork_totalGateCost_le {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (C : EntryCircuits F κ S) (old next : EncodedGroup F κ)
    (W : ShareInputs F κ S n) (N : Network input n) (oldDigitBudget nextDigitBudget : ℕ)
    (hOld : ∀ high d, circuitGateCost (B.digit high d) ≤ oldDigitBudget)
    (hNext : ∀ d, circuitGateCost (C.digit d) ≤ nextDigitBudget) (active : 0 < S.triples) :
    (selectorNetwork S A B C old next W N).gateCost ≤ N.gateCost +
      maskCount S * circuitGateCost A.drawOld +
      matrixCount F κ S * (4 * circuitGateCost A.drawNext + circuitGateCost A.repairMatrix) +
      columnCount F κ S * (2 * circuitGateCost A.drawNext + circuitGateCost A.repairColumn) +
      shareCount S * (writtenSharesCost S B oldDigitBudget +
        32 * SelectorPayloadLength F κ * entryCost S C nextDigitBudget) := by
  have h := (selectorNetwork_gateCost_le S A B C old next W N nextDigitBudget hNext).trans
    (Nat.add_le_add (sharesNetwork_gateCost_le S A B old W N oldDigitBudget hOld)
      (Nat.mul_le_mul_right _ (slotCount_le (F := F) (κ := κ) S active)))
  rw [weightsNetwork_gateCost] at h
  simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc] using h

theorem selectorNetwork_rawSteps {input ell : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (B : ShareCircuits F κ S) (C : EntryCircuits F κ S) (old next : EncodedGroup F κ)
    (W : ShareInputs F κ S n) (N : Network input n) :
    (selectorNetwork S A B C old next W N).rawSteps = (sharesNetwork S A B old W N).rawSteps ++
      List.ofFn (fun i => (leftEntryStep S C next W ((S.leftOrder F κ).get i)).raw) ++
      List.ofFn (fun i => (rightEntryStep S C next W ((S.rightOrder F κ).get i)).raw) := by
  simp only [selectorNetwork, rawSteps_batch, Network.Step.raw_widen]

end Obfuscation.FE1.SelectorNetwork

end
