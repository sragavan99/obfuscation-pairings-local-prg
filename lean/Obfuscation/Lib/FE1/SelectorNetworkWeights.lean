module

public import Obfuscation.Lib.FE1.PublicWorkBatch
public import Obfuscation.Lib.FE1.SelectorEntryCircuit
import Mathlib.Tactic.Ring

/-!
Outside Lean: Lean's `Fin.addCases`, `Fin.append_left`, `Fin.append_right`,
`List.getElem?_drop`, and Mathlib's `finProdFinEquiv` and finite sum laws.
This file checks the selector network phases for the three masks per pair,
all repaired matrices per grid and all repaired columns per matching. Each
weight draw has its own public tape offset and is computed once before use.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network

abbrev Pair (S : SelectionInstructions) := Fin S.grids × Fin S.matchings
abbrev MatrixIndex (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) :=
  (SelectorPayloadBit F κ × Fin S.grids) × SelectorDigit S.matchingCap
abbrev ColumnIndex (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) :=
  (SelectorPayloadBit F κ × Fin S.matchings) × SelectorDigit S.matchingCap
abbrev matrixCount (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) :=
  (SelectorPayloadLength F κ * S.grids) * S.digitBase
abbrev columnCount (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) :=
  (SelectorPayloadLength F κ * S.matchings) * S.digitBase
abbrev maskCount (S : SelectionInstructions) := S.triples * 3

abbrev matrixWidth (w : ℕ) := (w + w) + (w + w)
abbrev columnWidth (w : ℕ) := w + w

/-- The two adjacent words of a column, indexed one field at a time. -/
def columnBit {w : ℕ} (bit : Fin (columnWidth w)) : Fin 2 × Fin w :=
  Fin.addCases (fun b => (0, b)) (fun b => (1, b)) bit

/-- The four adjacent words of a row-major matrix, indexed one field at a time. -/
def matrixBit {w : ℕ} (bit : Fin (matrixWidth w)) : Fin 2 × Fin 2 × Fin w :=
  Fin.addCases (fun b => (0, columnBit b)) (fun b => (1, columnBit b)) bit

def columnWire {w : ℕ} (i : Fin 2) (b : Fin w) : Fin (columnWidth w) :=
  if i = 0 then Fin.castAdd w b else Fin.natAdd w b

def matrixWire {w : ℕ} (i j : Fin 2) (b : Fin w) : Fin (matrixWidth w) :=
  columnWire i (columnWire j b)

theorem compose_columnBit {α : Type} {w : ℕ} (f : Fin 2 → Fin w → α) :
    (fun i => f (columnBit i).1 (columnBit i).2) = Fin.append (f 0) (f 1) := by
  funext b
  cases b using Fin.addCases with
  | left b => simp [columnBit]
  | right b =>
    simp only [columnBit, Fin.addCases_right, Fin.append_right]

theorem compose_matrixBit {α : Type} {w : ℕ} (f : Fin 2 → Fin 2 → Fin w → α) :
    (fun i => f (matrixBit i).1 (matrixBit i).2.1 (matrixBit i).2.2) =
      Fin.append (Fin.append (f 0 0) (f 0 1)) (Fin.append (f 1 0) (f 1 1)) := by
  funext b
  cases b using Fin.addCases with
  | left b => simpa [matrixBit] using congrFun (compose_columnBit (f 0)) b
  | right b =>
    simpa only [matrixBit, Fin.addCases_right, Fin.append_right] using congrFun (compose_columnBit (f 1)) b

theorem columnRow_apply {w : ℕ} (x : Fin 2 → def_bits w) (i : Fin 2) (b : Fin w) :
    bitsAppend (x 0) (x 1) (columnWire i b) = x i b := by
  fin_cases i
  · exact Fin.append_left _ _ b
  · exact Fin.append_right _ _ b

theorem matrixRow_apply {w : ℕ} (x : Fin 2 → Fin 2 → def_bits w) (i j : Fin 2) (b : Fin w) :
    bitsAppend (bitsAppend (x 0 0) (x 0 1)) (bitsAppend (x 1 0) (x 1 1)) (matrixWire i j b) = x i j b := by
  unfold matrixWire
  calc
    _ = bitsAppend (x i 0) (x i 1) (columnWire j b) :=
      columnRow_apply (fun i => bitsAppend (x i 0) (x i 1)) i _
    _ = _ := columnRow_apply (x i) j b

theorem get_tapeWord (bs : List Bool) (offset w : ℕ) (i : Fin w) :
    tapeWord w offset bs i = bs[offset + i.val]?.getD false := by
  simp [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The local circuits passed to the shared weight phase. The two groups can have different orders. -/
structure WeightCircuits (w ell : ℕ) where
  drawOld : def_circuit ell w
  drawNext : def_circuit ell w
  repairMatrix : def_circuit (matrixWidth w) (matrixWidth w)
  repairColumn : def_circuit (columnWidth w) (columnWidth w)

variable {F : def_pairing} {κ ell n : ℕ} (S : SelectionInstructions)

/-- Behavior required of the supplied scalar draws and repairs. -/
structure WeightCircuits.Valid (A : WeightCircuits (F.scalarLength κ) ell) (old next : EncodedGroup F κ) : Prop where
  drawOld : ∀ b : def_bits ell, evalCircuit A.drawOld b = scalarWord (old.draw b)
  drawNext : ∀ b : def_bits ell, evalCircuit A.drawNext b = scalarWord (next.draw b)
  repairMatrix : ∀ x : Matrix (Fin 2) (Fin 2) next.Scalar,
    evalCircuit A.repairMatrix (SelectorRepairCircuit.matrixWord next x) =
      SelectorRepairCircuit.matrixWord next (repairSelectorMatrix x)
  repairColumn : ∀ x : Fin 2 → next.Scalar,
    evalCircuit A.repairColumn (scalarRowWord x) = scalarRowWord (repairSelectorColumn x)

abbrev maskOrdinal (pair : Pair S) (field : Fin 3) : Fin (maskCount S) :=
  finProdFinEquiv (finProdFinEquiv pair, field)
abbrev matrixOrdinal (idx : MatrixIndex F κ S) : Fin (matrixCount F κ S) :=
  finProdFinEquiv (finProdFinEquiv idx.1, idx.2)
abbrev columnOrdinal (idx : ColumnIndex F κ S) : Fin (columnCount F κ S) :=
  finProdFinEquiv (finProdFinEquiv idx.1, idx.2)

def maskIndex (idx : Fin (maskCount S)) : Pair S × Fin 3 :=
  let x := finProdFinEquiv.symm idx
  (finProdFinEquiv.symm x.1, x.2)
def matrixIndex (idx : Fin (matrixCount F κ S)) : MatrixIndex F κ S :=
  let x := finProdFinEquiv.symm idx
  (finProdFinEquiv.symm x.1, x.2)
def columnIndex (idx : Fin (columnCount F κ S)) : ColumnIndex F κ S :=
  let x := finProdFinEquiv.symm idx
  (finProdFinEquiv.symm x.1, x.2)

theorem maskIndex_ordinal (pair : Pair S) (field : Fin 3) :
    maskIndex S (maskOrdinal S pair field) = (pair, field) := by simp [maskIndex]
theorem matrixIndex_ordinal (idx : MatrixIndex F κ S) :
    matrixIndex S (matrixOrdinal S idx) = idx := by simp [matrixIndex]
theorem columnIndex_ordinal (idx : ColumnIndex F κ S) :
    columnIndex S (columnOrdinal S idx) = idx := by simp [columnIndex]

/-- One mask word, indexed by its pair and field. -/
def maskStep {w : ℕ} (A : WeightCircuits w ell) (tape : ℕ → Fin n) (idx : Fin (maskCount S)) : Step n w :=
  let x := maskIndex S idx
  ⟨ell, fun i => tape (S.maskStart ell x.1 x.2 + i.val), A.drawOld⟩

/-- One repaired matrix. Its four consecutive rows are separate draws. -/
def matrixStep {w : ℕ} (A : WeightCircuits w ell) (tape : ℕ → Fin n)
    (idx : Fin (matrixCount F κ S)) : Step n (matrixWidth w) :=
  let x := matrixIndex S idx
  let inputs := fun i : Fin (matrixWidth ell) =>
    let b := matrixBit i
    tape (S.matrixStart ell x.1.1 x.1.2 x.2 b.1 b.2.1 + b.2.2.val)
  let draw := A.drawNext.parallel A.drawNext
  ⟨matrixWidth ell, inputs, A.repairMatrix.comp (draw.parallel draw)⟩

/-- One repaired column. Its two rows are separate draws. -/
def columnStep {w : ℕ} (A : WeightCircuits w ell) (tape : ℕ → Fin n)
    (idx : Fin (columnCount F κ S)) : Step n (columnWidth w) :=
  let x := columnIndex S idx
  ⟨columnWidth ell, fun i =>
    let b := columnBit i
    tape (S.columnStartAt ell x.1.1 x.1.2 x.2 b.1 + b.2.val), A.repairColumn.comp (A.drawNext.parallel A.drawNext)⟩

abbrev MaskWidth (n w : ℕ) := batchWidth n w (maskCount S)
abbrev MatricesWidth (F : def_pairing) (κ n w : ℕ) :=
  batchWidth (MaskWidth S n w) (matrixWidth w) (matrixCount F κ S)
abbrev WeightsWidth (F : def_pairing) (κ n w : ℕ) :=
  batchWidth (MatricesWidth S F κ n w) (columnWidth w) (columnCount F κ S)

/-- Lift source-register names through the mask and the two repaired weight batches. -/
def weightsInputWire {w : ℕ} (i : Fin n) : Fin (WeightsWidth S F κ n w) :=
  batchInputWire (batchInputWire (batchInputWire i))

/-- The selector's masks and repaired weights, produced once and retained through later use. -/
def weightsNetwork {w input : ℕ} (A : WeightCircuits w ell) (N : Network input n) (tape : ℕ → Fin n) :
    Network input (WeightsWidth S F κ n w) :=
  let masks := N.batch _ (maskStep S A tape)
  let matrices := masks.batch _ (matrixStep S A (batchInputWire ∘ tape))
  matrices.batch _ (columnStep S A (batchInputWire ∘ batchInputWire ∘ tape))

def maskWire {w : ℕ} (pair : Pair S) (field : Fin 3) (bit : Fin w) : Fin (WeightsWidth S F κ n w) :=
  batchInputWire (batchInputWire (batchOutputWire (maskOrdinal S pair field) bit))

def repairedMatrixWire {w : ℕ} (idx : MatrixIndex F κ S) (i j : Fin 2) (bit : Fin w) :
    Fin (WeightsWidth S F κ n w) :=
  batchInputWire (batchOutputWire (matrixOrdinal S idx) (matrixWire i j bit))

def repairedColumnWire {w : ℕ} (idx : ColumnIndex F κ S) (i : Fin 2) (bit : Fin w) :
    Fin (WeightsWidth S F κ n w) :=
  batchOutputWire (columnOrdinal S idx) (columnWire i bit)

theorem weightsNetwork_registers_input {w input : ℕ} (A : WeightCircuits w ell) (N : Network input n)
    (tape : ℕ → Fin n) (x : def_bits input) (i : Fin n) :
    (weightsNetwork (F := F) (κ := κ) S A N tape).registers x (weightsInputWire S i) = N.registers x i := by
  simp only [weightsNetwork, weightsInputWire, registers_batchInput]

theorem weightsNetwork_registers_mask {input : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (N : Network input n) (tape : ℕ → Fin n) (x : def_bits input) (bits : List Bool)
    (hTape : ∀ i, N.registers x (tape i) = bits[i]?.getD false)
    (old next : EncodedGroup F κ) (good : A.Valid old next)
    (pair : Pair S) (field : Fin 3) (b : Fin (F.scalarLength κ)) :
    (weightsNetwork (F := F) (κ := κ) S A N tape).registers x (maskWire S pair field b) =
      scalarWord (old.draw (tapeWord ell (S.maskStart ell pair field) bits)) b := by
  rw [weightsNetwork, maskWire, registers_batchInput, registers_batchInput, registers_batchOutput]
  simp only [maskStep, maskIndex_ordinal]
  have eq : (N.registers x ∘ fun i : Fin ell => tape (S.maskStart ell pair field + i.val)) =
      tapeWord ell (S.maskStart ell pair field) bits := by
    funext i
    rw [Function.comp_apply, hTape, get_tapeWord]
  rw [eq, good.drawOld]

theorem weightsNetwork_registers_matrix {input : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (N : Network input n) (tape : ℕ → Fin n) (x : def_bits input) (bits : List Bool)
    (hTape : ∀ i, N.registers x (tape i) = bits[i]?.getD false)
    (old next : EncodedGroup F κ) (good : A.Valid old next)
    (idx : MatrixIndex F κ S) (i j : Fin 2) (b : Fin (F.scalarLength κ)) :
    (weightsNetwork S A N tape).registers x (repairedMatrixWire S idx i j b) = scalarWord
      ((S.selectorDrawWords F κ ell bits).encodedMatrix next idx.1.1 idx.1.2 idx.2 i j) b := by
  rw [weightsNetwork, repairedMatrixWire, registers_batchInput, registers_batchOutput]
  simp only [matrixStep, matrixIndex_ordinal]
  let words := S.selectorDrawWords F κ ell bits
  let read := fun i j => words.matrix idx.1.1 idx.1.2 idx.2 i j
  have inputs : ((N.batch _ (maskStep S A tape)).registers x ∘ fun p : Fin (matrixWidth ell) =>
      let a := matrixBit p
      (batchInputWire ∘ tape) (S.matrixStart ell idx.1.1 idx.1.2 idx.2 a.1 a.2.1 + a.2.2.val)) =
        bitsAppend (bitsAppend (read 0 0) (read 0 1)) (bitsAppend (read 1 0) (read 1 1)) := by
    rw [show bitsAppend (bitsAppend (read 0 0) (read 0 1)) (bitsAppend (read 1 0) (read 1 1)) =
      (fun i => read (matrixBit i).1 (matrixBit i).2.1 (matrixBit i).2.2) from (compose_matrixBit read).symm]
    funext t
    simp only [Function.comp_apply, registers_batchInput, hTape, read, words,
      SelectionInstructions.selectorDrawWords, get_tapeWord]
  rw [inputs]
  simp only [Circuit.eval_comp, eval_parallel_words, good.drawNext]
  let raw : Matrix (Fin 2) (Fin 2) next.Scalar := fun i j => next.draw (read i j)
  have repaired : evalCircuit A.repairMatrix (SelectorRepairCircuit.matrixWord next raw) = SelectorRepairCircuit.matrixWord next (repairSelectorMatrix raw) :=
    good.repairMatrix raw
  exact (congrFun repaired (matrixWire i j b)).trans
    (matrixRow_apply (fun a c => scalarWord (repairSelectorMatrix raw a c)) i j b)

theorem weightsNetwork_registers_column {input : ℕ} (A : WeightCircuits (F.scalarLength κ) ell)
    (N : Network input n) (tape : ℕ → Fin n) (x : def_bits input) (bits : List Bool)
    (hTape : ∀ i, N.registers x (tape i) = bits[i]?.getD false)
    (old next : EncodedGroup F κ) (good : A.Valid old next)
    (idx : ColumnIndex F κ S) (i : Fin 2) (b : Fin (F.scalarLength κ)) :
    (weightsNetwork S A N tape).registers x (repairedColumnWire S idx i b) = scalarWord
      ((S.selectorDrawWords F κ ell bits).encodedColumn next idx.1.1 idx.1.2 idx.2 i) b := by
  rw [weightsNetwork, repairedColumnWire, registers_batchOutput]
  simp only [columnStep, columnIndex_ordinal]
  let words := S.selectorDrawWords F κ ell bits
  let read := fun i => words.column idx.1.1 idx.1.2 idx.2 i
  let masks := N.batch _ (maskStep S A tape)
  let matrices := masks.batch _ (matrixStep (F := F) (κ := κ) S A (batchInputWire ∘ tape))
  have inputs : (matrices.registers x ∘ fun p : Fin (columnWidth ell) =>
      let a := columnBit p
      (batchInputWire ∘ batchInputWire ∘ tape) (S.columnStartAt ell idx.1.1 idx.1.2 idx.2 a.1 + a.2.val)) =
        bitsAppend (read 0) (read 1) := by
    rw [show bitsAppend (read 0) (read 1) = (fun i => read (columnBit i).1 (columnBit i).2) from
      (compose_columnBit read).symm]
    funext t
    simp only [Function.comp_apply, matrices, masks, registers_batchInput, hTape, read, words,
      SelectionInstructions.selectorDrawWords, get_tapeWord]
  rw [inputs]
  simp only [Circuit.eval_comp, eval_parallel_words, good.drawNext]
  let raw := fun i => next.draw (read i)
  have repaired : evalCircuit A.repairColumn (scalarRowWord raw) = scalarRowWord (repairSelectorColumn raw) :=
    good.repairColumn raw
  exact (congrFun repaired (columnWire i b)).trans
    (columnRow_apply (fun a => scalarWord (repairSelectorColumn raw a)) i b)

theorem weightsNetwork_gateCost {w input : ℕ} (A : WeightCircuits w ell) (N : Network input n)
    (tape : ℕ → Fin n) :
    (weightsNetwork (F := F) (κ := κ) S A N tape).gateCost = N.gateCost +
      maskCount S * circuitGateCost A.drawOld +
      matrixCount F κ S * (4 * circuitGateCost A.drawNext + circuitGateCost A.repairMatrix) +
      columnCount F κ S * (2 * circuitGateCost A.drawNext + circuitGateCost A.repairColumn) := by
  simp only [weightsNetwork, gateCost_batch, maskStep, matrixStep, columnStep, circuitGateCost_comp,
    gateCost_parallel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem weightsNetwork_rawSteps {w input : ℕ} (A : WeightCircuits w ell) (N : Network input n)
    (tape : ℕ → Fin n) :
    (weightsNetwork (F := F) (κ := κ) S A N tape).rawSteps = N.rawSteps ++
      List.ofFn (fun i => (maskStep S A tape i).raw) ++
      List.ofFn (fun i => (matrixStep (F := F) (κ := κ) (n := MaskWidth S n w) S A (batchInputWire ∘ tape) i).raw) ++
      List.ofFn (fun i => (columnStep (F := F) (κ := κ) (n := MatricesWidth S F κ n w) S A
        (batchInputWire ∘ (batchInputWire ∘ tape : ℕ → Fin (MaskWidth S n w))) i).raw) := by
  simp only [weightsNetwork, rawSteps_batch, List.append_assoc]

end Obfuscation.FE1.SelectorNetwork

end
