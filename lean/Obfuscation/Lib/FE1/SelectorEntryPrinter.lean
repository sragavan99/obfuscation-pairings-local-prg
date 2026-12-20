module

public import Obfuscation.Lib.FE1.SelectorNetworkEntries
public import Obfuscation.Lib.FE1.SelectorSharePrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Checks the uniform raw printer for the left and right selector entry jobs.
Outside Lean: Lean's `Fin.val_natAdd`, `List.flatMap_map` and `List.ofFn_eq_map`,
Mathlib's `finProdFinEquiv`, and cslib-frontier's indexed map, flatten and
binary arithmetic laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits Compiler PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

theorem columnWire_val {w : ℕ} (i : Fin 2) (j : Fin w) :
    (columnWire i j).val = i.val * w + j.val := by
  fin_cases i <;> simp [columnWire, Nat.add_comm]

theorem matrixWire_val {w : ℕ} (i j : Fin 2) (b : Fin w) :
    (matrixWire i j b).val = (i.val * 2 + j.val) * w + b.val := by
  rw [matrixWire, columnWire_val, columnWire_val]
  ring

private theorem computable_finFlatMap {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {k : α → ℕ} {f : (a : α) → Fin (k a) → List β} (hk : ComputableInPolyTime k enc encUnary)
    (hf : ComputableInPolyTime (fun q : Σ a, Fin (k a) => f q.1 q.2)
      (Circuit.encWithFinUnary enc k) (encList encB)) :
    ComputableInPolyTime (fun a => (List.finRange (k a)).flatMap (f a)) enc (encList encB) := by
  simpa only [List.ofFn_eq_map, List.flatMap_def, Function.comp_def] using
    (flatten encB).comp (Circuit.computableInPolyTime_ofFn_unary hk hf)

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing} {κ n : α → ℕ}
  {S : α → SelectionInstructions} {W : (a : α) → ShareInputs F (κ a) (S a) (n a)}
  {A : (a : α) → EntryCircuits F (κ a) (S a)}
  {pair : (a : α) → Pair (S a)} {guess : (a : α) → SelectorDigit (S a).matchingCap}

/-- The input-register widths needed to find entries in the preceding batches. -/
structure EntryPrinterWidths (enc : α ↪ List Bool) (F : def_pairing) (κ n : α → ℕ)
    (S : α → SelectionInstructions) : Prop where
  scalar : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary
  payload : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary
  mask : ComputableInPolyTime (fun a => MaskWidth (S a) (n a) (F.scalarLength (κ a))) enc encNat
  matrix : ComputableInPolyTime (fun a => MatricesWidth (S a) F (κ a) (n a) (F.scalarLength (κ a))) enc encNat
  weights : ComputableInPolyTime (fun a => WeightsWidth (S a) F (κ a) (n a) (F.scalarLength (κ a))) enc encNat

theorem entryPrinterWidths
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary)
    (hn : ComputableInPolyTime n enc encNat)
    (hMask : ComputableInPolyTime (fun a => maskCount (S a)) enc encNat)
    (hMat : ComputableInPolyTime (fun a => matrixCount F (κ a) (S a)) enc encNat)
    (hCol : ComputableInPolyTime (fun a => columnCount F (κ a) (S a)) enc encNat) :
    EntryPrinterWidths enc F κ n S := by
  have hw := unary_to_binary.comp hW
  have hd := binary_add' hw hw
  have hm : ComputableInPolyTime (fun a => MaskWidth (S a) (n a) (F.scalarLength (κ a)))
      enc encNat := (binary_add' hn (binary_mul' hMask hw)).of_enc_eq fun a =>
    congrArg encNat (batchWidth_eq _ _ _)
  have hMat : ComputableInPolyTime (fun a => MatricesWidth (S a) F (κ a) (n a) (F.scalarLength (κ a)))
      enc encNat := (binary_add' hm (binary_mul' hMat (binary_add' hd hd))).of_enc_eq fun a =>
    congrArg encNat (batchWidth_eq _ _ _)
  have hCol : ComputableInPolyTime (fun a => WeightsWidth (S a) F (κ a) (n a) (F.scalarLength (κ a)))
      enc encNat := (binary_add' hMat (binary_mul' hCol hd)).of_enc_eq fun a =>
    congrArg encNat (batchWidth_eq _ _ _)
  exact ⟨hW, hPay, hm, hMat, hCol⟩

theorem EntryPrinterWidths.pullback {β : Type} {encB : β ↪ List Bool} {f : β → α}
    (h : EntryPrinterWidths enc F κ n S) (hf : ComputableInPolyTime f encB enc) :
    EntryPrinterWidths encB F (κ ∘ f) (n ∘ f) (S ∘ f) :=
  ⟨h.scalar.comp hf, h.payload.comp hf, h.mask.comp hf, h.matrix.comp hf, h.weights.comp hf⟩

private theorem computable_shiftStep
    (side : Fin 2)
    (ht : ComputableInPolyTime (fun p : α × ℕ => ((W p.1).tape p.2).val)
      (encProd enc encNat) encNat)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat)
    (hd : ComputableInPolyTime (fun a => (S a).digitWidth) enc encUnary)
    (hp : ComputableInPolyTime (fun a => ((finProdFinEquiv (pair a)) : Fin ((S a).grids * (S a).matchings)).val)
      enc encNat) :
    ComputableInPolyTime (fun a => (shiftStep (S a) (W a) (pair a) side).raw)
      enc rawStepEncoding := by
  apply Step.computable_raw_read_words hd
  have origin := binary_add' hs
    (binary_mul' (binary_add' (binary_mul' hp (const 2)) (const side.val)) (unary_to_binary.comp hd))
  apply (computable_tapeBlock (tape := fun q => (W q).tape) ht hd origin).of_enc_eq
  intro q
  apply congrArg (encList encNat)
  apply congrArg List.ofFn
  funext j
  simp only [sharesInputWire, weightsInputWire, val_batchInputWire, SelectionInstructions.shiftStart,
    finProdFinEquiv_val, Function.comp_apply]

private theorem computable_matrixReference {bit : (a : α) → SelectorPayloadBit F (κ a)}
    (out inner : Fin 2) (hw : EntryPrinterWidths enc F κ n S)
    (hg : ComputableInPolyTime (fun a => (pair a).1.val) enc encNat)
    (hGrids : ComputableInPolyTime (fun a => (S a).grids) enc encNat)
    (hd : ComputableInPolyTime (fun a => (guess a).val) enc encNat)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (hb : ComputableInPolyTime (fun a => (bit a).val) enc encNat) :
    ComputableInPolyTime (fun a => (Step.read (fun b : Fin (F.scalarLength (κ a)) =>
      batchInputWire (o := columnWidth (SelectorPayWidth F (κ a))) (k := shareCount (S a))
        (repairedMatrixWire (n := n a) (S a) ((bit a, (pair a).1), guess a) out inner b))).raw)
      enc rawStepEncoding := by
  apply Step.computable_raw_read_words hw.scalar
  have w := unary_to_binary.comp hw.scalar
  have width := binary_add' w w
  have index := binary_add' (binary_mul' (binary_add' (binary_mul' hb hGrids) hg) hBase) hd
  have row := binary_mul' (const ((out.val * 2 + inner.val))) w
  have offset := binary_add' (binary_add' hw.mask (binary_mul' index (binary_add' width width))) row
  apply (computable_contiguousWords hw.scalar offset).of_enc_eq
  intro q
  exact congrArg (encList encNat) (congrArg List.ofFn (funext fun b => by
    simp only [repairedMatrixWire, val_batchInputWire, val_batchOutputWire, matrixOrdinal, finProdFinEquiv_val,
      matrixWire_val, matrixWidth, Function.comp_apply]
    omega))

private theorem computable_columnReference {bit : (a : α) → SelectorPayloadBit F (κ a)}
    (inner : Fin 2) (hw : EntryPrinterWidths enc F κ n S)
    (hm : ComputableInPolyTime (fun a => (pair a).2.val) enc encNat)
    (hMatch : ComputableInPolyTime (fun a => (S a).matchings) enc encNat)
    (hd : ComputableInPolyTime (fun a => (guess a).val) enc encNat)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (hb : ComputableInPolyTime (fun a => (bit a).val) enc encNat) :
    ComputableInPolyTime (fun a => (Step.read (fun b : Fin (F.scalarLength (κ a)) =>
      batchInputWire (o := columnWidth (SelectorPayWidth F (κ a))) (k := shareCount (S a))
        (repairedColumnWire (n := n a) (S a) ((bit a, (pair a).2), guess a) inner b))).raw)
      enc rawStepEncoding := by
  apply Step.computable_raw_read_words hw.scalar
  have w := unary_to_binary.comp hw.scalar
  have width := binary_add' w w
  have index := binary_add' (binary_mul' (binary_add' (binary_mul' hb hMatch) hm) hBase) hd
  have row := binary_mul' (const inner.val) w
  have offset := binary_add' (binary_add' hw.matrix (binary_mul' index width)) row
  apply (computable_contiguousWords hw.scalar offset).of_enc_eq
  intro q
  exact congrArg (encList encNat) (congrArg List.ofFn (funext fun b => by
    simp only [repairedColumnWire, val_batchInputWire, val_batchOutputWire, columnOrdinal, finProdFinEquiv_val,
      columnWire_val, columnWidth, Function.comp_apply]
    omega))

private theorem computable_payloadReference {bit : (a : α) → Fin (SelectorPayWidth F (κ a))}
    (side : Fin 2) (hw : EntryPrinterWidths enc F κ n S)
    (hp : ComputableInPolyTime (fun a => ((finProdFinEquiv (pair a)) : Fin ((S a).grids * (S a).matchings)).val)
      enc encNat)
    (hd : ComputableInPolyTime (fun a => (guess a).val) enc encNat)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (hb : ComputableInPolyTime (fun a => (bit a).val) enc encNat) :
    ComputableInPolyTime (fun a => (Step.read (fun _ : Fin 1 =>
      writtenShareWire (n := n a) (S a) (pair a, guess a) side (bit a))).raw) enc rawStepEncoding := by
  apply Step.computable_raw_read_words (const 1)
  have pay := unary_to_binary.comp hw.payload
  have width := binary_add' pay pay
  have index := binary_add' (binary_mul' hp hBase) hd
  have offset := binary_add' (binary_add' (binary_add' hw.weights (binary_mul' index width))
    (binary_mul' (const side.val) pay)) hb
  apply (offset.cons' (const [])).of_enc_eq
  intro q
  apply congrArg (encList encNat)
  simp only [List.ofFn_succ, List.ofFn_zero, writtenShareWire, val_batchOutputWire,
    columnWire_val, shareOrdinal, finProdFinEquiv_val, columnWidth, Function.comp_apply, Nat.add_assoc]

private abbrev GridContext {α : Type} (S : α → SelectionInstructions) :=
  Σ a : α, Fin (S a).grids
private abbrev MatchingContext {α : Type} (S : α → SelectionInstructions) :=
  Σ q : GridContext S, Fin (S q.1).matchings
private abbrev DigitContext {α : Type} (S : α → SelectionInstructions) :=
  Σ q : MatchingContext S, SelectorDigit (S q.1.1).matchingCap

private abbrev gridEncoding (enc : α ↪ List Bool) (S : α → SelectionInstructions) :=
  Circuit.encWithFinUnary enc (fun a => (S a).grids)
private abbrev matchingEncoding (enc : α ↪ List Bool) (S : α → SelectionInstructions) :=
  Circuit.encWithFinUnary (gridEncoding enc S) (fun q => (S q.1).matchings)
private abbrev digitEncoding (enc : α ↪ List Bool) (S : α → SelectionInstructions) :=
  Circuit.encWithFinUnary (matchingEncoding enc S) (fun q => (S q.1.1).digitBase)

private theorem computable_digitContext_input :
    ComputableInPolyTime (fun a : DigitContext S => a.1.1.1) (digitEncoding enc S) enc := by
  have hd := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := digitEncoding enc S))
  have hm := Circuit.computableInPolyTime_withFinUnary_fst hd
  exact Circuit.computableInPolyTime_withFinUnary_fst hm

private theorem computable_digitContext_grid :
    ComputableInPolyTime (fun a : DigitContext S => a.1.1.2.val) (digitEncoding enc S) encNat := by
  have hd := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := digitEncoding enc S))
  have hm := Circuit.computableInPolyTime_withFinUnary_fst hd
  exact Circuit.computableInPolyTime_withFinUnary_val_binary hm

private theorem computable_digitContext_matching :
    ComputableInPolyTime (fun a : DigitContext S => a.1.2.val) (digitEncoding enc S) encNat :=
  Circuit.computableInPolyTime_withFinUnary_val_binary
    (Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := digitEncoding enc S)))

private theorem computable_digitContext_digit :
    ComputableInPolyTime (fun a : DigitContext S => a.2.val) (digitEncoding enc S) encNat :=
  Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := digitEncoding enc S))

private theorem computable_slotJobs
    {jobs : DigitContext S → List RawStep}
    (hg : ComputableInPolyTime (fun a => (S a).grids) enc encUnary)
    (hm : ComputableInPolyTime (fun a => (S a).matchings) enc encUnary)
    (hd : ComputableInPolyTime (fun a => (S a).digitBase) enc encUnary)
    (h : ComputableInPolyTime jobs (digitEncoding enc S) (encList rawStepEncoding)) :
    ComputableInPolyTime (fun a =>
      (List.finRange (S a).grids).flatMap fun g =>
      (List.finRange (S a).matchings).flatMap fun m =>
      (List.finRange (S a).digitBase).flatMap fun d => jobs ⟨⟨⟨a, g⟩, m⟩, d⟩) enc (encList rawStepEncoding) := by
  let grid := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := gridEncoding enc S))
  let matching := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := matchingEncoding enc S))
  exact computable_finFlatMap hg (computable_finFlatMap (hm.comp grid)
    (computable_finFlatMap (hd.comp (grid.comp matching)) h))

private theorem computable_weightEntry (shifted : Bool)
    {shift : (a : α) → Step (n a) (S a).digitWidth}
    {weight : (a : α) → Step (n a) (F.scalarLength (κ a))}
    (hShift : ComputableInPolyTime (fun a => (shift a).raw) enc rawStepEncoding)
    (hWeight : ComputableInPolyTime (fun a => (weight a).raw) enc rawStepEncoding)
    (hDigit : ComputableInPolyTime (fun a => ((A a).digit (guess a)).code) enc Boolean.encCode)
    (hMul : ComputableInPolyTime (fun a => (A a).mul.code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (weightEntryStep (S a) (A a) (guess a) shifted (shift a) (weight a)).raw)
      enc rawStepEncoding := by
  cases shifted
  · exact hWeight
  · exact Step.computable_raw_serial (Step.computable_raw_parallel
      (Step.computable_raw_serial hShift hDigit) hWeight) hMul

private theorem computable_entryPayloadJobs
    (side : Fin 2) (hw : EntryPrinterWidths enc F κ n S)
    (hp : ComputableInPolyTime (fun a => ((finProdFinEquiv (pair a)) : Fin ((S a).grids * (S a).matchings)).val)
      enc encNat)
    (hd : ComputableInPolyTime (fun a => (guess a).val) enc encNat)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (hBit : ComputableInPolyTime (fun a => (A a).bit.code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (List.finRange (SelectorPayWidth F (κ a))).map fun b =>
      ((Step.read (fun _ : Fin 1 => writtenShareWire (n := n a) (S a) (pair a, guess a) side b)).serial
        (A a).bit).raw) enc (encList rawStepEncoding) := by
  simp only [← List.ofFn_eq_map]
  apply Circuit.computableInPolyTime_ofFn_unary hw.payload
  let input := Circuit.encWithFinUnary enc (fun a => SelectorPayWidth F (κ a))
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  exact Step.computable_raw_serial
    (computable_payloadReference side (hw.pullback arg) (hp.comp arg) (hd.comp arg) (hBase.comp arg) idx)
    (hBit.comp arg)

private theorem computable_leftMatrixJobs (next : (a : α) → EncodedGroup F (κ a))
    (hw : EntryPrinterWidths enc F κ n S)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hg : ComputableInPolyTime (fun a => (pair a).1.val) enc encNat)
    (hGrids : ComputableInPolyTime (fun a => (S a).grids) enc encNat)
    (hp : ComputableInPolyTime (fun a => ((finProdFinEquiv (pair a)) : Fin ((S a).grids * (S a).matchings)).val)
      enc encNat)
    (hd : ComputableInPolyTime (fun a => (guess a).val) enc encNat)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (ht : ComputableInPolyTime (fun p : α × ℕ => ((W p.1).tape p.2).val)
      (encProd enc encNat) encNat)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat)
    (hShift : ComputableInPolyTime (fun a => (S a).digitWidth) enc encUnary)
    (hDigit : ComputableInPolyTime (fun a => ((A a).digit (guess a)).code) enc Boolean.encCode)
    (hMul : ComputableInPolyTime (fun a => (A a).mul.code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a =>
      (List.finRange (SelectorPayloadLength F (κ a))).flatMap fun bit =>
        (List.finRange 2).flatMap fun i => (List.finRange 2).flatMap fun j =>
          [(leftEntryStep (S a) (A a) (next a) (W a) (.matrix (pair a) (guess a) bit i j false)).raw,
           (leftEntryStep (S a) (A a) (next a) (W a) (.matrix (pair a) (guess a) bit i j true)).raw])
      enc (encList rawStepEncoding) := by
  apply computable_finFlatMap hLen
  let input := Circuit.encWithFinUnary enc (fun a => SelectorPayloadLength F (κ a))
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  have shift := (computable_shiftStep 0 ht hs hShift hp).comp arg
  have step (i j : Fin 2) (e : Bool) := computable_weightEntry e shift
    (computable_matrixReference i j (hw.pullback arg) (hg.comp arg) (hGrids.comp arg) (hd.comp arg)
      (hBase.comp arg) idx) (hDigit.comp arg) (hMul.comp arg)
  exact (step 0 0 false).cons' ((step 0 0 true).cons' ((step 0 1 false).cons' ((step 0 1 true).cons'
    ((step 1 0 false).cons' ((step 1 0 true).cons' ((step 1 1 false).cons' ((step 1 1 true).cons' (const []))))))))

private theorem computable_rightColumnJobs (next : (a : α) → EncodedGroup F (κ a))
    (hw : EntryPrinterWidths enc F κ n S)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hm : ComputableInPolyTime (fun a => (pair a).2.val) enc encNat)
    (hMatch : ComputableInPolyTime (fun a => (S a).matchings) enc encNat)
    (hp : ComputableInPolyTime (fun a => ((finProdFinEquiv (pair a)) : Fin ((S a).grids * (S a).matchings)).val)
      enc encNat)
    (hd : ComputableInPolyTime (fun a => (guess a).val) enc encNat)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (ht : ComputableInPolyTime (fun p : α × ℕ => ((W p.1).tape p.2).val)
      (encProd enc encNat) encNat)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat)
    (hShift : ComputableInPolyTime (fun a => (S a).digitWidth) enc encUnary)
    (hDigit : ComputableInPolyTime (fun a => ((A a).digit (guess a)).code) enc Boolean.encCode)
    (hMul : ComputableInPolyTime (fun a => (A a).mul.code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a =>
      (List.finRange (SelectorPayloadLength F (κ a))).flatMap fun bit =>
        (List.finRange 2).flatMap fun j =>
          [(rightEntryStep (S a) (A a) (next a) (W a) (.column (pair a) (guess a) bit j false)).raw,
           (rightEntryStep (S a) (A a) (next a) (W a) (.column (pair a) (guess a) bit j true)).raw])
      enc (encList rawStepEncoding) := by
  apply computable_finFlatMap hLen
  let input := Circuit.encWithFinUnary enc (fun a => SelectorPayloadLength F (κ a))
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  have shift := (computable_shiftStep 1 ht hs hShift hp).comp arg
  have step (j : Fin 2) (e : Bool) := computable_weightEntry e shift
    (computable_columnReference j (hw.pullback arg) (hm.comp arg) (hMatch.comp arg) (hd.comp arg)
      (hBase.comp arg) idx) (hDigit.comp arg) (hMul.comp arg)
  exact (step 0 false).cons' ((step 0 true).cons' ((step 1 false).cons' ((step 1 true).cons' (const []))))

theorem computable_selectorEntrySteps
    (next : (a : α) → EncodedGroup F (κ a)) (hw : EntryPrinterWidths enc F κ n S)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hG : ComputableInPolyTime (fun a => (S a).grids) enc encUnary)
    (hM : ComputableInPolyTime (fun a => (S a).matchings) enc encUnary)
    (hB : ComputableInPolyTime (fun a => (S a).digitBase) enc encUnary)
    (ht : ComputableInPolyTime (fun p : α × ℕ => ((W p.1).tape p.2).val)
      (encProd enc encNat) encNat)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat)
    (hD : ComputableInPolyTime (fun a => (S a).digitWidth) enc encUnary)
    {printDigit : α × ℕ → RawCode}
    (hPrintDigit : ComputableInPolyTime printDigit (encProd enc encNat) Boolean.encCode)
    (hDigit : ∀ a d, printDigit (a, d.val) = ((A a).digit d).code)
    (hMul : ComputableInPolyTime (fun a => (A a).mul.code) enc Boolean.encCode)
    (hBit : ComputableInPolyTime (fun a => (A a).bit.code) enc Boolean.encCode)
    (hOne : ComputableInPolyTime (fun a =>
      (Boolean.wordConstCircuit 0 (scalarWord (1 : (next a).Scalar))).code) enc Boolean.encCode) :
    (ComputableInPolyTime (fun a => List.ofFn fun i =>
      (leftEntryStep (S a) (A a) (next a) (W a) (((S a).leftOrder F (κ a)).get i)).raw)
      enc (encList rawStepEncoding)) ∧
    (ComputableInPolyTime (fun a => List.ofFn fun i =>
      (rightEntryStep (S a) (A a) (next a) (W a) (((S a).rightOrder F (κ a)).get i)).raw)
      enc (encList rawStepEncoding)) := by
  let arg : DigitContext S → α := fun a => a.1.1.1
  let pair' (q : DigitContext S) : Pair (S (arg q)) := (q.1.1.2, q.1.2)
  let dg (q : DigitContext S) : SelectorDigit (S (arg q)).matchingCap := q.2
  have harg : ComputableInPolyTime arg (digitEncoding enc S) enc := computable_digitContext_input
  have first := computable_digitContext_grid (enc := enc) (S := S)
  have second := computable_digitContext_matching (enc := enc) (S := S)
  have digit := computable_digitContext_digit (enc := enc) (S := S)
  have grids := unary_to_binary.comp (hG.comp harg)
  have matchings := unary_to_binary.comp (hM.comp harg)
  have base := unary_to_binary.comp (hB.comp harg)
  have hp : ComputableInPolyTime (fun a => ((finProdFinEquiv (pair' a)) :
      Fin ((S (arg a)).grids * (S (arg a)).matchings)).val) (digitEncoding enc S) encNat :=
    (binary_add' (binary_mul' first matchings) second).of_enc_eq fun a => congrArg encNat (finProdFinEquiv_val (pair' a))
  have shift := ht.comp (harg.comp (fst (digitEncoding enc S) encNat) |>.prod (snd (digitEncoding enc S) encNat))
  have dd : ComputableInPolyTime (fun q => ((A (arg q)).digit (dg q)).code) (digitEncoding enc S) Boolean.encCode :=
    (hPrintDigit.comp (harg.prod digit)).of_enc_eq fun q => congrArg Boolean.encCode (hDigit (arg q) (dg q)).symm
  have left := computable_leftMatrixJobs (A := fun q => A (arg q)) (W := fun q => W (arg q)) (fun q => next (arg q)) (pair := pair') (guess := dg)
    (hw.pullback harg) (hLen.comp harg) first grids hp digit base shift (hs.comp harg)
    (hD.comp harg) dd (hMul.comp harg)
  have right := computable_rightColumnJobs (A := fun q => A (arg q)) (W := fun q => W (arg q)) (fun q => next (arg q)) (pair := pair') (guess := dg)
    (hw.pullback harg) (hLen.comp harg) second matchings hp digit base shift (hs.comp harg)
    (hD.comp harg) dd (hMul.comp harg)
  have payload (side : Fin 2) := computable_entryPayloadJobs (A := fun q => A (arg q)) (pair := pair') (guess := dg)
    side (hw.pullback harg) hp digit base (hBit.comp harg)
  have one := Step.computable_raw_noInputs (n := fun a => SharesWidth (S a) F (κ a) (n a)) hOne
  constructor
  · apply (one.cons' (computable_slotJobs hG hM hB (listAppend' left (payload 0)))).of_enc_eq
    intro a
    apply congrArg (encList rawStepEncoding)
    simp only [List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map ((S a).leftOrder F (κ a))
      (fun slot => (leftEntryStep (S a) (A a) (next a) (W a) slot).raw)]
    simp only [SelectionInstructions.leftOrder, selectorLeftOrder, selectorTripleOrder, List.map_cons,
      List.map_flatMap, List.map_append, List.map_map, List.flatMap_assoc, List.flatMap_map,
      Function.comp_def, List.map_nil, arg, pair', dg, leftEntryStep]
  · apply (one.cons' (computable_slotJobs hG hM hB (listAppend' right (payload 1)))).of_enc_eq
    intro a
    apply congrArg (encList rawStepEncoding)
    simp only [List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map ((S a).rightOrder F (κ a))
      (fun slot => (rightEntryStep (S a) (A a) (next a) (W a) slot).raw)]
    simp only [SelectionInstructions.rightOrder, selectorRightOrder, selectorTripleOrder, List.map_cons,
      List.map_flatMap, List.map_append, List.map_map, List.flatMap_assoc, List.flatMap_map,
      Function.comp_def, List.map_nil, arg, pair', dg, rightEntryStep]

end Obfuscation.FE1.SelectorNetwork

end
