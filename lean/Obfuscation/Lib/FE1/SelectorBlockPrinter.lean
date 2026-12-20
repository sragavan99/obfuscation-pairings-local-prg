module

public import Obfuscation.Lib.FE1.SelectorPrimitives
import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
Checks a uniform printer for the independent weight block and the complete
selector block, from the public selector fields and source wire addresses.
Outside Lean: cslib-frontier's `unary_clog_const`, `unary_pow_clog_const`,
`wordConstCode_eq_bits`, and polynomial-time code and natural composition.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits Compiler PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing} {κ ell n input : α → ℕ}
  {S : α → SelectionInstructions} {old next : (a : α) → EncodedGroup F (κ a)}
  {P : Primitives} {Pairing : Theorem.PairingImplementation F}

structure PublicSelectorFields (enc : α ↪ List Bool) (S : α → SelectionInstructions) : Prop where
  grids : ComputableInPolyTime (fun a => (S a).grids) enc encUnary
  matchings : ComputableInPolyTime (fun a => (S a).matchings) enc encUnary
  cap : ComputableInPolyTime (fun a => (S a).matchingCap) enc encUnary
  tapeStart : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat

theorem PublicSelectorFields.triples (hf : PublicSelectorFields enc S) :
    ComputableInPolyTime (fun a => (S a).triples) enc encUnary :=
  unary_mul' hf.grids hf.matchings

theorem PublicSelectorFields.digitWidth (hf : PublicSelectorFields enc S) :
    ComputableInPolyTime (fun a => (S a).digitWidth) enc encUnary :=
  (unary_clog_const 4).comp (unary_add' hf.cap (const 1))

theorem PublicSelectorFields.digitBase (hf : PublicSelectorFields enc S) :
    ComputableInPolyTime (fun a => (S a).digitBase) enc encUnary :=
  unary_pow_clog_const (unary_add' hf.cap (const 1)) 2 4

private theorem computable_selectorPayWidth (hE : ∀ s, ComputableInPolyTime (fun a => F.elementLength s (κ a)) enc encUnary) :
    ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary :=
  unary_add' (unary_add' (hE .two) (unary_mul' (const 2) (hE .one))) (const 3)

private theorem computable_selectorPayloadLength
    (hE : ∀ s, ComputableInPolyTime (fun a => F.elementLength s (κ a)) enc encUnary) :
    ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary :=
  unary_add' (const 1) (unary_mul' (const 2) (computable_selectorPayWidth hE))

theorem computable_weightsNetwork {N : (a : α) → Network (input a) (n a)}
    {tape : (a : α) → ℕ → Fin (n a)}
    (hN : ComputableInPolyTime (fun a => (N a).rawSteps) enc (encList rawStepEncoding))
    (hP : P.Printers)
    (valid : Pairing.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hEll : ComputableInPolyTime ell enc encUnary) (fields : PublicSelectorFields enc S)
    (hOld : ComputableInPolyTime (fun a => List.ofFn (old a).description) enc encBits)
    (hNext : ComputableInPolyTime (fun a => List.ofFn (next a).description) enc encBits)
    (hTape : ComputableInPolyTime (fun q : α × ℕ => (tape q.1 q.2).val) (encProd enc encNat) encNat) :
    ComputableInPolyTime (fun a => (weightsNetwork (F := F) (κ := κ a) (S a) (P.weights (old a) (next a) (ell a))
      (N a) (tape a)).rawSteps) enc (encList rawStepEncoding) := by
  obtain ⟨_, hScalar, hLength⟩ := computable_pairingWidths valid
  let w := hScalar.comp hκ
  let hOldOrder := EncodedGroup.computable_order valid hκ hOld
  let hNextOrder := EncodedGroup.computable_order valid hκ hNext
  let hLen := computable_selectorPayloadLength (fun s => (hLength s).comp hκ)
  let hDrawOld := (hP.scalar .reduce).comp (hEll.prod ((const 0).prod (w.prod hOldOrder)))
  let hDrawNext := (hP.scalar .reduce).comp (hEll.prod ((const 0).prod (w.prod hNextOrder)))
  let hMatrix := hP.matrix.comp (w.prod hNextOrder)
  let hColumn := hP.column.comp (w.prod hNextOrder)
  have hMatCount := unary_mul' (unary_mul' hLen fields.grids) fields.digitBase
  have hColCount := unary_mul' (unary_mul' hLen fields.matchings) fields.digitBase
  have triples := unary_to_binary.comp fields.triples
  have digitWidth := unary_to_binary.comp fields.digitWidth
  have e := unary_to_binary.comp hEll
  have matrixOrigin := binary_add'
    (binary_add' fields.tapeStart (binary_mul' (binary_mul' (const 2) digitWidth) triples))
    (binary_mul' (binary_mul' (const 3) e) triples)
  have colOrigin := binary_add' matrixOrigin
    (binary_mul' (binary_mul' (binary_mul' e (unary_to_binary.comp hLen)) (unary_to_binary.comp fields.digitBase))
      (binary_mul' (const 4) (unary_to_binary.comp fields.grids)))
  let A (a : α) := P.weights (old a) (next a) (ell a)
  have masks := computable_maskSteps (A := A) hTape hDrawOld hEll fields.triples digitWidth fields.tapeStart
  have matrices := computable_matrixSteps (A := A)
    (tape := fun a i => batchInputWire (o := F.scalarLength (κ a)) (k := maskCount (S a)) (tape a i))
    hTape hDrawNext hMatrix hEll hMatCount matrixOrigin
  have columns := computable_columnSteps (A := A)
    (tape := fun a i => batchInputWire (o := matrixWidth (F.scalarLength (κ a))) (k := matrixCount F (κ a) (S a))
      (batchInputWire (o := F.scalarLength (κ a)) (k := maskCount (S a)) (tape a i)))
    hTape hDrawNext hColumn hEll hColCount colOrigin
  refine (listAppend' (listAppend' (listAppend' hN masks) matrices) columns).of_enc_eq fun a =>
    congrArg (encList rawStepEncoding) ?_
  rw [weightsNetwork_rawSteps]
  rfl

theorem computable_selectorNetwork {N : (a : α) → Network (input a) (n a)}
    {W : (a : α) → ShareInputs F (κ a) (S a) (n a)}
    (hN : ComputableInPolyTime (fun a => (N a).rawSteps) enc (encList rawStepEncoding))
    (hP : P.Printers) (valid : Pairing.Valid)
    (hκ : ComputableInPolyTime κ enc encUnary) (hEll : ComputableInPolyTime ell enc encUnary)
    (fields : PublicSelectorFields enc S) (hn : ComputableInPolyTime n enc encNat)
    (hOld : ComputableInPolyTime (fun a => List.ofFn (old a).description) enc encBits)
    (hNext : ComputableInPolyTime (fun a => List.ofFn (next a).description) enc encBits)
    (hTape : ComputableInPolyTime (fun q : α × ℕ => ((W q.1).tape q.2).val) (encProd enc encNat) encNat)
    (hRow : ∀ i, ComputableInPolyTime (fun a => List.ofFn fun b => ((W a).row i b).val) enc (encList encNat))
    (hBase₂ : ComputableInPolyTime (fun q : ShareContext S =>
      List.ofFn fun b => ((W q.1).baseTwo (shareIndex (S q.1) q.2).1 b).val)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat))
    (hBase₁ : ∀ i, ComputableInPolyTime (fun q : ShareContext S =>
      List.ofFn fun b => ((W q.1).baseOne (shareIndex (S q.1) q.2).1 i b).val)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat)) :
    ComputableInPolyTime (fun a => (selectorNetwork (S a) (P.weights (old a) (next a) (ell a))
      (P.shares (old a) (S a)) (P.entries (next a) (S a)) (old a) (next a) (W a) (N a)).rawSteps)
      enc (encList rawStepEncoding) := by
  obtain ⟨_, hScalar, hLength⟩ := computable_pairingWidths valid
  let width := hScalar.comp hκ
  let element := fun s => (hLength s).comp hκ
  let pay := computable_selectorPayWidth element
  let payload := computable_selectorPayloadLength element
  let oldOrder := EncodedGroup.computable_order valid hκ hOld
  let nextOrder := EncodedGroup.computable_order valid hκ hNext
  let scalarOld := fun op => (hP.scalar op).comp (width.prod (width.prod (width.prod oldOrder)))
  let scalarNext := fun op => (hP.scalar op).comp (width.prod (width.prod (width.prod nextOrder)))
  let shape := fst enc encNat
  let guess := snd enc encNat
  let printDigitOld := fun high (q : α × ℕ) =>
    (P.digit high (F.scalarLength (κ q.1), (S q.1).digitWidth, (old q.1).order, q.2)).code
  let printDigitNext := fun (q : α × ℕ) =>
    (P.digit false (F.scalarLength (κ q.1), (S q.1).digitWidth, (next q.1).order, q.2)).code
  have digitOld (high : Bool) : ComputableInPolyTime (printDigitOld high) (encProd enc encNat) Boolean.encCode :=
    (hP.digit high).comp ((width.comp shape).prod ((fields.digitWidth.comp shape).prod
      ((oldOrder.comp shape).prod guess)))
  have digitNext : ComputableInPolyTime printDigitNext (encProd enc encNat) Boolean.encCode :=
    (hP.digit false).comp ((width.comp shape).prod ((fields.digitWidth.comp shape).prod
      ((nextOrder.comp shape).prod guess)))
  let shareEncoding := Circuit.encWithFinUnary enc (fun a => shareCount (S a))
  have sArg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := shareEncoding))
  have sIdx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := shareEncoding))
  let base := unary_to_binary.comp fields.digitBase
  have sDigit (high : Bool) := (digitOld high).comp (sArg.prod (binary_mod' sIdx (base.comp sArg)))
  let hShares := unary_mul' fields.triples fields.digitBase
  have printedShares := computable_shareSteps (A := fun a => P.shares (old a) (S a)) hShares hn fields.tapeStart
    width element pay fields.digitWidth base hTape hRow hBase₂ hBase₁
    (fun high => (sDigit high).of_enc_eq fun q => congrArg Boolean.encCode (by
      change (P.digit high (_, _, _, (shareIndex (S q.1) q.2).2.val)).code = _
      rw [shareIndex_digit_ordinal]
      rfl))
    (scalarOld .mul) (scalarOld .add) (scalarOld .sub) (fun s => hP.write.comp (element s))
    (fun s => ((EncodedGroup.computable_specializedCodes valid s hκ hOld).2.2))
    (fun s => ((EncodedGroup.computable_specializedCodes valid s hκ hOld).1))
  have hWidths := entryPrinterWidths width pay hn (unary_to_binary.comp (unary_mul' fields.triples (const 3)))
    (unary_to_binary.comp (unary_mul' (unary_mul' payload fields.grids) fields.digitBase))
    (unary_to_binary.comp (unary_mul' (unary_mul' payload fields.matchings) fields.digitBase))
  have one : ComputableInPolyTime (fun a =>
      (Boolean.wordConstCircuit 0 (scalarWord (1 : (next a).Scalar))).code) enc Boolean.encCode :=
    (Boolean.computableInPolyTime_wordConstCode (const 0) width (binary_mod' (const 1) nextOrder)).of_enc_eq
      (fun a => congrArg Boolean.encCode (by
        rw [Boolean.wordConstCode_eq_bits]
        simp only [scalarWord, ZMod.val_one_eq_one_mod, Function.comp_apply]
        rfl))
  obtain ⟨hLeft, hRight⟩ := computable_selectorEntrySteps (A := fun a => P.entries (next a) (S a))
    next hWidths payload fields.grids fields.matchings fields.digitBase hTape fields.tapeStart fields.digitWidth
    digitNext (fun _ _ => rfl) (scalarNext .mul) (hP.bit.comp (width.prod nextOrder)) one
  have hWeights := computable_weightsNetwork (tape := fun a => (W a).tape)
    hN hP valid hκ hEll fields hOld hNext hTape
  exact (listAppend' (listAppend' (listAppend' hWeights printedShares) hLeft) hRight).of_enc_eq fun a =>
    congrArg (encList rawStepEncoding) (by rw [selectorNetwork_rawSteps, sharesNetwork_rawSteps])

end Obfuscation.FE1.SelectorNetwork

end
