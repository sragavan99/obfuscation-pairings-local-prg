module

public import Obfuscation.Lib.FE1.SelectorNetworkShares
public import Obfuscation.Lib.FE1.SelectorWeightPrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
Checks the local printer for the two written shares of each selector
pair and digit, using the existing field and word register identifiers.
Outside Lean: cslib-frontier's unary indexed circuit generation,
composition, and binary arithmetic laws, and Mathlib's `finProdFinEquiv`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing} {κ n : α → ℕ}
  {S : α → SelectionInstructions} {A : (a : α) → ShareCircuits F (κ a) (S a)}
  {old : (a : α) → EncodedGroup F (κ a)}

private theorem computable_joinWrittenSteps
    {two : (a : α) → Step (n a) (F.elementLength .two (κ a) + 1)}
    {one₀ one₁ : (a : α) → Step (n a) (F.elementLength .one (κ a) + 1)}
    (ht : ComputableInPolyTime (fun a => (two a).raw) enc rawStepEncoding)
    (h₀ : ComputableInPolyTime (fun a => (one₀ a).raw) enc rawStepEncoding)
    (h₁ : ComputableInPolyTime (fun a => (one₁ a).raw) enc rawStepEncoding)
    (hWidth : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    ComputableInPolyTime (fun a => (joinWrittenSteps (two a) (one₀ a) (one₁ a)).raw)
      enc rawStepEncoding := by
  exact Step.computable_raw_outputMap (Step.computable_raw_parallel ht (Step.computable_raw_parallel h₀ h₁))
    (Circuit.computableInPolyTime_ofFn_unary hWidth
      (Circuit.computableInPolyTime_withFinUnary_val_binary id'))

private theorem computable_writeField (high : Bool) (side : PairingSide)
    {base : (a : α) → Step (n a) (F.elementLength side (κ a))}
    {exponent : (a : α) → Step (n a) (F.scalarLength (κ a))}
    (hb : ComputableInPolyTime (fun a => (base a).raw) enc rawStepEncoding)
    (hx : ComputableInPolyTime (fun a => (exponent a).raw) enc rawStepEncoding)
    (hWrite : ComputableInPolyTime (fun a => ((A a).write side).code) enc Boolean.encCode)
    (hBracket : ComputableInPolyTime (fun a => ((old a).bracketCircuit side).code) enc Boolean.encCode)
    (hAdd : ComputableInPolyTime (fun a => ((old a).addCircuit side).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (writeField (S a) (A a) (old a) high side (base a) (exponent a)).raw)
      enc rawStepEncoding := by
  have group := Step.computable_raw_serial hx hBracket
  cases high
  · exact Step.computable_raw_serial group hWrite
  · exact Step.computable_raw_serial (Step.computable_raw_serial (Step.computable_raw_parallel hb group) hAdd) hWrite

theorem computable_writtenShareStep (high : Bool)
    {digit : (a : α) → Step (n a) (F.scalarLength (κ a))}
    {row : (a : α) → Fin 2 → Step (n a) (F.scalarLength (κ a))}
    {mask : (a : α) → Fin 3 → Step (n a) (F.scalarLength (κ a))}
    {base₂ : (a : α) → Step (n a) (F.elementLength .two (κ a))}
    {base₁ : (a : α) → Fin 2 → Step (n a) (F.elementLength .one (κ a))}
    (hDigit : ComputableInPolyTime (fun a => (digit a).raw) enc rawStepEncoding)
    (hRow : ∀ i, ComputableInPolyTime (fun a => (row a i).raw) enc rawStepEncoding)
    (hMask : ∀ i, ComputableInPolyTime (fun a => (mask a i).raw) enc rawStepEncoding)
    (hBase₂ : ComputableInPolyTime (fun a => (base₂ a).raw) enc rawStepEncoding)
    (hBase₁ : ∀ i, ComputableInPolyTime (fun a => (base₁ a i).raw) enc rawStepEncoding)
    (hm : ComputableInPolyTime (fun a => (A a).mul.code) enc Boolean.encCode)
    (ha : ComputableInPolyTime (fun a => (A a).add.code) enc Boolean.encCode)
    (hs : ComputableInPolyTime (fun a => (A a).sub.code) enc Boolean.encCode)
    (hWrite : ∀ side, ComputableInPolyTime (fun a => ((A a).write side).code) enc Boolean.encCode)
    (hBracket : ∀ side, ComputableInPolyTime (fun a => ((old a).bracketCircuit side).code) enc Boolean.encCode)
    (hAdd : ∀ side, ComputableInPolyTime (fun a => ((old a).addCircuit side).code) enc Boolean.encCode)
    (hWidth : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    ComputableInPolyTime
      (fun a => (writtenShareStep (S a) (A a) (old a) high (digit a) (row a) (mask a) (base₂ a) (base₁ a)).raw)
      enc rawStepEncoding := by
  have op : ComputableInPolyTime
      (fun a => (if high then (A a).add else (A a).sub).code) enc Boolean.encCode := by
    cases high <;> assumption
  have two := computable_writeField high .two hBase₂
    (Step.computable_raw_serial (Step.computable_raw_parallel hDigit (hMask 0)) op)
    (hWrite .two) (hBracket .two) (hAdd .two)
  have one (i : Fin 2) := computable_writeField high .one (hBase₁ i)
    (Step.computable_raw_serial (Step.computable_raw_parallel
      (Step.computable_raw_serial (Step.computable_raw_parallel (hRow i) hDigit) hm) (hMask i.succ)) op)
    (hWrite .one) (hBracket .one) (hAdd .one)
  exact computable_joinWrittenSteps two (one 0) (one 1) hWidth

theorem shareIndex_pair_ordinal (S : SelectionInstructions) (i : Fin (shareCount S)) :
    (finProdFinEquiv (shareIndex S i).1 : Fin (S.grids * S.matchings)).val = i.val / S.digitBase := by
  change Fin ((S.grids * S.matchings) * S.digitBase) at i
  change (finProdFinEquiv (finProdFinEquiv.symm
    ((finProdFinEquiv.symm i).1 : Fin (S.grids * S.matchings)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem shareIndex_digit_ordinal (S : SelectionInstructions) (i : Fin (shareCount S)) :
    (shareIndex S i).2.val = i.val % S.digitBase := rfl

theorem shareIndex_pair_val (S : SelectionInstructions) (i : Fin (shareCount S)) :
    (shareIndex S i).1.1.val * S.matchings + (shareIndex S i).1.2.val = i.val / S.digitBase := by
  rw [← finProdFinEquiv_val]
  exact shareIndex_pair_ordinal S i

theorem computable_contiguousWords {w start : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn fun i : Fin (w a) => start a + i.val) enc (encList encNat) := by
  apply Circuit.computableInPolyTime_ofFn_unary hw
  let input := Circuit.encWithFinUnary enc w
  have base := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  exact binary_add' (hs.comp base) idx

abbrev ShareContext {α : Type} (S : α → SelectionInstructions) := Σ a : α, Fin (shareCount (S a))

theorem computable_shareSteps {W : (a : α) → ShareInputs F (κ a) (S a) (n a)}
    (hCount : ComputableInPolyTime (fun a => shareCount (S a)) enc encUnary)
    (hn : ComputableInPolyTime n enc encNat)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat)
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (hE : ∀ s, ComputableInPolyTime (fun a => F.elementLength s (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary)
    (hd : ComputableInPolyTime (fun a => (S a).digitWidth) enc encUnary)
    (hb : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (ht : ComputableInPolyTime (fun p : α × ℕ => ((W p.1).tape p.2).val)
      (encProd enc encNat) encNat)
    (hRow : ∀ i, ComputableInPolyTime (fun a => List.ofFn fun b => ((W a).row i b).val)
      enc (encList encNat))
    (hBase₂ : ComputableInPolyTime (fun q : ShareContext S =>
      List.ofFn fun b => ((W q.1).baseTwo (shareIndex (S q.1) q.2).1 b).val)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat))
    (hBase₁ : ∀ i, ComputableInPolyTime (fun q : ShareContext S =>
      List.ofFn fun b => ((W q.1).baseOne (shareIndex (S q.1) q.2).1 i b).val)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat))
    (hDigit : ∀ high, ComputableInPolyTime (fun q : ShareContext S =>
      ((A q.1).digit high (shareIndex (S q.1) q.2).2).code)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) Boolean.encCode)
    (hMul : ComputableInPolyTime (fun a => (A a).mul.code) enc Boolean.encCode)
    (hAdd : ComputableInPolyTime (fun a => (A a).add.code) enc Boolean.encCode)
    (hSub : ComputableInPolyTime (fun a => (A a).sub.code) enc Boolean.encCode)
    (hWrite : ∀ s, ComputableInPolyTime (fun a => ((A a).write s).code) enc Boolean.encCode)
    (hBracket : ∀ s, ComputableInPolyTime (fun a => ((old a).bracketCircuit s).code) enc Boolean.encCode)
    (hWordAdd : ∀ s, ComputableInPolyTime (fun a => ((old a).addCircuit s).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => List.ofFn fun i => (shareStep (S a) (A a) (old a) (W a) i).raw)
      enc (encList rawStepEncoding) := by
  apply Circuit.computableInPolyTime_ofFn_unary hCount
  let input := Circuit.encWithFinUnary enc (fun a => shareCount (S a))
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  have pair := binary_div' idx (hb.comp arg)
  have w := hW.comp arg
  have tape := ht.comp (arg.comp (fst input encNat) |>.prod (snd input encNat))
  let lift (q : ShareContext S) :=
    weightsInputWire (F := F) (κ := κ q.1) (n := n q.1) (w := F.scalarLength (κ q.1)) (S q.1)
  let row (q : ShareContext S) (i : Fin 2) := Step.read (lift q ∘ (W q.1).row i)
  let mask (q : ShareContext S) (i : Fin 3) :=
    Step.read (maskWire (F := F) (κ := κ q.1) (n := n q.1) (w := F.scalarLength (κ q.1))
      (S q.1) (shareIndex (S q.1) q.2).1 i)
  let base₂ (q : ShareContext S) := Step.read (lift q ∘ (W q.1).baseTwo (shareIndex (S q.1) q.2).1)
  let base₁ (q : ShareContext S) (i : Fin 2) :=
    Step.read (lift q ∘ (W q.1).baseOne (shareIndex (S q.1) q.2).1 i)
  let digit (high : Bool) (q : ShareContext S) :=
    (Step.read (fun b : Fin (S q.1).digitWidth =>
      lift q ((W q.1).tape ((S q.1).shiftStart (shareIndex (S q.1) q.2).1 (if high then 0 else 1) + b.val)))).serial
      ((A q.1).digit high (shareIndex (S q.1) q.2).2)
  have hRowRaw (i : Fin 2) : ComputableInPolyTime (fun q => (row q i).raw) input rawStepEncoding :=
    Step.computable_raw_read_words w ((hRow i).comp arg)
  have hBaseRaw₂ : ComputableInPolyTime (fun q => (base₂ q).raw) input rawStepEncoding :=
    Step.computable_raw_read_words ((hE .two).comp arg) hBase₂
  have hBaseRaw₁ (i : Fin 2) : ComputableInPolyTime (fun q => (base₁ q i).raw) input rawStepEncoding :=
    Step.computable_raw_read_words ((hE .one).comp arg) (hBase₁ i)
  have hMaskRaw (i : Fin 3) : ComputableInPolyTime (fun q => (mask q i).raw) input rawStepEncoding := by
    apply Step.computable_raw_read_words w
    have origin := binary_add' (hn.comp arg) (binary_mul' (binary_add' (binary_mul' pair (const 3))
      (const i.val)) (unary_to_binary.comp w))
    apply (computable_contiguousWords w origin).of_enc_eq
    intro q
    apply congrArg (encList encNat)
    apply congrArg List.ofFn
    funext b
    simp only [maskWire, val_batchInputWire, val_batchOutputWire, maskOrdinal, finProdFinEquiv_val,
      shareIndex_pair_val, Function.comp_apply]
  have hDigitRaw (high : Bool) : ComputableInPolyTime (fun q => (digit high q).raw) input rawStepEncoding := by
    apply Step.computable_raw_serial _ (hDigit high)
    apply Step.computable_raw_read_words (hd.comp arg)
    let bit : Fin 2 := if high then 0 else 1
    have origin := binary_add' (hs.comp arg)
      (binary_mul' (binary_add' (binary_mul' pair (const 2)) (const bit.val)) (unary_to_binary.comp (hd.comp arg)))
    apply (computable_tapeBlock (tape := fun q => (W q.1).tape) tape (hd.comp arg) origin).of_enc_eq
    intro q
    apply congrArg (encList encNat)
    apply congrArg List.ofFn
    funext b
    simp only [lift, weightsInputWire, val_batchInputWire, SelectionInstructions.shiftStart,
      shareIndex_pair_val, bit, Function.comp_apply]
  have printed (high : Bool) := computable_writtenShareStep high (hDigitRaw high) hRowRaw hMaskRaw
    hBaseRaw₂ hBaseRaw₁ (hMul.comp arg) (hAdd.comp arg) (hSub.comp arg)
    (fun s => (hWrite s).comp arg) (fun s => (hBracket s).comp arg) (fun s => (hWordAdd s).comp arg)
    (hPay.comp arg)
  exact Step.computable_raw_parallel (printed true) (printed false)

end Obfuscation.FE1.SelectorNetwork

end
