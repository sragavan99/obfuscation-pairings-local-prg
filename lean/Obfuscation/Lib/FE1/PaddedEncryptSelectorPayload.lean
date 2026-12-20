module

public import Obfuscation.Lib.FE1.PaddedEncryptSelectorWeights
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.OfFn

/-!
Outside Lean: cslib-frontier's `Internal.DecoderWords.undelimit_degree`,
binary XOR, and signed arithmetic, and Mathlib's integer cast laws.
Checks the selector payload fields on arbitrary encoded descriptions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def paddedTapeNat (width offset : ℕ) (tape : List Bool) : ℕ :=
  (BitString.equivFin width (tapeWord width offset tape)).val

theorem computable_paddedTapeNat {α : Type} {enc : α ↪ List Bool}
    {width offset : α → ℕ} {tape : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary) (ho : ComputableInPolyTime offset enc encNat)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun a => paddedTapeNat (width a) (offset a) (tape a)) enc encNat := by
  have h := bitsToNat.comp (terminalReadWord_binary_polyTime hw ho ht)
  refine h.of_enc_eq (fun a => congrArg encNat ?_)
  simp only [paddedTapeNat, Function.comp_apply, terminalReadWord, ofBits, ← BitString.lsbValue_eq_foldr_bit,
    BitString.lsbValue_ofFn]

abbrev paddedSelectorPair (p : PaddedSelectorInput) (g m : ℕ) : ℕ :=
  g * paddedSelectorMatchings p + m

def paddedSelectorShift (p : PaddedSelectorInput) (g m side : ℕ) : ℕ :=
  let width := paddedSelectorDigitWidth p
  paddedTapeNat width (paddedSelectorStart p + (paddedSelectorPair p g m * 2 + side) * width) p.1.2.2

def paddedSelectorDigit (p : PaddedSelectorInput) (g m guess side : ℕ) : ℕ :=
  guess ^^^ paddedSelectorShift p g m side

def paddedSelectorMask (C : Configuration) (p : PaddedSelectorInput) (g m field : ℕ) : ℤ :=
  let width := paddedQuadDrawWidth C p.1
  let offset := paddedSelectorStart p + 2 * paddedSelectorDigitWidth p * paddedSelectorTriples p +
    (paddedSelectorPair p g m * 3 + field) * width
  paddedDraw width offset p.1.2.2

def paddedSelectorPosition (p : PaddedSelectorInput) (g m : ℕ) : ℕ :=
  p.2.2.getD (paddedSelectorPair p g m) 0

def paddedSelectorBaseTwo (C : Configuration) (p : PaddedSelectorInput) (g m : ℕ) :=
  let col := paddedSelectorPosition p g m
  let v := p.1.1.2.2
  if col < v then paddedQuadBaseTwo C p.1 (min v col)
  else (paddedQuadGroup C p.1).zero .two

def paddedSelectorBaseOne (C : Configuration) (p : PaddedSelectorInput) (g m : ℕ) (i : Fin 2) :=
  let col := paddedSelectorPosition p g m
  let v := p.1.1.2.2
  if col < v then paddedQuadBaseOne C p.1 i.val (min v col)
  else (paddedQuadGroup C p.1).zero .one

def paddedSelectorExponent (p : PaddedSelectorInput) (high : Bool) (g m guess : ℕ) : ℤ :=
  if high then paddedSelectorDigitBase p * paddedSelectorDigit p g m guess 0
  else paddedSelectorDigit p g m guess 1

def paddedSelectorMaskExponent (high : Bool) (a mask : ℤ) : ℤ :=
  if high then a + mask else a - mask

def paddedSelectorShareTwo (C : Configuration) (p : PaddedSelectorInput) (high : Bool) (g m guess : ℕ) :=
  let G := paddedQuadGroup C p.1
  let exp := paddedSelectorMaskExponent high (paddedSelectorExponent p high g m guess)
    (paddedSelectorMask C p g m 0)
  let bracket := G.bracket .two (exp : G.Scalar)
  if high then G.add .two (paddedSelectorBaseTwo C p g m) bracket else bracket

def paddedSelectorShareOne (C : Configuration) (p : PaddedSelectorInput) (high : Bool) (g m guess : ℕ) (i : Fin 2) :=
  let G := paddedQuadGroup C p.1
  let exp := paddedSelectorMaskExponent high
    (paddedQuadScalar C p.1 1 i.val * paddedSelectorExponent p high g m guess)
    (paddedSelectorMask C p g m i.succ.val)
  let bracket := G.bracket .one (exp : G.Scalar)
  if high then G.add .one (paddedSelectorBaseOne C p g m i) bracket else bracket

def paddedSelectorPayloadWord (C : Configuration) (p : PaddedSelectorInput) (high : Bool) (g m guess : ℕ) :
    List Bool :=
  selectorWriteEncodedShare C.pairing (quadKeyIndex C p.1.1)
    (paddedSelectorShareTwo C p high g m guess, paddedSelectorShareOne C p high g m guess) |> List.ofFn

section CastLaw

variable (C : Configuration) (p : PaddedQuadInput) (S : SelectionInstructions)

abbrev paddedSelectorWords :=
  S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2

abbrev paddedSelectorNativeBase (pair : Fin S.grids × Fin S.matchings) :
    SelectorEncodedTriple C.pairing (quadKeyIndex C p.1) :=
  let col := S.position pair.1 pair.2
  if h : col < p.1.2.2 then quadEncodedBase (quadKeyFromWord C p.1) (paddedQuadRows C p) ⟨col, h⟩
  else ((paddedQuadGroup C p).zero .two, fun _ => (paddedQuadGroup C p).zero .one)

theorem paddedSelectorPosition_eq (pair : Fin S.grids × Fin S.matchings) :
    paddedSelectorPosition (p, S.raw) pair.1.val pair.2.val = S.position pair.1 pair.2 := by
  simp only [paddedSelectorPosition, SelectionInstructions.position,
    List.getD_eq_getElem?_getD, SelectionInstructions.raw, Array.getElem?_toList]
  rfl

theorem paddedSelectorDigit_eq (pair : Fin S.grids × Fin S.matchings)
    (guess : SelectorDigit S.matchingCap) (high : Bool) :
    paddedSelectorDigit (p, S.raw) pair.1.val pair.2.val guess.val (if high then 0 else 1) =
      (xorSelectorDigit guess (if high then (paddedSelectorWords C p S).decodedShifts pair |>.1
        else (paddedSelectorWords C p S).decodedShifts pair |>.2)).val := by
  cases high <;> rfl

theorem paddedSelectorMask_cast (pair : Fin S.grids × Fin S.matchings) (i : Fin 2) :
    let masks := (paddedSelectorWords C p S).encodedMasks (paddedQuadGroup C p) pair
    (paddedSelectorMask C (p, S.raw) pair.1.val pair.2.val 0 : (paddedQuadGroup C p).Scalar) = masks.1 ∧
    (paddedSelectorMask C (p, S.raw) pair.1.val pair.2.val i.succ.val : (paddedQuadGroup C p).Scalar) = masks.2 i := by
  dsimp only [paddedSelectorMask]
  constructor
  all_goals
    rw [paddedDraw_cast]
    simp only [paddedSelectorWords, SelectorDrawWords.encodedMasks, SelectionInstructions.selectorDrawWords,
      SelectionInstructions.maskStart]
    apply congrArg (fun offset => (paddedQuadGroup C p).draw (tapeWord (paddedQuadDrawWidth C p) offset p.2.2))
    rw [show paddedSelectorStart (p, S.raw) = S.tapeStart from rfl,
      show paddedSelectorDigitWidth (p, S.raw) = S.digitWidth from rfl,
      show paddedSelectorTriples (p, S.raw) = S.triples from rfl,
      show paddedSelectorPair (p, S.raw) pair.1.val pair.2.val =
        pair.1.val * S.matchings + pair.2.val from rfl]
  simp only [Fin.val_zero]

theorem paddedSelectorBaseTwo_eq (pair : Fin S.grids × Fin S.matchings) :
    paddedSelectorBaseTwo C (p, S.raw) pair.1.val pair.2.val = (paddedSelectorNativeBase C p S pair).1 := by
  rw [paddedSelectorBaseTwo]
  dsimp only
  rw [paddedSelectorPosition_eq, paddedSelectorNativeBase]
  split
  · rename_i h
    rw [dite_eq_left h, Nat.min_eq_right h.le]
    exact paddedQuadBaseTwo_eq C p ⟨_, h⟩
  · rename_i h
    rw [dite_eq_right h]

theorem paddedSelectorBaseOne_eq (pair : Fin S.grids × Fin S.matchings) (i : Fin 2) :
    paddedSelectorBaseOne C (p, S.raw) pair.1.val pair.2.val i = (paddedSelectorNativeBase C p S pair).2 i := by
  rw [paddedSelectorBaseOne]
  dsimp only
  rw [paddedSelectorPosition_eq, paddedSelectorNativeBase]
  split
  · rename_i h
    rw [dite_eq_left h, Nat.min_eq_right h.le]
    exact paddedQuadBaseOne_eq C p i ⟨_, h⟩
  · rename_i h
    rw [dite_eq_right h]

theorem paddedSelectorPayloadWord_eq (pair : Fin S.grids × Fin S.matchings)
    (guess : SelectorDigit S.matchingCap) (high : Bool) :
    let G := paddedQuadGroup C p
    let words := paddedSelectorWords C p S
    let row := (paddedQuadRows C p).r₁
    let mask := words.encodedMasks G pair
    let digit := xorSelectorDigit guess (if high then (words.decodedShifts pair).1 else (words.decodedShifts pair).2)
    paddedSelectorPayloadWord C (p, S.raw) high pair.1.val pair.2.val guess.val =
      List.ofFn (selectorWriteEncodedShare C.pairing (quadKeyIndex C p.1)
        (if high then selectorEncodedHighShare G (paddedSelectorNativeBase C p S pair) row mask digit
        else selectorEncodedLowShare G row mask digit)) := by
  have hMask (i : Fin 2) := paddedSelectorMask_cast C p S pair i
  have hRow (i : Fin 2) : (paddedQuadScalar C p 1 i.val : (paddedQuadGroup C p).Scalar) =
      (paddedQuadRows C p).r₁ i :=
    paddedQuadScalar_cast C p 1 i
  have hDigit0 := paddedSelectorDigit_eq C p S pair guess true
  have hDigit1 := paddedSelectorDigit_eq C p S pair guess false
  dsimp only [paddedSelectorPayloadWord]
  apply congrArg (fun share : SelectorEncodedTriple C.pairing (quadKeyIndex C p.1) =>
    List.ofFn (selectorWriteEncodedShare C.pairing (quadKeyIndex C p.1) share))
  apply Prod.ext
  · cases high
    · simp only [paddedSelectorShareTwo, paddedSelectorExponent, paddedSelectorMaskExponent, Bool.false_eq_true,
        ite_false, selectorEncodedLowShare, selectorEncodedBracket, selectorLowExponents, Int.cast_sub,
        Int.cast_natCast, (hMask 0).1]
      have e : paddedSelectorDigit (p, S.raw) pair.1.val pair.2.val guess.val 1 =
          (xorSelectorDigit guess ((paddedSelectorWords C p S).decodedShifts pair).2).val := hDigit1
      rw [e]
    · simp only [paddedSelectorShareTwo, paddedSelectorExponent, paddedSelectorMaskExponent, ite_true,
        selectorEncodedHighShare, selectorEncodedBracket, selectorHighExponents, selectorMultiplyShares,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, (hMask 0).1, paddedSelectorBaseTwo_eq]
      have e : paddedSelectorDigit (p, S.raw) pair.1.val pair.2.val guess.val 0 =
          (xorSelectorDigit guess ((paddedSelectorWords C p S).decodedShifts pair).1).val := hDigit0
      rw [e]
      rfl
  · funext i
    cases high
    · simp only [paddedSelectorShareOne, paddedSelectorExponent, paddedSelectorMaskExponent, Bool.false_eq_true,
        ite_false, selectorEncodedLowShare, selectorEncodedBracket, selectorLowExponents, Int.cast_sub,
        Int.cast_mul, Int.cast_natCast, (hMask i).2, hRow]
      have e : paddedSelectorDigit (p, S.raw) pair.1.val pair.2.val guess.val 1 =
          (xorSelectorDigit guess ((paddedSelectorWords C p S).decodedShifts pair).2).val := hDigit1
      rw [e]
    · simp only [paddedSelectorShareOne, paddedSelectorExponent, paddedSelectorMaskExponent, ite_true,
        selectorEncodedHighShare, selectorEncodedBracket, selectorHighExponents, selectorMultiplyShares,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, (hMask i).2, hRow, paddedSelectorBaseOne_eq]
      have e : paddedSelectorDigit (p, S.raw) pair.1.val pair.2.val guess.val 0 =
          (xorSelectorDigit guess ((paddedSelectorWords C p S).decodedShifts pair).1).val := hDigit0
      rw [e]
      rfl

end CastLaw

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedSelectorInput}
  {g m guess : α → ℕ} (hp : ComputableInPolyTime p enc paddedSelectorEncoding)
  (hg : ComputableInPolyTime g enc encNat) (hm : ComputableInPolyTime m enc encNat)

include hp hg hm

theorem computable_paddedSelectorPair :
    ComputableInPolyTime (fun a => paddedSelectorPair (p a) (g a) (m a)) enc encNat :=
  binary_add' (binary_mul' hg (computable_paddedSelectorMatchings hp)) hm

theorem computable_paddedSelectorDigit {side : α → ℕ}
    (hguess : ComputableInPolyTime guess enc encNat) (hs : ComputableInPolyTime side enc encNat) :
    ComputableInPolyTime (fun a => paddedSelectorDigit (p a) (g a) (m a) (guess a) (side a)) enc encNat := by
  have width := computable_paddedSelectorDigitWidth hp
  have pair := computable_paddedSelectorPair hp hg hm
  have offset := binary_add' (computable_paddedSelectorStart hp)
    (binary_mul' (binary_add' (binary_mul' pair (const 2)) hs) (unary_to_binary.comp width))
  exact binary_xor' hguess (computable_paddedTapeNat width offset hp.fst'.snd'.snd')

theorem computable_paddedSelectorMask (C : Configuration) (field : ℕ) :
    ComputableInPolyTime (fun a => paddedSelectorMask C (p a) (g a) (m a) field) enc encIntBin := by
  have width := (computable_drawBits C).comp hp.fst'.fst'.fst'.fst'
  have digit := unary_to_binary.comp (computable_paddedSelectorDigitWidth hp)
  have pair := computable_paddedSelectorPair hp hg hm
  have triples := computable_paddedSelectorTriples hp
  have offset := binary_add' (binary_add' (computable_paddedSelectorStart hp)
    (binary_mul' (binary_mul' (const 2) digit) triples))
    (binary_mul' (binary_add' (binary_mul' pair (const 3)) (const field)) (unary_to_binary.comp width))
  exact computable_paddedTapeDraw width offset hp.fst'.snd'.snd'

theorem computable_paddedSelectorPosition :
    ComputableInPolyTime (fun a => paddedSelectorPosition (p a) (g a) (m a)) enc encNat :=
  listGetD_binary 0 hp.snd'.snd' (computable_paddedSelectorPair hp hg hm)

theorem computable_paddedSelectorBaseTwo (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun a => List.ofFn (paddedSelectorBaseTwo C (p a) (g a) (m a))) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have size := hp.fst'.fst'.snd'.snd'
  have pos := computable_paddedSelectorPosition hp hg hm
  refine (ite_decide (binary_lt' pos (unary_to_binary.comp size))
    (computable_paddedQuadBaseTwo C valid hp.fst' (binary_min_unary' size pos))
    (EncodedGroup.computable_paddedZero valid.2.1 .two hκ hG)).of_enc_eq ?_
  intro a
  dsimp only [paddedSelectorBaseTwo, Function.comp_apply]
  split <;> rfl

theorem computable_paddedSelectorBaseOne (C : Configuration) (valid : C.Valid) (i : Fin 2) :
    ComputableInPolyTime (fun a => List.ofFn (paddedSelectorBaseOne C (p a) (g a) (m a) i)) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have size := hp.fst'.fst'.snd'.snd'
  have pos := computable_paddedSelectorPosition hp hg hm
  refine (ite_decide (binary_lt' pos (unary_to_binary.comp size))
    (computable_paddedQuadBaseOne C valid hp.fst' (const i.val) (binary_min_unary' size pos))
    (EncodedGroup.computable_paddedZero valid.2.1 .one hκ hG)).of_enc_eq ?_
  intro a
  dsimp only [paddedSelectorBaseOne, Function.comp_apply]
  split <;> rfl

theorem computable_paddedSelectorExponent (high : Bool) (hguess : ComputableInPolyTime guess enc encNat) :
    ComputableInPolyTime (fun a => paddedSelectorExponent (p a) high (g a) (m a) (guess a)) enc encIntBin := by
  cases high
  · exact intBin_natCast.comp (computable_paddedSelectorDigit hp hg hm hguess (const 1))
  · exact intBin_natCast.comp (binary_mul' (computable_paddedSelectorDigitBase hp)
      (computable_paddedSelectorDigit hp hg hm hguess (const 0)))

omit hp hg hm in
private theorem computable_paddedSelectorMaskExponent (high : Bool) {a mask : α → ℤ}
    (ha : ComputableInPolyTime a enc encIntBin) (hm : ComputableInPolyTime mask enc encIntBin) :
    ComputableInPolyTime (fun b => paddedSelectorMaskExponent high (a b) (mask b)) enc encIntBin := by
  cases high
  · exact intBin_sub' ha hm
  · exact intBin_add' ha hm

theorem computable_paddedSelectorShareTwo (C : Configuration) (valid : C.Valid) (high : Bool)
    (hguess : ComputableInPolyTime guess enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn (paddedSelectorShareTwo C (p a) high (g a) (m a) (guess a)))
      enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have exp := computable_paddedSelectorMaskExponent high
    (computable_paddedSelectorExponent hp hg hm high hguess)
    (computable_paddedSelectorMask hp hg hm C 0)
  have bracket := EncodedGroup.computable_paddedBracket valid.2.1 .two hκ hG exp
  cases high
  · exact bracket
  · exact EncodedGroup.computable_paddedAdd valid.2.1 .two hκ hG
      (computable_paddedSelectorBaseTwo hp hg hm C valid) bracket

theorem computable_paddedSelectorShareOne (C : Configuration) (valid : C.Valid) (high : Bool)
    (hguess : ComputableInPolyTime guess enc encNat) (i : Fin 2) :
    ComputableInPolyTime (fun a => List.ofFn (paddedSelectorShareOne C (p a) high (g a) (m a) (guess a) i))
      enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have row := computable_paddedQuadScalar C hp.fst' (const 1) (const i.val)
  have exp := computable_paddedSelectorMaskExponent high
    (intBin_mul' row (computable_paddedSelectorExponent hp hg hm high hguess))
    (computable_paddedSelectorMask hp hg hm C i.succ.val)
  have bracket := EncodedGroup.computable_paddedBracket valid.2.1 .one hκ hG exp
  cases high
  · exact bracket
  · exact EncodedGroup.computable_paddedAdd valid.2.1 .one hκ hG
      (computable_paddedSelectorBaseOne hp hg hm C valid i) bracket

end Uniform

theorem computable_paddedWriteSelectorElement {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
    {P : Theorem.PairingImplementation F} {κ : α → ℕ} (valid : P.Valid) (s : PairingSide)
    {word : ∀ a, def_bits (F.elementLength s (κ a))} (hκ : ComputableInPolyTime κ enc encUnary)
    (hw : ComputableInPolyTime (fun a => List.ofFn (word a)) enc encBits) :
    ComputableInPolyTime (fun a => List.ofFn (selectorWriteEncodedElement F (κ a) s (word a))) enc encBits := by
  have width := ((computable_pairingWidths valid).2.2 s).comp hκ
  have raw := Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hw
  have withSentinel := ComputableInPolyTime.bitsAppend raw (const [true])
  have padding := (bitsReplicate false).comp (unary_sub' width (length_bits.comp raw))
  refine (terminalReadWord_polyTime (unary_add' width (const 1)) (const 0)
    (ComputableInPolyTime.bitsAppend withSentinel padding)).of_enc_eq ?_
  intro a
  simp only [selectorWriteEncodedElement, selectorWriteField, terminalReadWord, tapeWord, List.drop_zero,
    Function.comp_apply, List.append_assoc, List.cons_append, List.nil_append]

theorem computable_paddedSelectorPayloadWord {α : Type} {enc : α ↪ List Bool} {p : α → PaddedSelectorInput}
    {g m guess : α → ℕ} (C : Configuration) (valid : C.Valid) (high : Bool)
    (hp : ComputableInPolyTime p enc paddedSelectorEncoding)
    (hg : ComputableInPolyTime g enc encNat) (hm : ComputableInPolyTime m enc encNat)
    (hguess : ComputableInPolyTime guess enc encNat) :
    ComputableInPolyTime (fun a => paddedSelectorPayloadWord C (p a) high (g a) (m a) (guess a)) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have two := computable_paddedWriteSelectorElement valid.2.1 .two hκ
    (computable_paddedSelectorShareTwo hp hg hm C valid high hguess)
  have one (i : Fin 2) := computable_paddedWriteSelectorElement valid.2.1 .one hκ
    (computable_paddedSelectorShareOne hp hg hm C valid high hguess i)
  refine (ComputableInPolyTime.bitsAppend two (ComputableInPolyTime.bitsAppend (one 0) (one 1))).of_enc_eq ?_
  intro a
  dsimp only [paddedSelectorPayloadWord, selectorWriteEncodedShare, selectorJoinShareFields]
  have h : (C.pairing.elementLength .two (quadKeyIndex C (p a).1.1) + 1) +
      ((C.pairing.elementLength .one (quadKeyIndex C (p a).1.1) + 1) +
      (C.pairing.elementLength .one (quadKeyIndex C (p a).1.1) + 1)) =
      SelectorPayWidth C.pairing (quadKeyIndex C (p a).1.1) := by
    simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
    omega
  rw [← List.ofFn_congr h]
  simp only [bitsAppend, List.ofFn_fin_append, Function.comp_apply]

end Obfuscation.FE1.PublicWorkNetwork

end
