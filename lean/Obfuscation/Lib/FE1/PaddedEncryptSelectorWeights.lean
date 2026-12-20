module

public import Obfuscation.Lib.FE1.PaddedEncryptQuadratic
public import Obfuscation.Lib.FE1.SelectorPointerWires
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Outside Lean: cslib-frontier's binary divisions, comparisons and test-bit
machine, and Mathlib's `Matrix.det_fin_two`, `ZMod.val_eq_zero`, and
integer cast laws.
Checks the repaired selector weights and their pointer bits using binary
coordinates on arbitrary keys and tapes.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Bilinear Cslib Turing.MultiTapeTM ComputableInPolyTime SelectorNetwork

abbrev PaddedSelectorInput := PaddedQuadInput × RawSelector
abbrev paddedSelectorEncoding : PaddedSelectorInput ↪ List Bool :=
  encProd paddedQuadEncoding rawSelectorEncoding

abbrev paddedSelectorCap (p : PaddedSelectorInput) : ℕ := p.2.1.getD 1 0
abbrev paddedSelectorGrids (p : PaddedSelectorInput) : ℕ := p.2.1.getD 2 0
abbrev paddedSelectorMatchings (p : PaddedSelectorInput) : ℕ := p.2.1.getD 3 0
abbrev paddedSelectorStart (p : PaddedSelectorInput) : ℕ := p.2.1.getD 4 0
abbrev paddedSelectorTriples (p : PaddedSelectorInput) : ℕ := paddedSelectorGrids p * paddedSelectorMatchings p
abbrev paddedSelectorDigitWidth (p : PaddedSelectorInput) : ℕ := digitExponent (paddedSelectorCap p)
abbrev paddedSelectorDigitBase (p : PaddedSelectorInput) : ℕ := digitBase (paddedSelectorCap p)

abbrev paddedSelectorPayWidth (C : Configuration) (p : PaddedSelectorInput) : ℕ :=
  SelectorPayWidth C.pairing (quadKeyIndex C p.1.1)

abbrev paddedSelectorPayloadWidth (C : Configuration) (p : PaddedSelectorInput) : ℕ :=
  SelectorPayloadLength C.pairing (quadKeyIndex C p.1.1)

section ParameterMachines

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedSelectorInput}
  (hp : ComputableInPolyTime p enc paddedSelectorEncoding)

include hp

theorem computable_paddedSelectorCap :
    ComputableInPolyTime (fun a => paddedSelectorCap (p a)) enc encNat :=
  listGetD_binary 0 hp.snd'.fst' (const 1)

theorem computable_paddedSelectorGrids :
    ComputableInPolyTime (fun a => paddedSelectorGrids (p a)) enc encNat :=
  listGetD_binary 0 hp.snd'.fst' (const 2)

theorem computable_paddedSelectorMatchings :
    ComputableInPolyTime (fun a => paddedSelectorMatchings (p a)) enc encNat :=
  listGetD_binary 0 hp.snd'.fst' (const 3)

theorem computable_paddedSelectorStart :
    ComputableInPolyTime (fun a => paddedSelectorStart (p a)) enc encNat :=
  listGetD_binary 0 hp.snd'.fst' (const 4)

theorem computable_paddedSelectorTriples :
    ComputableInPolyTime (fun a => paddedSelectorTriples (p a)) enc encNat :=
  binary_mul' (computable_paddedSelectorGrids hp) (computable_paddedSelectorMatchings hp)

theorem computable_paddedSelectorDigitWidth :
    ComputableInPolyTime (fun a => paddedSelectorDigitWidth (p a)) enc encUnary :=
  computable_exactDigitWidth.comp (computable_paddedSelectorCap hp)

theorem computable_paddedSelectorDigitBase :
    ComputableInPolyTime (fun a => paddedSelectorDigitBase (p a)) enc encNat :=
  computable_exactDigitBase.comp (computable_paddedSelectorCap hp)

theorem computable_paddedSelectorPayWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun a => paddedSelectorPayWidth C (p a)) enc encUnary := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have w (s : PairingSide) := ((computable_pairingWidths valid.2.1).2.2 s).comp hκ
  exact unary_add' (unary_add' (w .two) (unary_mul' (const 2) (w .one))) (const 3)

theorem computable_paddedSelectorPayloadWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun a => paddedSelectorPayloadWidth C (p a)) enc encUnary :=
  unary_add' (const 1) (unary_mul' (const 2) (computable_paddedSelectorPayWidth hp C valid))

end ParameterMachines

def paddedSelectorDrawStart (C : Configuration) (p : PaddedSelectorInput) : ℕ :=
  let draw := paddedQuadDrawWidth C p.1
  paddedSelectorStart p + 2 * paddedSelectorDigitWidth p * paddedSelectorTriples p +
    3 * draw * paddedSelectorTriples p

def paddedMatrixDraw (C : Configuration) (p : PaddedSelectorInput) (bit g guess i j : ℕ) : ℤ :=
  let draw := paddedQuadDrawWidth C p.1
  let offset := paddedSelectorDrawStart C p +
    ((((bit * paddedSelectorGrids p + g) * paddedSelectorDigitBase p + guess) * 2 + i) * 2 + j) * draw
  paddedDraw draw offset p.1.2.2

def paddedColumnDraw (C : Configuration) (p : PaddedSelectorInput) (bit m guess i : ℕ) : ℤ :=
  let draw := paddedQuadDrawWidth C p.1
  let offset := paddedSelectorDrawStart C p +
    draw * paddedSelectorPayloadWidth C p * paddedSelectorDigitBase p * (4 * paddedSelectorGrids p) +
    (((bit * paddedSelectorMatchings p + m) * paddedSelectorDigitBase p + guess) * 2 + i) * draw
  paddedDraw draw offset p.1.2.2

def paddedMatrixWeight (C : Configuration) (p : PaddedSelectorInput) (bit g guess i j : ℕ) : ℤ :=
  let value := paddedMatrixDraw C p bit g guess
  let det := value 0 0 * value 1 1 - value 0 1 * value 1 0
  if paddedScalarValue (paddedQuadGroup C p.1).order det = 0 then
    if i = j then 1 else 0
  else value i j

def paddedColumnWeight (C : Configuration) (p : PaddedSelectorInput) (bit m guess i : ℕ) : ℤ :=
  let value := paddedColumnDraw C p bit m guess
  let order := (paddedQuadGroup C p.1).order
  if paddedScalarValue order (value 0) = 0 ∧ paddedScalarValue order (value 1) = 0 then
    if i = 0 then 1 else 0
  else value i

section CastLaw

variable (C : Configuration) (p : PaddedQuadInput) (S : SelectionInstructions)

private theorem matrixDraw_cast (bit : SelectorPayloadBit C.pairing (quadKeyIndex C p.1))
    (g : Fin S.grids) (guess : SelectorDigit S.matchingCap) (i j : Fin 2) :
    let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
    (paddedMatrixDraw C (p, S.raw) bit.val g.val guess.val i.val j.val : (paddedQuadGroup C p).Scalar) =
      (paddedQuadGroup C p).draw (words.matrix bit g guess i j) := by
  dsimp only [paddedMatrixDraw]
  rw [paddedDraw_cast]
  rfl

private theorem columnDraw_cast (bit : SelectorPayloadBit C.pairing (quadKeyIndex C p.1))
    (m : Fin S.matchings) (guess : SelectorDigit S.matchingCap) (i : Fin 2) :
    let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
    (paddedColumnDraw C (p, S.raw) bit.val m.val guess.val i.val : (paddedQuadGroup C p).Scalar) =
      (paddedQuadGroup C p).draw (words.column bit m guess i) := by
  dsimp only [paddedColumnDraw]
  rw [paddedDraw_cast]
  rfl

theorem paddedMatrixWeight_cast (bit : SelectorPayloadBit C.pairing (quadKeyIndex C p.1))
    (g : Fin S.grids) (guess : SelectorDigit S.matchingCap) (i j : Fin 2) :
    let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
    (paddedMatrixWeight C (p, S.raw) bit.val g.val guess.val i.val j.val : (paddedQuadGroup C p).Scalar) =
      words.encodedMatrix (paddedQuadGroup C p) bit g guess i j := by
  let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
  let G := paddedQuadGroup C p
  let mat : Matrix (Fin 2) (Fin 2) G.Scalar := fun i j => G.draw (words.matrix bit g guess i j)
  let val := paddedMatrixDraw C (p, S.raw) bit.val g.val guess.val
  have cast (a b : Fin 2) : (val a.val b.val : G.Scalar) = mat a b :=
    matrixDraw_cast C p S bit g guess a b
  have det : ((val 0 0 * val 1 1 - val 0 1 * val 1 0 : ℤ) : G.Scalar) = mat.det := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Matrix.det_fin_two]
    rw [← cast 0 0, ← cast 1 1, ← cast 0 1, ← cast 1 0]
    rfl
  change ((if paddedScalarValue G.order (val 0 0 * val 1 1 - val 0 1 * val 1 0) = 0 then
    if i.val = j.val then 1 else 0 else val i.val j.val : ℤ) : G.Scalar) =
      (repairSelectorMatrix mat) i j
  have test : paddedScalarValue G.order (val 0 0 * val 1 1 - val 0 1 * val 1 0) = 0 ↔ mat.det = 0 := by
    rw [paddedScalarValue_eq, ZMod.val_eq_zero, det]
  rw [repairSelectorMatrix]
  by_cases h : mat.det = 0
  · rw [ite_eq_left (test.mpr h), ite_eq_left h, Matrix.one_apply]
    by_cases he : i = j
    · subst j
      simp
    · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
      simp [he, hne]
  · rw [ite_eq_right (test.not.mpr h), ite_eq_right h, cast]

theorem paddedColumnWeight_cast (bit : SelectorPayloadBit C.pairing (quadKeyIndex C p.1))
    (m : Fin S.matchings) (guess : SelectorDigit S.matchingCap) (i : Fin 2) :
    let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
    (paddedColumnWeight C (p, S.raw) bit.val m.val guess.val i.val : (paddedQuadGroup C p).Scalar) =
      words.encodedColumn (paddedQuadGroup C p) bit m guess i := by
  let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
  let G := paddedQuadGroup C p
  let col := fun j : Fin 2 => G.draw (words.column bit m guess j)
  let val := paddedColumnDraw C (p, S.raw) bit.val m.val guess.val
  have cast (a : Fin 2) : (val a.val : G.Scalar) = col a := columnDraw_cast C p S bit m guess a
  have zero : col = 0 ↔ col 0 = 0 ∧ col 1 = 0 := by
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · intro h
      funext j
      fin_cases j
      · exact h.1
      · exact h.2
  change ((if paddedScalarValue G.order (val 0) = 0 ∧ paddedScalarValue G.order (val 1) = 0 then
    if i.val = 0 then 1 else 0 else val i.val : ℤ) : G.Scalar) = (repairSelectorColumn col) i
  have h0 : (val 0 : G.Scalar) = col 0 := cast 0
  have h1 : (val 1 : G.Scalar) = col 1 := cast 1
  have test : (paddedScalarValue G.order (val 0) = 0 ∧
      paddedScalarValue G.order (val 1) = 0) ↔ col = 0 := by
    rw [paddedScalarValue_eq, paddedScalarValue_eq, ZMod.val_eq_zero, ZMod.val_eq_zero, h0, h1, ← zero]
  rw [repairSelectorColumn]
  by_cases h : col = 0
  · rw [ite_eq_left (test.mpr h), ite_eq_left h]
    by_cases eq : i = 0
    · subst i
      simp
    · have hne : i.val ≠ 0 := fun h => eq (Fin.ext h)
      simp [eq, hne]
  · rw [ite_eq_right (test.not.mpr h), ite_eq_right h, cast]

end CastLaw

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedSelectorInput}
  {bit item guess i j : α → ℕ} (C : Configuration) (hp : ComputableInPolyTime p enc paddedSelectorEncoding)

include hp

private theorem computable_paddedSelectorDrawStart :
    ComputableInPolyTime (fun a => paddedSelectorDrawStart C (p a)) enc encNat := by
  have draw := unary_to_binary.comp ((computable_drawBits C).comp hp.fst'.fst'.fst'.fst')
  have digit := unary_to_binary.comp (computable_paddedSelectorDigitWidth hp)
  have triples := computable_paddedSelectorTriples hp
  exact binary_add' (binary_add' (computable_paddedSelectorStart hp)
    (binary_mul' (binary_mul' (const 2) digit) triples))
    (binary_mul' (binary_mul' (const 3) draw) triples)

private theorem computable_paddedMatrixDraw (hb : ComputableInPolyTime bit enc encNat)
    (hg : ComputableInPolyTime item enc encNat) (hguess : ComputableInPolyTime guess enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => paddedMatrixDraw C (p a) (bit a) (item a) (guess a) (i a) (j a))
      enc encIntBin := by
  have draw := (computable_drawBits C).comp hp.fst'.fst'.fst'.fst'
  have base := computable_paddedSelectorDigitBase hp
  have grids := computable_paddedSelectorGrids hp
  have address := binary_add' (binary_mul' (binary_add' (binary_mul' hb grids) hg) base) hguess
  have entry := binary_add' (binary_mul' (binary_add' (binary_mul' address (const 2)) hi) (const 2)) hj
  exact computable_paddedTapeDraw draw (binary_add' (computable_paddedSelectorDrawStart C hp)
    (binary_mul' entry (unary_to_binary.comp draw))) hp.fst'.snd'.snd'

private theorem computable_paddedColumnDraw (valid : C.Valid) (hb : ComputableInPolyTime bit enc encNat)
    (hm : ComputableInPolyTime item enc encNat) (hguess : ComputableInPolyTime guess enc encNat)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => paddedColumnDraw C (p a) (bit a) (item a) (guess a) (i a)) enc encIntBin := by
  have draw := (computable_drawBits C).comp hp.fst'.fst'.fst'.fst'
  have drawB := unary_to_binary.comp draw
  have base := computable_paddedSelectorDigitBase hp
  have grids := computable_paddedSelectorGrids hp
  have matchings := computable_paddedSelectorMatchings hp
  have payload := unary_to_binary.comp (computable_paddedSelectorPayloadWidth hp C valid)
  have before := binary_mul' (binary_mul' (binary_mul' drawB payload) base) (binary_mul' (const 4) grids)
  have address := binary_add' (binary_mul' (binary_add' (binary_mul' hb matchings) hm) base) hguess
  have entry := binary_add' (binary_mul' address (const 2)) hi
  exact computable_paddedTapeDraw draw (binary_add' (binary_add' (computable_paddedSelectorDrawStart C hp) before)
    (binary_mul' entry drawB)) hp.fst'.snd'.snd'

theorem computable_paddedMatrixWeight (valid : C.Valid) (hb : ComputableInPolyTime bit enc encNat)
    (hg : ComputableInPolyTime item enc encNat) (hguess : ComputableInPolyTime guess enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => paddedMatrixWeight C (p a) (bit a) (item a) (guess a) (i a) (j a))
      enc encIntBin := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have order := EncodedGroup.computable_order valid.2.1 hκ hG
  have hDraw (i j : ℕ) := computable_paddedMatrixDraw C hp hb hg hguess (const i) (const j)
  have det := intBin_sub' (intBin_mul' (hDraw 0 0) (hDraw 1 1)) (intBin_mul' (hDraw 0 1) (hDraw 1 0))
  exact ite_decide (decide_eq' (computable_paddedScalarValue order det) (const 0))
    (ite_decide (decide_eq' hi hj) (const 1) (const 0)) (computable_paddedMatrixDraw C hp hb hg hguess hi hj)

theorem computable_paddedColumnWeight (valid : C.Valid) (hb : ComputableInPolyTime bit enc encNat)
    (hm : ComputableInPolyTime item enc encNat) (hguess : ComputableInPolyTime guess enc encNat)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => paddedColumnWeight C (p a) (bit a) (item a) (guess a) (i a))
      enc encIntBin := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have order := EncodedGroup.computable_order valid.2.1 hκ hG
  have hDraw (i : ℕ) := computable_paddedColumnDraw C hp valid hb hm hguess (const i)
  have zero (i : ℕ) := decide_eq' (computable_paddedScalarValue order (hDraw i)) (const 0)
  have test := (of_finite (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp ((zero 0).prod (zero 1))
  refine (test.ite (ite_decide (decide_eq' hi (const 0)) (const 1) (const 0))
    (computable_paddedColumnDraw C hp valid hb hm hguess hi)).of_enc_eq ?_
  intro a
  simp only [paddedColumnWeight, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

end Uniform

/-- Read one pointer bit after decoding the invocation's row-major coordinates. -/
def paddedSelectorWeightBit (C : Configuration) (p : PaddedSelectorInput)
    (invocation item bit : ℕ) (grid : Bool) : Bool :=
  let payload := paddedSelectorPayloadWidth C p
  let base := paddedSelectorDigitBase p
  let digits := invocation / (payload * 4)
  let tail := invocation % (payload * 4)
  let payloadBit := tail / 4
  let out := (tail % 4) / 2
  let inner := (tail % 4) % 2
  let order := (paddedQuadGroup C p.1).order
  if invocation < base * base * (payload * 4) then
    if grid then
      if item < paddedSelectorGrids p then
        (paddedScalarValue order (paddedMatrixWeight C p payloadBit item (digits / base) out inner)).testBit bit
      else false
    else if item < paddedSelectorMatchings p then
      (paddedScalarValue order (paddedColumnWeight C p payloadBit item (digits % base) inner)).testBit bit
    else false
  else false

theorem computable_paddedSelectorWeightBit (C : Configuration) (valid : C.Valid)
    {α : Type} {enc : α ↪ List Bool} {p : α → PaddedSelectorInput} {invocation item bit : α → ℕ}
    {grid : α → Bool} (hp : ComputableInPolyTime p enc paddedSelectorEncoding)
    (hinv : ComputableInPolyTime invocation enc encNat) (hitem : ComputableInPolyTime item enc encNat)
    (hbit : ComputableInPolyTime bit enc encNat) (hgrid : ComputableInPolyTime grid enc encBool) :
    ComputableInPolyTime (fun a => paddedSelectorWeightBit C (p a) (invocation a) (item a) (bit a) (grid a))
      enc encBool := by
  have payload := unary_to_binary.comp (computable_paddedSelectorPayloadWidth hp C valid)
  have p4 := binary_mul' payload (const 4)
  have base := computable_paddedSelectorDigitBase hp
  have digits := binary_div' hinv p4
  have tail := binary_mod' hinv p4
  have payloadBit := binary_div' tail (const 4)
  have component := binary_mod' tail (const 4)
  have out := binary_div' component (const 2)
  have inner := binary_mod' component (const 2)
  have hκ := (computable_quadKeyIndex C).comp hp.fst'.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'.fst'
  have order := EncodedGroup.computable_order valid.2.1 hκ hG
  have matrix := computable_paddedMatrixWeight C hp valid payloadBit hitem (binary_div' digits base) out inner
  have column := computable_paddedColumnWeight C hp valid payloadBit hitem (binary_mod' digits base) inner
  exact ite_decide (binary_lt' hinv (binary_mul' (binary_mul' base base) p4))
    (hgrid.ite
      (ite_decide (binary_lt' hitem (computable_paddedSelectorGrids hp))
        (binary_testBit_binary (computable_paddedScalarValue order matrix) hbit) (const false))
      (ite_decide (binary_lt' hitem (computable_paddedSelectorMatchings hp))
        (binary_testBit_binary (computable_paddedScalarValue order column) hbit) (const false)))
    (const false)

theorem paddedSelectorWeightBit_eq (C : Configuration) (p : PaddedQuadInput) (S : SelectionInstructions)
    (invocation item bit : ℕ) (grid : Bool) :
    paddedSelectorWeightBit C (p, S.raw) invocation item bit grid =
      (do
        if h : invocation < selectorInvocationCount
            (C.pairing.elementLength .one (quadKeyIndex C p.1))
            (C.pairing.elementLength .two (quadKeyIndex C p.1)) S.matchingCap then
          let G := paddedQuadGroup C p
          let words := S.selectorDrawWords C.pairing (quadKeyIndex C p.1) (paddedQuadDrawWidth C p) p.2.2
          let slot := invocationOf S ⟨invocation, h⟩
          if grid then
            if hitem : item < S.grids then
              pure ((words.encodedGridWeight G slot ⟨item, hitem⟩).val.testBit bit)
            else none
          else if hitem : item < S.matchings then
            pure ((words.encodedMatchingWeight G slot ⟨item, hitem⟩).val.testBit bit)
          else none
        else none : Option Bool).getD false := by
  have count : S.digitBase * S.digitBase * (SelectorPayloadLength C.pairing (quadKeyIndex C p.1) * 4) =
      selectorInvocationCount (C.pairing.elementLength .one (quadKeyIndex C p.1))
        (C.pairing.elementLength .two (quadKeyIndex C p.1)) S.matchingCap := by
    simp only [selectorInvocationCount, weightedInvocations, SelectorPayloadLength, selectorPayloadLength, pow_two]
    ac_rfl
  unfold paddedSelectorWeightBit
  dsimp only
  change (if invocation < S.digitBase * S.digitBase * (_ * 4) then _ else _) = _
  rw [count]
  split
  · rename_i h
    let slot := invocationOf S ⟨invocation, h⟩
    have hg (hitem : item < S.grids) :=
      paddedMatrixWeight_cast C p S slot.2.1 ⟨item, hitem⟩ slot.1.1 slot.2.2.1 slot.2.2.2
    have hm (hitem : item < S.matchings) :=
      paddedColumnWeight_cast C p S slot.2.1 ⟨item, hitem⟩ slot.1.2 slot.2.2.2
    by_cases hgrid : grid = true
    · by_cases hitem : item < S.grids
      · simp only [hgrid, ite_true, show paddedSelectorGrids (p, S.raw) = S.grids from rfl, hitem,
          Option.pure_def, paddedScalarValue_eq]
        change ((paddedMatrixWeight C (p, S.raw) slot.2.1.val item slot.1.1.val slot.2.2.1.val
          slot.2.2.2.val : (paddedQuadGroup C p).Scalar).val.testBit bit) = _
        rw [hg hitem]
        rfl
      · simp only [hgrid, ite_true, show paddedSelectorGrids (p, S.raw) = S.grids from rfl, hitem,
          ite_false, dite_false, Option.getD_none]
    · by_cases hitem : item < S.matchings
      · simp only [hgrid, show paddedSelectorMatchings (p, S.raw) = S.matchings from rfl, hitem,
          Option.pure_def, paddedScalarValue_eq]
        change ((paddedColumnWeight C (p, S.raw) slot.2.1.val item slot.1.2.val slot.2.2.2.val :
          (paddedQuadGroup C p).Scalar).val.testBit bit) = _
        rw [hm hitem]
        rfl
      · have hgfalse : grid = false := Bool.eq_false_iff.mpr hgrid
        simp only [hgfalse, Bool.false_eq_true, ite_false, show paddedSelectorMatchings (p, S.raw) = S.matchings from rfl,
          hitem, dite_false, Option.getD_none]
  · rfl

end Obfuscation.FE1.PublicWorkNetwork

end
