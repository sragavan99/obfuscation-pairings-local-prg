module

public import Obfuscation.Lib.FE1.PaddedEncryptGroups
public import Obfuscation.Lib.FE1.PublicWorkQuadCodes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time binary arithmetic and
Mathlib's `Int.cast_natCast` and `Int.cast_mul`.
Checks the native quadratic ciphertext columns and selector bases from
arbitrary serialized levels and binary tape offsets.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedQuadInput := QuadKeyInput × ℕ × List Bool

abbrev paddedQuadEncoding : PaddedQuadInput ↪ List Bool :=
  encProd quadKeyEncoding (encProd encNat encBits)

/-- The integer before the native reduction into the encoded group's scalar ring. -/
def paddedDraw (width offset : ℕ) (tape : List Bool) : ℤ :=
  (BitString.equivFin width (tapeWord width offset tape)).val

theorem paddedDraw_cast {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (width offset : ℕ) (tape : List Bool) :
    (paddedDraw width offset tape : G.Scalar) = G.draw (tapeWord width offset tape) := by
  simp only [paddedDraw, EncodedGroup.draw, modPDraw, Int.cast_natCast]

abbrev paddedQuadDrawWidth (C : Configuration) (p : PaddedQuadInput) : ℕ :=
  C.scalarTapeWidth (instanceOfShape p.1.1.1)

def paddedQuadScalar (C : Configuration) (p : PaddedQuadInput) (r i : ℕ) : ℤ :=
  let draw := paddedQuadDrawWidth C p
  paddedDraw draw (p.2.1 + (2 * r + i) * draw) p.2.2

theorem paddedQuadScalar_cast (C : Configuration) (p : PaddedQuadInput) (r : ℕ) (i : Fin 2) :
    (paddedQuadScalar C p r i.val : (quadGroup C p.1).Scalar) =
      (quadGroup C p.1).draw (tapeWord (paddedQuadDrawWidth C p)
        (p.2.1 + (2 * r + i.val) * paddedQuadDrawWidth C p) p.2.2) :=
  paddedDraw_cast _ _ _ _

theorem computable_paddedQuadScalar {α : Type} {enc : α ↪ List Bool}
    (C : Configuration) {p : α → PaddedQuadInput} {r i : α → ℕ}
    (hp : ComputableInPolyTime p enc paddedQuadEncoding)
    (hr : ComputableInPolyTime r enc encNat) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => paddedQuadScalar C (p a) (r a) (i a)) enc encIntBin := by
  have draw := (computable_drawBits C).comp hp.fst'.fst'.fst'
  have index := binary_add' (binary_mul' (const 2) hr) hi
  have offset := binary_add' hp.snd'.fst' (binary_mul' index (unary_to_binary.comp draw))
  exact computable_paddedTapeDraw draw offset hp.snd'.snd'

abbrev paddedQuadGroup (C : Configuration) (p : PaddedQuadInput) := quadGroup C p.1

def paddedQuadRow (C : Configuration) (p : PaddedQuadInput) (s : PairingSide)
    (start columns col row : ℕ) : (paddedQuadGroup C p).Word s :=
  quadWordRowProduct (paddedQuadGroup C p) s
    (fun i => (paddedQuadScalar C p row i.val : (paddedQuadGroup C p).Scalar))
    (fun i => quadKeyEntry C p.1 s start columns i.val col)

theorem computable_paddedQuadRow {α : Type} {enc : α ↪ List Bool}
    (C : Configuration) (valid : C.Valid) (s : PairingSide)
    {p : α → PaddedQuadInput} {start columns col row : α → ℕ}
    (hp : ComputableInPolyTime p enc paddedQuadEncoding)
    (hStart : ComputableInPolyTime start enc encUnary)
    (hColumns : ComputableInPolyTime columns enc encUnary)
    (hCol : ComputableInPolyTime col enc encUnary)
    (hRow : ComputableInPolyTime row enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadRow C (p a) s
      (start a) (columns a) (col a) (row a))) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'
  have term (i : Fin 2) := EncodedGroup.computable_paddedSmul valid.2.1 s hκ hG
    (computable_paddedQuadScalar C hp hRow (const i.val))
    (computable_quadKeyEntry C valid s hp.fst' hStart hColumns (const i.val) hCol)
  exact EncodedGroup.computable_paddedAdd valid.2.1 s hκ hG (term 0) (term 1)

def paddedQuadC0 (C : Configuration) (p : PaddedQuadInput) (j : ℕ) :=
  paddedQuadRow C p .one (quadKeyA0Start C p.1) 3 j 0

def paddedQuadBaseTwo (C : Configuration) (p : PaddedQuadInput) (j : ℕ) :=
  paddedQuadRow C p .two (quadKeyA2Start C p.1) p.1.2.2 j 2

def paddedQuadBaseOne (C : Configuration) (p : PaddedQuadInput) (i j : ℕ) :=
  paddedQuadRow C p .one (quadKeyStackStart C p.1) (quadKeyStackColumns p.1) (i * p.1.2.2 + j) 0

def paddedQuadY1 (C : Configuration) (p : PaddedQuadInput) (j : ℕ) (z : ℤ) :=
  let G := paddedQuadGroup C p
  G.add .one (paddedQuadRow C p .one (quadKeyA1OneStart C p.1) p.1.2.1 j 1)
    (G.bracket .one (z : G.Scalar))

def paddedQuadY2 (C : Configuration) (p : PaddedQuadInput) (j : ℕ) (z : ℤ) :=
  let G := paddedQuadGroup C p
  G.add .two (paddedQuadBaseTwo C p j) (G.bracket .two (z : G.Scalar))

def paddedQuadY0Left (C : Configuration) (p : PaddedQuadInput) (i j : ℕ) (z : ℤ) :=
  let G := paddedQuadGroup C p
  G.add .one (paddedQuadBaseOne C p i j)
    (G.bracket .one ((paddedQuadScalar C p 1 i * z : ℤ) : G.Scalar))

def paddedQuadY0Right (C : Configuration) (p : PaddedQuadInput) (j i : ℕ) (z : ℤ) :=
  let G := paddedQuadGroup C p
  G.add .one (paddedQuadRow C p .one (quadKeyStackStart C p.1) (quadKeyStackColumns p.1)
    (2 * p.1.2.2 + 2 * j + i) 0)
    (G.smul .one (paddedQuadScalar C p 2 i : G.Scalar) (paddedQuadY1 C p j z))

section Law

variable (C : Configuration) (p : PaddedQuadInput)

abbrev paddedQuadRows := quadDrawRows (paddedQuadGroup C p) (paddedQuadDrawWidth C p) p.2.1 p.2.2

theorem paddedQuadC0_eq (j : Fin 3) :
    paddedQuadC0 C p j.val =
      quadWordRowProduct (paddedQuadGroup C p) .one (paddedQuadRows C p).r₀
        (fun i => (quadKeyFromWord C p.1).a₀ i j) := by
  simp only [paddedQuadC0, paddedQuadRow, quadKeyEntry_a0, paddedQuadScalar_cast]
  rfl

theorem paddedQuadBaseTwo_eq (j : Fin p.1.2.2) :
    paddedQuadBaseTwo C p j.val = (quadEncodedBase (quadKeyFromWord C p.1) (paddedQuadRows C p) j).1 := by
  simp only [paddedQuadBaseTwo, paddedQuadRow, quadKeyEntry_a2, paddedQuadScalar_cast]
  rfl

theorem paddedQuadBaseOne_eq (i : Fin 2) (j : Fin p.1.2.2) :
    paddedQuadBaseOne C p i.val j.val = (quadEncodedBase (quadKeyFromWord C p.1) (paddedQuadRows C p) j).2 i := by
  simp only [paddedQuadBaseOne, paddedQuadRow, ← quadStackIndexEquiv_left_val (u := p.1.2.1) i j,
    quadKeyStackColumns, quadKeyEntry_stack, paddedQuadScalar_cast]
  rfl

theorem paddedQuadY1_eq (j : Fin p.1.2.1) (z : ℤ) :
    paddedQuadY1 C p j.val z =
      (paddedQuadGroup C p).add .one
        (quadWordRowProduct (paddedQuadGroup C p) .one (paddedQuadRows C p).r₁
          (fun i => (quadKeyFromWord C p.1).a₁One i j))
        ((paddedQuadGroup C p).bracket .one (z : (paddedQuadGroup C p).Scalar)) := by
  simp only [paddedQuadY1, paddedQuadRow, quadKeyEntry_a1One, paddedQuadScalar_cast]
  rfl

theorem paddedQuadY2_eq (j : Fin p.1.2.2) (z : ℤ) :
    paddedQuadY2 C p j.val z =
      (quadEncodedEntry (quadKeyFromWord C p.1) (paddedQuadRows C p) j (z : (paddedQuadGroup C p).Scalar)).1 := by
  rw [paddedQuadY2, paddedQuadBaseTwo_eq]
  rfl

theorem paddedQuadY0Left_eq (i : Fin 2) (j : Fin p.1.2.2) (z : ℤ) :
    paddedQuadY0Left C p i.val j.val z =
      (quadEncodedEntry (quadKeyFromWord C p.1) (paddedQuadRows C p) j (z : (paddedQuadGroup C p).Scalar)).2 i := by
  dsimp only [paddedQuadY0Left]
  rw [paddedQuadBaseOne_eq, Int.cast_mul, paddedQuadScalar_cast]
  rfl

theorem paddedQuadY0Right_eq (j : Fin p.1.2.1) (i : Fin 2) (z : ℤ) :
    paddedQuadY0Right C p j.val i.val z =
      (paddedQuadGroup C p).add .one
        (quadWordRowProduct (paddedQuadGroup C p) .one (paddedQuadRows C p).r₀
          (fun h => (quadKeyFromWord C p.1).a₀w₀ h (.inr (j, i))))
        ((paddedQuadGroup C p).smul .one ((paddedQuadRows C p).r₂ i)
          (paddedQuadY1 C p j.val z)) := by
  simp only [paddedQuadY0Right, paddedQuadRow, ← quadStackIndexEquiv_right_val (v := p.1.2.2) j i,
    quadKeyStackColumns, quadKeyEntry_stack, paddedQuadScalar_cast]
  rfl

end Law

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedQuadInput} {i j : α → ℕ} {z : α → ℤ}
    (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc paddedQuadEncoding)

include valid hp

theorem computable_paddedQuadC0 (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadC0 C (p a) (j a))) enc encBits :=
  computable_paddedQuadRow C valid .one hp ((computable_quadKeyA0Start C valid).comp hp.fst')
    (const 3) hj (const 0)

theorem computable_paddedQuadBaseTwo (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadBaseTwo C (p a) (j a))) enc encBits :=
  computable_paddedQuadRow C valid .two hp ((computable_quadKeyA2Start C valid).comp hp.fst')
    hp.fst'.snd'.snd' hj (const 2)

theorem computable_paddedQuadBaseOne (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadBaseOne C (p a) (i a) (j a))) enc encBits :=
  computable_paddedQuadRow C valid .one hp ((computable_quadKeyStackStart C valid).comp hp.fst')
    (computable_quadKeyStackColumns.comp hp.fst') (unary_add' (unary_mul' hi hp.fst'.snd'.snd') hj) (const 0)

theorem computable_paddedQuadY1 (hj : ComputableInPolyTime j enc encUnary)
    (hz : ComputableInPolyTime z enc encIntBin) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadY1 C (p a) (j a) (z a))) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'
  have row := computable_paddedQuadRow C valid .one hp ((computable_quadKeyA1OneStart C valid).comp hp.fst')
    hp.fst'.snd'.fst' hj (const 1)
  exact EncodedGroup.computable_paddedAdd valid.2.1 .one hκ hG row
    (EncodedGroup.computable_paddedBracket valid.2.1 .one hκ hG hz)

theorem computable_paddedQuadY2 (hj : ComputableInPolyTime j enc encUnary)
    (hz : ComputableInPolyTime z enc encIntBin) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadY2 C (p a) (j a) (z a))) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'
  exact EncodedGroup.computable_paddedAdd valid.2.1 .two hκ hG (computable_paddedQuadBaseTwo C valid hp hj)
    (EncodedGroup.computable_paddedBracket valid.2.1 .two hκ hG hz)

theorem computable_paddedQuadY0Left (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hz : ComputableInPolyTime z enc encIntBin) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadY0Left C (p a) (i a) (j a) (z a))) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'
  have scalar := computable_paddedQuadScalar C hp (const 1) (unary_to_binary.comp hi)
  exact EncodedGroup.computable_paddedAdd valid.2.1 .one hκ hG (computable_paddedQuadBaseOne C valid hp hi hj)
    (EncodedGroup.computable_paddedBracket valid.2.1 .one hκ hG (intBin_mul' scalar hz))

theorem computable_paddedQuadY0Right (hj : ComputableInPolyTime j enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hz : ComputableInPolyTime z enc encIntBin) :
    ComputableInPolyTime (fun a => List.ofFn (paddedQuadY0Right C (p a) (j a) (i a) (z a))) enc encBits := by
  have hκ := (computable_quadKeyIndex C).comp hp.fst'
  have hG := (computable_quadKeyDescription C valid).comp hp.fst'
  have col := unary_add' (unary_add' (unary_mul' (const 2) hp.fst'.snd'.snd')
    (unary_mul' (const 2) hj)) hi
  have row := computable_paddedQuadRow C valid .one hp ((computable_quadKeyStackStart C valid).comp hp.fst')
    (computable_quadKeyStackColumns.comp hp.fst') col (const 0)
  have scalar := computable_paddedQuadScalar C hp (const 2) (unary_to_binary.comp hi)
  exact EncodedGroup.computable_paddedAdd valid.2.1 .one hκ hG row
    (EncodedGroup.computable_paddedSmul valid.2.1 .one hκ hG scalar (computable_paddedQuadY1 C valid hp hj hz))

end Uniform

end Obfuscation.FE1.PublicWorkNetwork

end
