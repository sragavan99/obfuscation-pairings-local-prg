module

public import Obfuscation.Lib.FE1.PublicWorkQuadFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks the uniformly printed local circuits for one level of quadratic
ciphertext computation, including the row products retained at omissions.
Outside Lean: cslib-frontier's `Circuit.computableInPolyTime_code_comp`
and polynomial-time unary arithmetic and composition rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev quadGroup (C : Configuration) (p : QuadKeyInput) := (quadKeyFromWord C p).group
abbrev quadScalar (C : Configuration) (p : QuadKeyInput) := C.pairing.scalarLength (quadKeyIndex C p)
abbrev quadElement (C : Configuration) (p : QuadKeyInput) (s : PairingSide) :=
  C.pairing.elementLength s (quadKeyIndex C p)

abbrev quadMultiplyParameters {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ) : ScalarArithmetic.Parameters :=
  (F.scalarLength κ, F.scalarLength κ, F.scalarLength κ, G.order)

abbrev quadKeyMultiply (C : Configuration) (p : QuadKeyInput) (M : ScalarFamily) :
    def_circuit (quadScalar C p + quadScalar C p) (quadScalar C p) :=
  M (quadMultiplyParameters (quadGroup C p))

theorem computable_quadKeyDescription (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : QuadKeyInput => List.ofFn (quadGroup C p).description) quadKeyEncoding encBits :=
  (computable_groupFromLevelWord_description C valid).comp (fst printerEncoding (encProd encUnary encUnary))

theorem computable_quadScalar (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadScalar C) quadKeyEncoding encUnary :=
  (computable_pairingWidths valid.2.1).2.1.comp (computable_quadKeyIndex C)

theorem computable_quadElement (C : Configuration) (valid : C.Valid) (s : PairingSide) :
    ComputableInPolyTime (fun p : QuadKeyInput => quadElement C p s) quadKeyEncoding encUnary :=
  ((computable_pairingWidths valid.2.1).2.2 s).comp (computable_quadKeyIndex C)

theorem computable_quadKeyMultiply (C : Configuration) (valid : C.Valid) (M : ScalarFamily)
    (hM : ComputableInPolyTime (fun a => (M a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (fun p : QuadKeyInput => (quadKeyMultiply C p M).code) quadKeyEncoding Boolean.encCode := by
  let scalar := computable_quadScalar C valid
  have order := EncodedGroup.computable_order valid.2.1 (computable_quadKeyIndex C) (computable_quadKeyDescription C valid)
  exact hM.comp (scalar.prod (scalar.prod (scalar.prod order)))

def quadKeyRow (C : Configuration) (p : QuadKeyInput) (s : PairingSide) (start columns col : ℕ) :
    def_circuit (quadScalar C p + quadScalar C p) (quadElement C p s) :=
  quadWordRowCircuit (quadGroup C p) s (fun i => quadKeyEntry C p s start columns i.val col)

theorem computable_quadKeyRow {α : Type} {enc : α ↪ List Bool} {p : α → QuadKeyInput} {start columns col : α → ℕ}
    (C : Configuration) (valid : C.Valid) (s : PairingSide) (hp : ComputableInPolyTime p enc quadKeyEncoding)
    (hStart : ComputableInPolyTime start enc encUnary) (hColumns : ComputableInPolyTime columns enc encUnary)
    (hCol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun a => (quadKeyRow C (p a) s (start a) (columns a) (col a)).code) enc Boolean.encCode :=
  computable_quadWordRowCircuit s valid.2.1 ((computable_quadKeyIndex C).comp hp)
    ((computable_quadKeyDescription C valid).comp hp)
    (fun i => computable_quadKeyEntry C valid s hp hStart hColumns (const i.val) hCol)

/-- The shared public row circuit with the bracket of a list scalar added. -/
def quadKeyRowBracket (C : Configuration) (p : QuadKeyInput) (s : PairingSide) (start columns col : ℕ) :
    def_circuit ((quadScalar C p + quadScalar C p) + quadScalar C p) (quadElement C p s) :=
  (quadGroup C p).addCircuitOutputs s (quadKeyRow C p s start columns col) ((quadGroup C p).bracketCircuit s)

theorem computable_quadKeyRowBracket {α : Type} {enc : α ↪ List Bool} {p : α → QuadKeyInput} {start columns col : α → ℕ}
    (C : Configuration) (valid : C.Valid) (s : PairingSide) (hp : ComputableInPolyTime p enc quadKeyEncoding)
    (hStart : ComputableInPolyTime start enc encUnary) (hColumns : ComputableInPolyTime columns enc encUnary)
    (hCol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun a => (quadKeyRowBracket C (p a) s (start a) (columns a) (col a)).code)
      enc Boolean.encCode := by
  obtain ⟨add, _, bracket⟩ := EncodedGroup.computable_specializedCodes valid.2.1 s
    ((computable_quadKeyIndex C).comp hp) ((computable_quadKeyDescription C valid).comp hp)
  have scalar := (computable_quadScalar C valid).comp hp
  exact EncodedGroup.computable_addCircuitOutputs s (unary_add' scalar scalar) scalar add
    (computable_quadKeyRow C valid s hp hStart hColumns hCol) bracket

abbrev quadKeyStackColumns (p : QuadKeyInput) : ℕ := 2 * p.2.2 + 2 * p.2.1

theorem computable_quadKeyStackColumns : ComputableInPolyTime quadKeyStackColumns quadKeyEncoding encUnary := by
  have counts := snd printerEncoding (encProd encUnary encUnary)
  exact unary_add' (unary_mul' (const 2) counts.snd') (unary_mul' (const 2) counts.fst')

abbrev quadC0 (C : Configuration) (p : QuadKeyInput) (j : ℕ) :=
  quadKeyRow C p .one (quadKeyA0Start C p) 3 j
abbrev quadY1 (C : Configuration) (p : QuadKeyInput) (j : ℕ) :=
  quadKeyRowBracket C p .one (quadKeyA1OneStart C p) p.2.1 j
abbrev quadY2 (C : Configuration) (p : QuadKeyInput) (j : ℕ) :=
  quadKeyRowBracket C p .two (quadKeyA2Start C p) p.2.2 j
abbrev quadLeftBase (C : Configuration) (p : QuadKeyInput) (i j : ℕ) :=
  quadKeyRow C p .one (quadKeyStackStart C p) (quadKeyStackColumns p) (i * p.2.2 + j)
abbrev quadSecondBase (C : Configuration) (p : QuadKeyInput) (j : ℕ) :=
  quadKeyRow C p .two (quadKeyA2Start C p) p.2.2 j

/-- With a present second-list scalar, add the product of that scalar and r₁. -/
def quadY0Left (C : Configuration) (p : QuadKeyInput) (M : ScalarFamily) (i j : ℕ) :
    def_circuit ((quadScalar C p + quadScalar C p) + (quadScalar C p + quadScalar C p)) (quadElement C p .one) :=
  (quadGroup C p).addCircuitOutputs .one (quadLeftBase C p i j)
    (((quadGroup C p).bracketCircuit .one).comp (quadKeyMultiply C p M))

/-- A right cross term takes one r₂ scalar and the already written y₁ word. -/
def quadY0Right (C : Configuration) (p : QuadKeyInput) (j i : ℕ) :
    def_circuit ((quadScalar C p + quadScalar C p) + (quadScalar C p + quadElement C p .one))
      (quadElement C p .one) :=
  let row := quadKeyRow C p .one (quadKeyStackStart C p) (quadKeyStackColumns p) (2 * p.2.2 + 2 * j + i)
  (quadGroup C p).addCircuitOutputs .one row ((quadGroup C p).smulCircuit .one)

theorem quadC0_eq (C : Configuration) (p : QuadKeyInput) (j : Fin 3) :
    quadC0 C p j.val = (quadKeyFromWord C p).c0Circuit j := by
  simp only [quadC0, quadKeyRow, QuadEncodedPublicKey.c0Circuit, quadKeyEntry_a0]

theorem quadY1_eq (C : Configuration) (p : QuadKeyInput) (j : Fin p.2.1) :
    quadY1 C p j.val = (quadKeyFromWord C p).y1Circuit j := by
  simp only [quadY1, quadKeyRowBracket, quadKeyRow, QuadEncodedPublicKey.y1Circuit, quadKeyEntry_a1One]

theorem quadY2_eq (C : Configuration) (p : QuadKeyInput) (j : Fin p.2.2) :
    quadY2 C p j.val = (quadKeyFromWord C p).y2Circuit j := by
  simp only [quadY2, quadKeyRowBracket, quadKeyRow, QuadEncodedPublicKey.y2Circuit, quadKeyEntry_a2]

theorem quadLeftBase_eq (C : Configuration) (p : QuadKeyInput) (i : Fin 2) (j : Fin p.2.2) :
    quadLeftBase C p i.val j.val = quadWordRowCircuit (quadGroup C p) .one
      (fun k => (quadKeyFromWord C p).a₀w₀ k (.inl (i, j))) := by
  unfold quadLeftBase quadKeyRow
  simp only [← quadStackIndexEquiv_left_val (u := p.2.1) i j, quadKeyEntry_stack]

theorem quadSecondBase_eq (C : Configuration) (p : QuadKeyInput) (j : Fin p.2.2) :
    quadSecondBase C p j.val = quadWordRowCircuit (quadGroup C p) .two (fun i => (quadKeyFromWord C p).a₂ i j) := by
  simp only [quadSecondBase, quadKeyRow, quadKeyEntry_a2]

theorem quadY0Left_eq (C : Configuration) (p : QuadKeyInput) (M : ScalarFamily) (i : Fin 2) (j : Fin p.2.2) :
    quadY0Left C p M i.val j.val = (quadKeyFromWord C p).y0LeftCircuit (quadKeyMultiply C p M) i j := by
  simp only [quadY0Left, quadLeftBase_eq, QuadEncodedPublicKey.y0LeftCircuit]

theorem quadY0Right_eq (C : Configuration) (p : QuadKeyInput) (j : Fin p.2.1) (i : Fin 2) :
    quadY0Right C p j.val i.val = (quadKeyFromWord C p).y0RightCircuit j i := by
  unfold quadY0Right quadKeyRow QuadEncodedPublicKey.y0RightCircuit
  simp only [← quadStackIndexEquiv_right_val (v := p.2.2) j i, quadKeyEntry_stack]

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → QuadKeyInput} {i j : α → ℕ}
  (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadKeyEncoding)

include valid hp

theorem computable_quadC0 (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => (quadC0 C (p a) (j a)).code) enc Boolean.encCode :=
  computable_quadKeyRow C valid .one hp ((computable_quadKeyA0Start C valid).comp hp) (const 3) hj

theorem computable_quadY1 (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => (quadY1 C (p a) (j a)).code) enc Boolean.encCode :=
  computable_quadKeyRowBracket C valid .one hp ((computable_quadKeyA1OneStart C valid).comp hp) hp.snd'.fst' hj

theorem computable_quadY2 (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => (quadY2 C (p a) (j a)).code) enc Boolean.encCode :=
  computable_quadKeyRowBracket C valid .two hp ((computable_quadKeyA2Start C valid).comp hp) hp.snd'.snd' hj

theorem computable_quadLeftBase (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => (quadLeftBase C (p a) (i a) (j a)).code) enc Boolean.encCode :=
  computable_quadKeyRow C valid .one hp ((computable_quadKeyStackStart C valid).comp hp)
    (computable_quadKeyStackColumns.comp hp) (unary_add' (unary_mul' hi hp.snd'.snd') hj)

theorem computable_quadSecondBase (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => (quadSecondBase C (p a) (j a)).code) enc Boolean.encCode :=
  computable_quadKeyRow C valid .two hp ((computable_quadKeyA2Start C valid).comp hp) hp.snd'.snd' hj

theorem computable_quadY0Left (M : ScalarFamily)
    (hM : ComputableInPolyTime (fun a => (M a).code) ScalarArithmetic.parameterEncoding Boolean.encCode)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => (quadY0Left C (p a) M (i a) (j a)).code) enc Boolean.encCode := by
  obtain ⟨add, _, bracket⟩ := EncodedGroup.computable_specializedCodes valid.2.1 .one
    ((computable_quadKeyIndex C).comp hp) ((computable_quadKeyDescription C valid).comp hp)
  have scalar := (computable_quadScalar C valid).comp hp
  have row := unary_add' scalar scalar
  have product := (computable_quadKeyMultiply C valid M hM).comp hp
  have productBracket := Circuit.computableInPolyTime_code_comp (unary_to_binary.comp row) bracket product
  exact EncodedGroup.computable_addCircuitOutputs .one row row add
    (computable_quadLeftBase C valid hp hi hj) productBracket

theorem computable_quadY0Right (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => (quadY0Right C (p a) (j a) (i a)).code) enc Boolean.encCode := by
  obtain ⟨add, smul, _⟩ := EncodedGroup.computable_specializedCodes valid.2.1 .one
    ((computable_quadKeyIndex C).comp hp) ((computable_quadKeyDescription C valid).comp hp)
  have scalar := (computable_quadScalar C valid).comp hp
  have one := (computable_quadElement C valid .one).comp hp
  have column := unary_add' (unary_add' (unary_mul' (const 2) hp.snd'.snd') (unary_mul' (const 2) hj)) hi
  have row := computable_quadKeyRow C valid .one hp ((computable_quadKeyStackStart C valid).comp hp)
    (computable_quadKeyStackColumns.comp hp) column
  exact EncodedGroup.computable_addCircuitOutputs .one (unary_add' scalar scalar) (unary_add' scalar one) add row smul

end Uniform

end Obfuscation.FE1.PublicWorkNetwork

end
