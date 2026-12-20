module

public import Obfuscation.Lib.FE1.PaddedDecryptCiphertextVectors
public import Obfuscation.Lib.FE1.PaddedDecryptQuad
public import Obfuscation.Lib.FE1.PaddedParserDimensions
public import Obfuscation.Lib.FE1.PaddedNativeParserColumns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's `binary_min_unary'`, list lookup and
bounded enumeration, and Lean's finite ordinal enumeration.
Checks a whole quadratic decryption level with a supplied coefficient table.
The encoded public and secret word lengths bound the unary iteration counts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

abbrev PaddedDecryptLevelInput :=
  (InstructionInput × List Bool) × (List Bool × List Bool) × List RawRecoveredColumn
abbrev PaddedDecryptLevelEncoding :=
  encProd (encProd instructionInputEncoding encBits)
    (encProd (encProd encBits encBits) (encList RawRecoveredColumnEncoding))

def paddedDecryptQuadKey (C : Configuration) (t : ℕ) (p : PaddedDecryptLevelInput) : QuadKeyInput :=
  let u := min p.1.2.length (exactRawFirstWidth C p.1.1 t)
  let v := min p.1.2.length (exactRawSecondWidth C p.1.1 t)
  ((p.1.1.1, p.1.2), u, v)

theorem paddedDecryptQuadKey_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptQuadKey C t) PaddedDecryptLevelEncoding quadKeyEncoding := by
  let p := id' (encIn := PaddedDecryptLevelEncoding)
  let len := length_bits_comp p.fst'.snd'
  let u := binary_min_unary' len ((computable_exactRawFirstWidth C valid t).comp p.fst'.fst')
  let v := binary_min_unary' len ((computable_exactRawSecondWidth C valid t).comp p.fst'.fst')
  exact (p.fst'.fst'.fst'.prod p.fst'.snd').prod (u.prod v)

def paddedDecryptLevelColumns (C : Configuration) (t : ℕ) (p : PaddedDecryptLevelInput) : ℕ :=
  min p.2.1.1.length (exactRawColumns C p.1.1 t)

theorem paddedDecryptLevelColumns_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptLevelColumns C t) PaddedDecryptLevelEncoding encUnary := by
  let p := id' (encIn := PaddedDecryptLevelEncoding)
  exact binary_min_unary' (length_bits_comp p.snd'.fst'.fst')
    ((computable_exactRawColumns C valid t).comp p.fst'.fst')

def paddedDecryptLevelCiphertext (C : Configuration) (t : ℕ) (p : PaddedDecryptLevelInput) :
    PaddedDecryptCiphertextInput :=
  let quad := paddedDecryptQuadKey C t p
  let group := paddedDecryptLevelGroup C quad.1
  let easy := paddedDecryptEasy (quad.2.2, (rawLevelAt p.1.1.2 t).2.2.1)
  ((group, quad.2), (easy, p.2.1.2), p.2.2)

theorem paddedDecryptLevelCiphertext_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptLevelCiphertext C t) PaddedDecryptLevelEncoding
      PaddedDecryptCiphertextEncoding := by
  let p := id' (encIn := PaddedDecryptLevelEncoding)
  let quad := paddedDecryptQuadKey_polyTime C valid t
  let group := (paddedDecryptLevelGroup_polyTime C valid).comp quad.fst'
  let level := (computable_rawLevelAt t).comp p.fst'.fst'.snd'
  let easy := paddedDecryptEasy_polyTime.comp (quad.snd'.snd'.prod level.snd'.snd'.fst')
  exact (group.prod quad.snd').prod ((easy.prod p.snd'.fst'.snd').prod p.snd'.snd')

abbrev PaddedDecryptCoefficientMatrix := List (List ℤ)
abbrev PaddedDecryptCoefficientEncoding := encList (encList encIntBin)
abbrev PaddedDecryptLevelWithCoefficients := PaddedDecryptLevelInput × List PaddedDecryptCoefficientMatrix
abbrev PaddedDecryptLevelWithCoefficientsEncoding :=
  encProd PaddedDecryptLevelEncoding (encList PaddedDecryptCoefficientEncoding)

def paddedDecryptColumnInput (C : Configuration) (t : ℕ)
    (p : PaddedDecryptLevelWithCoefficients × ℕ) : PaddedDecryptQuadInput :=
  let quad := paddedDecryptQuadKey C t p.1.1
  let ct := paddedDecryptLevelCiphertext C t p.1.1
  let vectors := paddedDecryptCiphertextVectors C.pairing ct
  let key := paddedDecryptSecretColumn C.pairing ((ct.1.1.1, p.2), p.1.1.2.1.1)
  (ct.1.1, quad.2,
    [vectors.1, vectors.2.1, vectors.2.2.1, key, vectors.2.2.2,
      paddedDecryptPublicA1Two C quad, paddedDecryptPublicA2 C quad],
    p.1.2.getD p.2 [])

theorem paddedDecryptColumnInput_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptColumnInput C t)
      (encProd PaddedDecryptLevelWithCoefficientsEncoding encUnary) PaddedDecryptQuadInputEncoding := by
  let p := id' (encIn := encProd PaddedDecryptLevelWithCoefficientsEncoding encUnary)
  let quad := (paddedDecryptQuadKey_polyTime C valid t).comp p.fst'.fst'
  let ct := (paddedDecryptLevelCiphertext_polyTime C valid t).comp p.fst'.fst'
  let values := (paddedDecryptCiphertextVectors_polyTime valid.2.1).comp ct
  let key := (paddedDecryptSecretColumn_polyTime valid.2.1).comp
    ((ct.fst'.fst'.fst'.prod p.snd').prod p.fst'.fst'.snd'.fst'.fst')
  let a1 := (paddedDecryptPublicA1Two_polyTime C valid).comp quad
  let a2 := (paddedDecryptPublicA2_polyTime C valid).comp quad
  let all := cons' values.fst' (cons' values.snd'.fst' (cons' values.snd'.snd'.fst'
    (cons' key (cons' values.snd'.snd'.snd' (cons' a1 (cons' a2 (const [])))))))
  let coeff := listGetDWithInput p.fst'.snd' p.snd' []
  exact ct.fst'.fst'.prod (quad.snd'.prod (all.prod coeff))

def paddedDecryptLevelOutputs (C : Configuration) (t : ℕ) (p : PaddedDecryptLevelWithCoefficients) :
    Option (List (List Bool)) :=
  if paddedDecryptCiphertextReady (paddedDecryptLevelCiphertext C t p.1) then
    some ((List.range (paddedDecryptLevelColumns C t p.1)).map fun col =>
      paddedDecryptQuad C.pairing (paddedDecryptColumnInput C t (p, col)))
  else none

theorem paddedDecryptLevelOutputs_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptLevelOutputs C t) PaddedDecryptLevelWithCoefficientsEncoding
      (encSilentOption (encList encBits)) := by
  let p := id' (encIn := PaddedDecryptLevelWithCoefficientsEncoding)
  let ready := paddedDecryptCiphertextReady_polyTime.comp
    ((paddedDecryptLevelCiphertext_polyTime C valid t).comp p.fst')
  let count := (paddedDecryptLevelColumns_polyTime C valid t).comp p.fst'
  let each := (paddedDecryptQuad_polyTime valid.2.1).comp (paddedDecryptColumnInput_polyTime C valid t)
  let words := mapWithInput (f := fun p col => paddedDecryptQuad C.pairing (paddedDecryptColumnInput C t (p, col)))
    (range.comp count) each
  exact ready.ite ((optionSome (encList encBits)).comp words) (const none)

def paddedDecryptTypedLevelInput {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (t : Fin C.levels) (ct : List Bool)
    (recovered : FunctionalKey.Recovered (C := C) (I := I)) : PaddedDecryptLevelInput :=
  ((((I.security, I.messageWidth, I.functionCap), key.publicKey.instructions.raw),
      List.ofFn (key.publicKey.levels t)),
    (List.ofFn (key.keys t), ct), recovered.map rawRecoveredColumn)

theorem paddedDecryptQuadKey_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (t : Fin C.levels) (ct : List Bool) (recovered : FunctionalKey.Recovered (C := C) (I := I)) :
    paddedDecryptQuadKey C t.val (paddedDecryptTypedLevelInput key t ct recovered) =
      (((I.security, I.messageWidth, I.functionCap), List.ofFn (key.publicKey.levels t)),
        key.publicKey.instructions.firstWidth (C := C) (I := I) t,
        key.publicKey.instructions.secondWidth (C := C) (I := I) t) := by
  unfold paddedDecryptQuadKey paddedDecryptTypedLevelInput
  simp only [exactRawFirstWidth_eq_native, exactRawSecondWidth_eq_native, List.length_ofFn]
  rw [Nat.min_eq_right (dimensions_le_quadPublicKeyLength _ _ _ _).1,
      Nat.min_eq_right (dimensions_le_quadPublicKeyLength _ _ _ _).2]

theorem paddedDecryptLevelColumns_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (t : Fin C.levels) (ct : List Bool) (recovered : FunctionalKey.Recovered (C := C) (I := I)) :
    paddedDecryptLevelColumns C t.val (paddedDecryptTypedLevelInput key t ct recovered) =
      key.publicKey.instructions.columns (C := C) (I := I) t := by
  unfold paddedDecryptLevelColumns paddedDecryptTypedLevelInput
  simp only [exactRawColumns_eq_native, List.length_ofFn]
  exact Nat.min_eq_right (rows_le_groupMatrixLength C.pairing .two (by decide : 0 < 3))

theorem paddedDecryptLevelCiphertext_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (t : Fin C.levels) (ct : List Bool) (recovered : FunctionalKey.Recovered (C := C) (I := I)) :
    let G := (key.publicKey.quad t).group
    let omissions := key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    paddedDecryptLevelCiphertext C t.val (paddedDecryptTypedLevelInput key t ct recovered) =
      paddedDecryptCtInput (u := key.publicKey.instructions.firstWidth (C := C) (I := I) t) G omissions ct recovered := by
  intro G omissions
  unfold paddedDecryptLevelCiphertext
  rw [paddedDecryptQuadKey_eq]
  have raw := rawLevelAt_eq key.publicKey.instructions t
  change rawLevelAt key.publicKey.instructions.raw t.val = _ at raw
  simp only [paddedDecryptTypedLevelInput, raw]
  rw [paddedDecryptLevelGroup_eq, paddedDecryptEasy_eq key.publicKey.instructions t]
  rfl

section Typed

variable {C : Configuration} {I : Instance} {o : ℕ}

def paddedDecryptLevelCoeff (key : FunctionalKey C I o) (P : PublicPlan C I)
    (data : PublicPlan.SharingData (C := C) (I := I))
    (t : Fin C.levels) (col : ℕ) :
    QuadForm ℤ (key.publicKey.instructions.firstWidth (C := C) (I := I) t)
      (key.publicKey.instructions.secondWidth (C := C) (I := I) t) :=
  if h : col < P.columns t then
    let f := P.coefficient (C.rows I key.publicKey.wirings) data t ⟨col, h⟩
    fun (i, j) => selectorExtendCoefficient (fun a b => f (a, b)) i j
  else 0

def paddedDecryptTypedCoefficientTable (key : FunctionalKey C I o) (P : PublicPlan C I)
    (data : PublicPlan.SharingData (C := C) (I := I)) (t : Fin C.levels) :
    List PaddedDecryptCoefficientMatrix :=
  List.ofFn (fun col : Fin (key.publicKey.instructions.columns (C := C) (I := I) t) =>
    List.ofFn fun i => List.ofFn fun j => paddedDecryptLevelCoeff key P data t col.val (i, j))

theorem paddedDecryptColumnInput_eq (key : FunctionalKey C I o) (t : Fin C.levels)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I)) (ct : List Bool)
    (recovered : FunctionalKey.Recovered (C := C) (I := I))
    (col : Fin (key.publicKey.instructions.columns (C := C) (I := I) t)) :
    let K := key.publicKey.quad t
    let omissions := key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    paddedDecryptColumnInput C t.val
      ((paddedDecryptTypedLevelInput key t ct recovered, paddedDecryptTypedCoefficientTable key P data t), col.val) =
      paddedDecryptQuadInput K (paddedDecryptLevelCoeff key P data t col.val) (readGroupMatrix (key.keys t) col)
        (paddedDecryptCompleted K.group omissions ct recovered) := by
  intro K omissions
  unfold paddedDecryptColumnInput
  dsimp only
  rw [paddedDecryptQuadKey_eq, paddedDecryptLevelCiphertext_eq, paddedDecryptCiphertextVectors_eq]
  have hA1 := paddedDecryptPublicA1Two_eq C
    (((I.security, I.messageWidth, I.functionCap), List.ofFn (key.publicKey.levels t)),
      key.publicKey.instructions.firstWidth (C := C) (I := I) t,
      key.publicKey.instructions.secondWidth (C := C) (I := I) t)
  have hA2 := paddedDecryptPublicA2_eq C
    (((I.security, I.messageWidth, I.functionCap), List.ofFn (key.publicKey.levels t)),
      key.publicKey.instructions.firstWidth (C := C) (I := I) t,
      key.publicKey.instructions.secondWidth (C := C) (I := I) t)
  rw [quadKeyFromWord_eq] at hA1 hA2
  rw [hA1, hA2]
  simp only [paddedDecryptCtInput, EncodedGroup.paddedDecryptGroup, paddedDecryptTypedLevelInput,
    paddedDecryptSecretColumn_eq, paddedDecryptTypedCoefficientTable, selector_getD_ofFn, col.isLt, dite_true]
  rfl

theorem paddedDecryptLevelOutputs_eq (key : FunctionalKey C I o) (t : Fin C.levels)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I)) (ct : List Bool)
    (recovered : FunctionalKey.Recovered (C := C) (I := I)) :
    let omissions := key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    paddedDecryptLevelOutputs C t.val (paddedDecryptTypedLevelInput key t ct recovered,
      paddedDecryptTypedCoefficientTable key P data t) =
      (key.levelOutputs P data t (partialQuadFromWord C.pairing (C.groupIndex I)
        (key.publicKey.instructions.firstWidth (C := C) (I := I) t) omissions ct) recovered).map
        (fun words => words.toList.map List.ofFn) := by
  intro omissions
  unfold paddedDecryptLevelOutputs FunctionalKey.levelOutputs
  dsimp only
  rw [paddedDecryptLevelCiphertext_eq, paddedDecryptLevelColumns_eq, paddedDecryptCiphertextReady_eq]
  by_cases ready : omissions.toList.all
      (fun j => ((recovered.find? fun x => x.1 == j.val).map Prod.snd).isSome) = true
  · simp only [omissions, ready, guard, ite_true, bind, Option.bind_some, Option.map_some,
      pure, Option.some.injEq]
    rw [← selector_finValues, List.map_map, List.map_map]
    apply List.map_congr_left
    intro col _
    simp only [Function.comp_def, paddedDecryptColumnInput_eq, paddedDecryptQuad_eq]
    rfl
  · simp only [omissions, ready, guard, Bool.false_eq_true, ite_false, bind]
    rfl

end Typed

end Obfuscation.FE1

end
