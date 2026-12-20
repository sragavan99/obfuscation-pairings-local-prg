module

public import Obfuscation.Lib.FE1.PaddedEncryptQuadratic
public import Obfuscation.Lib.FE1.PaddedNativeParserPublicKey
public import Obfuscation.Lib.FE1.PaddedParserDimensions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: cslib-frontier's bounded binary-to-unary conversion and
polynomial-time map and product composition.
Checks that using the actual parsed key word length to bound quadratic
dimensions preserves every successfully parsed key.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedEncryptInput := Shape × RawPublicKey × List Bool × List Bool

abbrev paddedEncryptInputEncoding : PaddedEncryptInput ↪ List Bool :=
  encProd shapeEncoding (encProd rawPublicKeyEncoding (encProd encBits encBits))

abbrev paddedCipherInstance (p : PaddedEncryptInput) := instanceOfShape p.1
abbrev paddedCipherWirings (p : PaddedEncryptInput) := p.2.1.1
abbrev paddedCipherInstructions (p : PaddedEncryptInput) : InstructionInput := (p.1, p.2.1.2.1)
abbrev paddedCipherMessage (p : PaddedEncryptInput) := p.2.2.1
abbrev paddedCipherTape (p : PaddedEncryptInput) := p.2.2.2

def paddedCipherInputOf (C : Configuration) (I : Instance) (pk : PublicKey C I)
    (x : def_bits I.messageWidth) (tape : List Bool) : PaddedEncryptInput :=
  ((I.security, I.messageWidth, I.functionCap), rawPublicKey pk, List.ofFn x, tape)

abbrev paddedCipherLevel (p : PaddedEncryptInput) (t : ℕ) := rawLevelAt p.2.1.2.1 t

def paddedCipherQuad (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) : PaddedQuadInput :=
  let word := p.2.1.2.2.getD t []
  let u := min word.length (exactRawFirstWidth C (paddedCipherInstructions p) t)
  let v := min word.length (exactRawSecondWidth C (paddedCipherInstructions p) t)
  (((p.1, word), u, v), (paddedCipherLevel p t).1, paddedCipherTape p)

theorem computable_paddedCipherQuad (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => paddedCipherQuad C p t)
      paddedEncryptInputEncoding paddedQuadEncoding := by
  let input := id' (encIn := paddedEncryptInputEncoding)
  have hIns := input.fst'.prod input.snd'.fst'.snd'.fst'
  have hWord := listGetDWithInput input.snd'.fst'.snd'.snd' (const t) []
  have hBound := length_bits.comp hWord
  have hU := binary_min_unary' hBound ((computable_exactRawFirstWidth C valid t).comp hIns)
  have hV := binary_min_unary' hBound ((computable_exactRawSecondWidth C valid t).comp hIns)
  have hRow := ((computable_rawLevelAt t).comp hIns.snd').fst'
  exact ((input.fst'.prod hWord).prod (hU.prod hV)).prod (hRow.prod input.snd'.snd'.snd')

theorem paddedCipherQuad_eq (C : Configuration) (I : Instance) (pk : PublicKey C I)
    (x : def_bits I.messageWidth) (tape : List Bool) (t : Fin C.levels) :
    paddedCipherQuad C (paddedCipherInputOf C I pk x tape) t.val =
      ((((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)),
        pk.instructions.firstWidth (C := C) (I := I) t, pk.instructions.secondWidth (C := C) (I := I) t),
        (pk.instructions.levels t).rowStart, tape) := by
  unfold paddedCipherQuad paddedCipherInputOf rawPublicKey
  have word : (List.ofFn fun t => List.ofFn (pk.levels t)).getD t.val [] = List.ofFn (pk.levels t) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left t.isLt, Option.getD_some]
  simp only [paddedCipherInstructions, paddedCipherLevel, paddedCipherTape, word, rawLevelAt_eq,
    LevelInstructions.raw, exactRawFirstWidth_eq_native, exactRawSecondWidth_eq_native]
  have fit := dimensions_le_quadPublicKeyLength C.pairing (C.groupIndex I)
    (pk.instructions.firstWidth (C := C) (I := I) t) (pk.instructions.secondWidth (C := C) (I := I) t)
  rw [Nat.min_eq_right (by simpa only [List.length_ofFn] using fit.1),
    Nat.min_eq_right (by simpa only [List.length_ofFn] using fit.2)]

/-- The level input's group agrees even on an arbitrary successfully parsed key. -/
theorem paddedCipherQuad_group (C : Configuration) (I : Instance) (pk : PublicKey C I)
    (x : def_bits I.messageWidth) (tape : List Bool) (t : Fin C.levels) :
    paddedQuadGroup C (paddedCipherQuad C (paddedCipherInputOf C I pk x tape) t.val) = (pk.quad t).group := by
  cases I
  have word := congrArg (fun q : PaddedQuadInput => q.1.1.2) (paddedCipherQuad_eq C _ pk x tape t)
  change groupFromLevelWord C ((_, _, _),
    (paddedCipherQuad C (paddedCipherInputOf C _ pk x tape) t.val).1.1.2) = _
  rw [word]
  exact congrArg QuadEncodedPublicKey.group (quadKeyFromWord_eq pk t)

theorem paddedCipherInput_level (C : Configuration) (I : Instance) (pk : PublicKey C I)
    (x : def_bits I.messageWidth) (tape : List Bool) (t : Fin C.levels) :
    paddedCipherLevel (paddedCipherInputOf C I pk x tape) t.val = (pk.instructions.levels t).raw :=
  rawLevelAt_eq pk.instructions t

theorem computable_paddedCipherLevel (t : ℕ) :
    ComputableInPolyTime (fun p => paddedCipherLevel p t) paddedEncryptInputEncoding rawLevelEncoding :=
  (computable_rawLevelAt t).comp (id' (encIn := paddedEncryptInputEncoding)).snd'.fst'.snd'.fst'

/-- Store the normalized quadratic inputs in level order for pointer lookups. -/
def paddedCipherQuads (C : Configuration) (p : PaddedEncryptInput) : List PaddedQuadInput :=
  List.ofFn fun t : Fin C.levels => paddedCipherQuad C p t.val

def paddedCipherQuadAt (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) : PaddedQuadInput :=
  (paddedCipherQuads C p).getD t ((((0, 0, 0), []), 0, 0), 0, [])

theorem paddedCipherQuadAt_eq (C : Configuration) (p : PaddedEncryptInput) (t : Fin C.levels) :
    paddedCipherQuadAt C p t.val = paddedCipherQuad C p t.val := by
  simp only [paddedCipherQuadAt, paddedCipherQuads, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dite_eq_left t.isLt, Option.getD_some]

theorem computable_paddedCipherQuadAt (C : Configuration) (valid : C.Valid)
    {α : Type} {enc : α ↪ List Bool} {p : α → PaddedEncryptInput} {t : α → ℕ}
    (hp : ComputableInPolyTime p enc paddedEncryptInputEncoding)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => paddedCipherQuadAt C (p a) (t a)) enc paddedQuadEncoding := by
  have quads : ComputableInPolyTime (paddedCipherQuads C) paddedEncryptInputEncoding (encList paddedQuadEncoding) := by
    refine (mapConst (List.finRange C.levels) (fun t _ => computable_paddedCipherQuad C valid t.val)).of_enc_eq ?_
    intro p
    simp only [paddedCipherQuads, List.finRange, List.map_ofFn]
    rfl
  exact listGetDWithInput (quads.comp hp) ht ((((0, 0, 0), []), 0, 0), 0, [])

end Obfuscation.FE1.PublicWorkNetwork

end
