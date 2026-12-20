module

public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Checks the native encoding of live raw instruction records, using the
same list counts, fields and seed-sign bits as the scheme codec.
Outside Lean: cslib-frontier's delimit, unary-to-binary conversion,
`ComputableInPolyTime.flatMapToBitsWithInput`, bit concatenation,
and Lean's list map and append laws.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime

def terminalRawPointerWord (p : RawPointer) : List Bool :=
  listWord natWord p.1 ++ if p.1.getD 0 0 = 0 then [p.2] else []

def terminalRawProductWord (p : RawProduct) : List Bool :=
  p.1 :: listWord terminalRawPointerWord p.2

def terminalRawSecondWord : Option RawProduct → List Bool
  | none => [false]
  | some p => true :: terminalRawProductWord p

def terminalRawSelectorWord (p : RawSelector) : List Bool :=
  listWord natWord p.1 ++ listWord natWord p.2

def terminalRawLevelWord (L : RawLevel) : List Bool :=
  natWord L.1 ++ listWord terminalRawProductWord L.2.1 ++
    listWord terminalRawSecondWord L.2.2.1 ++ listWord terminalRawSelectorWord L.2.2.2

def terminalRawInstructionWord (R : RawInstructions) : List Bool :=
  natWord R.1 ++ listWord terminalRawLevelWord R.2

private theorem pointerWord_eq (p : BitPointer) : terminalRawPointerWord p.raw = p.word := by
  cases p <;> simp [terminalRawPointerWord, BitPointer.raw, BitPointer.word]

private theorem productWord_eq (p : BitProduct) : terminalRawProductWord p.raw = p.word := by
  simp only [terminalRawProductWord, BitProduct.raw, BitProduct.word, listWord,
    List.length_map, List.flatMap_map, pointerWord_eq]

private theorem secondWord_eq (p : Option BitProduct) :
    terminalRawSecondWord (p.map BitProduct.raw) = secondInstructionWord p := by
  cases p
  · rfl
  · simp only [Option.map_some, terminalRawSecondWord, secondInstructionWord, productWord_eq]

private theorem levelWord_eq (L : LevelInstructions) : terminalRawLevelWord L.raw = L.word := by
  simp only [terminalRawLevelWord, LevelInstructions.raw, LevelInstructions.word, listWord,
    List.length_map, List.flatMap_map, productWord_eq, secondWord_eq]
  rfl

theorem terminalRawInstructionWord_eq {k : ℕ} (L : InstructionList k) :
    terminalRawInstructionWord L.raw = L.word := by
  simp only [terminalRawInstructionWord, InstructionList.raw, InstructionList.word, listWord,
    List.length_map, List.flatMap_map, levelWord_eq]

private theorem natWord_binary_polyTime : ComputableInPolyTime natWord encNat encBits := by
  unfold natWord
  have code : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits :=
    id'.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.delimit.comp code

private theorem listWord_polyTime {A : Type} {enc : A ↪ List Bool} {f : A → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (listWord f) (encList enc) encBits := by
  have count := (natWord_binary_polyTime.comp unary_to_binary).comp (length_list enc)
  have items := flatMapToBitsWithInput (f := fun _ a => f a) (id' (encIn := encList enc)) (hf.comp (snd (encList enc) enc))
  exact count.bitsAppend items

private theorem boolWord_polyTime :
    ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
  (ComputableInPolyTime.ite (id' (encIn := encBool)) (const [true]) (const [false])).of_enc_eq (fun b => by cases b <;> rfl)

private theorem pointerWord_polyTime :
    ComputableInPolyTime terminalRawPointerWord rawPointerEncoding encBits := by
  let first := fst (encList encNat) encBool
  let bit := snd (encList encNat) encBool
  let head := listGetDWithInput first (const 0) 0
  have test : ComputableInPolyTime (fun p : RawPointer => decide (p.1.getD 0 0 = 0))
      rawPointerEncoding encBool := by
    exact (binary_le' head (const 0)).of_enc_eq (fun _ => by simp)
  exact ((listWord_polyTime natWord_binary_polyTime).comp first).bitsAppend
    (ite_decide test (boolWord_polyTime.comp bit) (const []))

private theorem productWord_polyTime :
    ComputableInPolyTime terminalRawProductWord rawProductEncoding encBits :=
  (boolWord_polyTime.comp (fst encBool (encList rawPointerEncoding))).bitsAppend
    ((listWord_polyTime pointerWord_polyTime).comp (snd encBool (encList rawPointerEncoding)))

private theorem secondWord_polyTime :
    ComputableInPolyTime terminalRawSecondWord (encSilentOption rawProductEncoding) encBits := by
  have present : ComputableInPolyTime (fun p : RawProduct => true :: terminalRawProductWord p) rawProductEncoding encBits :=
    (const [true]).bitsAppend productWord_polyTime
  refine (optionElimWithInput (body := fun _ p => true :: terminalRawProductWord p) (id' (encIn := encSilentOption rawProductEncoding)) (const [false])
    (present.comp (snd (encSilentOption rawProductEncoding) rawProductEncoding))).of_enc_eq ?_
  intro p
  cases p <;> rfl

private theorem selectorWord_polyTime :
    ComputableInPolyTime terminalRawSelectorWord rawSelectorEncoding encBits :=
  ((listWord_polyTime natWord_binary_polyTime).comp (fst (encList encNat) (encList encNat))).bitsAppend
    ((listWord_polyTime natWord_binary_polyTime).comp (snd (encList encNat) (encList encNat)))

private theorem levelWord_polyTime :
    ComputableInPolyTime terminalRawLevelWord rawLevelEncoding encBits := by
  unfold rawLevelEncoding
  have row := fst encNat (encProd (encList rawProductEncoding)
    (encProd (encList (encSilentOption rawProductEncoding)) (encList rawSelectorEncoding)))
  have tail := snd encNat (encProd (encList rawProductEncoding)
    (encProd (encList (encSilentOption rawProductEncoding)) (encList rawSelectorEncoding)))
  exact (((natWord_binary_polyTime.comp row).bitsAppend ((listWord_polyTime productWord_polyTime).comp tail.fst')).bitsAppend
    ((listWord_polyTime secondWord_polyTime).comp tail.snd'.fst')).bitsAppend
    ((listWord_polyTime selectorWord_polyTime).comp tail.snd'.snd')

theorem terminalRawInstructionWord_polyTime :
    ComputableInPolyTime terminalRawInstructionWord rawInstructionsEncoding encBits :=
  (natWord_binary_polyTime.comp (fst encNat (encList rawLevelEncoding))).bitsAppend
    ((listWord_polyTime levelWord_polyTime).comp (snd encNat (encList rawLevelEncoding)))

end Obfuscation.FE1.PublicWorkNetwork

end
