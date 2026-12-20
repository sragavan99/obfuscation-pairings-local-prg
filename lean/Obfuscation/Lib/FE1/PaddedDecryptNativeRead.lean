module

public import Obfuscation.Lib.FE1.PaddedDecryptDescent

/-!
Outside Lean: Lean's `Option.map` and `Fin.cases` laws.
Checks that the packed ciphertext reader and native ciphertext reader use
identical field boundaries and interpret the same words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open WordParser PublicWorkNetwork ExpGarbling

private theorem readFields_map {n : ℕ} {A B : Fin n → Type}
    (f : (i : Fin n) → A i → B i) (read : (i : Fin n) → WordParser (A i)) (word : List Bool) :
    readFields n (fun i => mapParsed (f i) (read i)) word =
      mapParsed (fun fields i => f i (fields i)) (readFields n read) word := by
  induction n generalizing word with
  | zero =>
    unfold readFields mapParsed
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    unfold readFields
    cases first : read 0 word with
    | none => simp only [mapParsed, first, Option.map_none, bind, Option.bind_none]
    | some a =>
      rcases a with ⟨x, rest⟩
      simp only [mapParsed, first, Option.map_some, bind, Option.bind_some]
      rw [ih (fun i => f i.succ) (fun i => read i.succ) rest]
      cases tail : readFields n (fun i => read i.succ) rest with
      | none => simp only [mapParsed, tail, Option.map_none, Option.bind_none]
      | some a =>
        rcases a with ⟨xs, suffix⟩
        simp only [mapParsed, tail, Option.map_some, Option.bind_some, pure,
          Option.some.injEq, Prod.mk.injEq, and_true]
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev PackedDecryptCiphertext (key : FunctionalKey C I o) :=
  MatrixBWord C I × PaddedDecryptTypedCiphertextFields key

def readPackedDecryptCiphertext (key : FunctionalKey C I o) : WordParser (PackedDecryptCiphertext key) :=
  fun word => do
    let (powerB, tail) ← readFixed _ word
    let (fields, rest) ← readFields C.levels (fun t => readFixed
      (PartialQuadWords.wordWidth C.pairing (C.groupIndex I)
        (key.publicKey.instructions.firstWidth (C := C) (I := I) t)
        (key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t))) tail
    pure ((powerB, fields), rest)

theorem readRawCiphertextPrefix_eq_packed (key : FunctionalKey C I o) (word : List Bool) :
    readRawCiphertextPrefix C (((I.security, I.messageWidth, I.functionCap), key.publicKey.instructions.raw), word) =
      mapParsed (fun p : PackedDecryptCiphertext key => (List.ofFn p.1, List.ofFn fun t => List.ofFn (p.2 t)))
        (readPackedDecryptCiphertext key) word := by
  rw [readRawCiphertextPrefix_eq]
  unfold readPackedDecryptCiphertext mapParsed
  dsimp only
  cases head : readFixed (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) word with
  | none => rfl
  | some a =>
    rcases a with ⟨powerB, tail⟩
    simp only [bind, Option.bind_some]
    cases readFields C.levels (fun t => readFixed
      (PartialQuadWords.wordWidth C.pairing (C.groupIndex I)
        (key.publicKey.instructions.firstWidth (C := C) (I := I) t)
        (key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t))) tail <;> rfl

theorem readCiphertext_eq_packed (key : FunctionalKey C I o) (word : List Bool) :
    Ciphertext.read C I key.publicKey.instructions word =
      mapParsed (fun p : PackedDecryptCiphertext key => paddedDecryptTypedCiphertext key p.1 p.2)
        (readPackedDecryptCiphertext key) word := by
  unfold Ciphertext.read readPackedDecryptCiphertext mapParsed
  dsimp only
  cases head : readFixed (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) word with
  | none => rfl
  | some a =>
    rcases a with ⟨powerB, tail⟩
    simp only [bind, Option.bind_some]
    let ins := key.publicKey.instructions
    let u := ins.firstWidth (C := C) (I := I)
    let omitted := ins.omitted (F := C.pairing) (κ := C.groupIndex I)
    let read := fun t => readFixed (PartialQuadWords.wordWidth C.pairing (C.groupIndex I) (u t) (omitted t))
    let toPartial := fun t (field : def_bits (PartialQuadWords.wordWidth C.pairing (C.groupIndex I) (u t) (omitted t))) =>
      partialQuadFromWord C.pairing (C.groupIndex I) (u t) (omitted t) (List.ofFn field)
    have point : (fun t => PartialQuadWords.read C.pairing (C.groupIndex I) (u t) (omitted t)) =
        (fun t => mapParsed (toPartial t) (read t)) := by
      funext t w
      exact partialQuadWords_read_eq C.pairing (C.groupIndex I) (u t) (omitted t) w
    change (readFields C.levels (fun t => PartialQuadWords.read C.pairing (C.groupIndex I) (u t) (omitted t)) tail).bind _ =
      ((readFields C.levels read tail).bind _).map _
    rw [point, readFields_map]
    cases h : readFields C.levels read tail <;> simp only [mapParsed, h, Option.map_none, Option.map_some,
      Option.bind_none, Option.bind_some, pure, paddedDecryptTypedCiphertext, toPartial, u, omitted, ins]

end Obfuscation.FE1

end
