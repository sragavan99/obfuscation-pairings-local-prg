module

public import Obfuscation.Defs.FE1.SchemeWords

/-!
Outside Lean: `Cslib.Encoding` (`length_delimit`, `undelimit_delimit_append`, `dropDelimited_delimit_append`),
`Cslib.BitString` (`ofFn_ofList`, `ofList_ofFn`), decoder correctness
`Turing.MultiTapeTM.Decoder.decode_enc`, and Lean's list and finite-index recursion.
Checks the native key framing. The functional key reader retains the layout
decoder and checks the requested arity before passing it the routing word.
-/

@[expose] public section

namespace Obfuscation.FE1

open Cslib.Encoding
open Turing.MultiTapeTM (Decoder)

namespace WordParser

private theorem delimiter_index (word rest : List Bool) :
    (delimit word ++ rest)[2 * word.length]? = some false := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    rw [delimit_cons, List.cons_append, List.cons_append, List.length_cons, Nat.mul_succ]
    exact ih

private theorem readFrame_append (word rest : List Bool) :
    readFrame (delimit word ++ rest) = some (word, rest) := by
  simp only [readFrame, undelimit_delimit_append, delimiter_index, ite_true, dropDelimited_delimit_append]

private theorem readNat_append (n : ℕ) (rest : List Bool) :
    readNat (natWord n ++ rest) = some (n, rest) := by
  simp only [readNat, natWord, readFrame_append, bind, Option.bind_some,
    decodeCanonical, Decoder.decode_enc, guard, ite_true, Option.pure_def]

private theorem flatMap_length_lower {α : Type} (encode : α → List Bool)
    (positive : ∀ a, 0 < (encode a).length) (items : List α) :
    items.length ≤ (items.flatMap encode).length := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have h := positive item
    omega

private theorem readList_items_append {α : Type} (r : WordParser α)
    (encode : α → List Bool) (correct : ∀ a rest, r (encode a ++ rest) = some (a, rest))
    (items : List α) (acc : List α) (tail : List Bool) :
    readList.readItems r items.length (items.flatMap encode ++ tail) acc =
      some (acc.reverse ++ items, tail) := by
  induction items generalizing acc with
  | nil => simp [readList.readItems]
  | cons a rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
      readList.readItems, correct, bind, Option.bind_some, ih, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private theorem readList_append {α : Type} (r : WordParser α) (encode : α → List Bool)
    (correct : ∀ a rest, r (encode a ++ rest) = some (a, rest))
    (positive : ∀ a, 0 < (encode a).length) (items : List α) (tail : List Bool) :
    readList r (listWord encode items ++ tail) = some (items, tail) := by
  have h : items.length ≤ (items.flatMap encode ++ tail).length :=
    (flatMap_length_lower encode positive items).trans (by simp)
  simp only [readList, listWord, List.append_assoc, readNat_append, bind,
    Option.bind_some, h, guard, ite_true, readList_items_append r encode correct, List.reverse_nil,
    List.nil_append, Option.pure_def]

private theorem natWord_pos (n : ℕ) : 0 < (natWord n).length := by
  simp [natWord, length_delimit]

private theorem listWord_pos {α : Type} (encode : α → List Bool) (items : List α) :
    0 < (listWord encode items).length := by
  exact (natWord_pos items.length).trans_le (by simp [listWord])

private theorem readNatList_append (items : List ℕ) (rest : List Bool) :
    readList readNat (listWord natWord items ++ rest) = some (items, rest) :=
  readList_append readNat natWord readNat_append natWord_pos items rest

private theorem readFixed_append_word (word tail : List Bool) :
    readFixed word.length (word ++ tail) =
      some (Cslib.BitString.ofList word.length word, tail) := by
  simp [readFixed]

private theorem readFixed_append_ofFn {n : ℕ} (field : def_bits n) (tail : List Bool) :
    readFixed n (List.ofFn field ++ tail) = some (field, tail) := by
  have ht : (List.ofFn field ++ tail).take n = List.ofFn field := by
    simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn field) (l₂ := tail))
  have hd : (List.ofFn field ++ tail).drop n = tail := by
    simpa only [List.length_ofFn] using (List.drop_append_length (l₁ := List.ofFn field) (l₂ := tail))
  simp only [readFixed, ht, hd, List.length_ofFn, ite_true, Cslib.BitString.ofList_ofFn]

private theorem readFields_append_ofFn {n : ℕ} (widths : Fin n → ℕ)
    (fields : (i : Fin n) → def_bits (widths i)) (tail : List Bool) :
    readFields n (fun i => readFixed (widths i))
        ((List.finRange n).flatMap (fun i => List.ofFn (fields i)) ++ tail) =
      some (fields, tail) := by
  induction n with
  | zero =>
    simp only [readFields, List.finRange_zero, List.flatMap_nil, List.nil_append,
      Option.some.injEq, Prod.mk.injEq, and_true]
    funext i
    exact i.elim0
  | succ n ih =>
    have h : Fin.cases (fields 0) (fun i => fields i.succ) = fields := by
      funext i
      induction i using Fin.cases <;> rfl
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      List.append_assoc, readFields, readFixed_append_ofFn, bind, Option.bind_some, ih, h, Option.pure_def]

end WordParser

open WordParser

private theorem bitPointer_read_word (P : BitPointer) (tail : List Bool) :
    BitPointer.read (P.word ++ tail) = some (P, tail) := by
  cases P <;> simp [BitPointer.read, BitPointer.word, List.append_assoc, readNatList_append,
    readBit, bind, Option.bind_some, Option.pure_def]

private theorem bitPointer_word_pos (P : BitPointer) : 0 < P.word.length := by
  cases P <;> simp only [BitPointer.word, List.length_append]
  · exact (listWord_pos _ _).trans_le (Nat.le_add_right _ _)
  · exact listWord_pos _ _
  · exact listWord_pos _ _

private theorem bitProduct_read_word (P : BitProduct) (tail : List Bool) :
    BitProduct.read (P.word ++ tail) = some (P, tail) := by
  cases P
  simp only [BitProduct.read, BitProduct.word, List.cons_append, readBit, bind, Option.bind_some,
    readList_append _ _ bitPointer_read_word bitPointer_word_pos, Option.pure_def]

private theorem bitProduct_word_pos (P : BitProduct) : 0 < P.word.length := by
  simp [BitProduct.word]

private theorem secondInstruction_read_word (P : Option BitProduct) (tail : List Bool) :
    readSecondInstruction (secondInstructionWord P ++ tail) = some (P, tail) := by
  cases P <;> simp only [readSecondInstruction, secondInstructionWord, List.cons_append, List.nil_append,
    readBit, bind, Option.bind_some, bitProduct_read_word, ite_true, Bool.false_eq_true, ite_false, Option.pure_def]

private theorem secondInstruction_word_pos (P : Option BitProduct) :
    0 < (secondInstructionWord P).length := by
  cases P <;> simp [secondInstructionWord]

private theorem selectionInstructions_read_word (S : SelectionInstructions) (tail : List Bool) :
    SelectionInstructions.read (S.word ++ tail) = some (S, tail) := by
  cases S
  simp only [SelectionInstructions.read, SelectionInstructions.word, List.append_assoc,
    readNatList_append, bind, Option.bind_some, Option.pure_def, Array.toArray_toList]

private theorem selectionInstructions_word_pos (S : SelectionInstructions) : 0 < S.word.length := by
  simp only [SelectionInstructions.word, List.length_append]
  exact Nat.add_pos_left (listWord_pos _ _) _

private theorem levelInstructions_read_word (S : LevelInstructions) (tail : List Bool) :
    LevelInstructions.read (S.word ++ tail) = some (S, tail) := by
  cases S
  simp only [LevelInstructions.read, LevelInstructions.word, List.append_assoc, readNat_append, bind,
    Option.bind_some, readList_append _ _ bitProduct_read_word bitProduct_word_pos,
    readList_append _ _ secondInstruction_read_word secondInstruction_word_pos,
    readList_append _ _ selectionInstructions_read_word selectionInstructions_word_pos,
    Array.toArray_toList, Option.pure_def]

private theorem levelInstructions_word_pos (S : LevelInstructions) : 0 < S.word.length := by
  simp only [LevelInstructions.word, List.length_append]
  exact (natWord_pos _).trans_le (Nat.le_add_right _ _ |>.trans
    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))

private theorem instructionList_read_word {k : ℕ} (S : InstructionList k) (tail : List Bool) :
    InstructionList.read k (S.word ++ tail) = some (S, tail) := by
  cases S with
  | mk levels prefixWidth =>
    simp only [InstructionList.read, InstructionList.word, List.append_assoc, readNat_append, bind,
      Option.bind_some, readList_append _ _ levelInstructions_read_word levelInstructions_word_pos,
      List.length_ofFn, dite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
      InstructionList.mk.injEq, and_true]
    funext i
    rw [List.get_ofFn]
    rfl

/-- Native public-key serialization is read back with precisely the given trailing word. -/
theorem PublicKey.read_word {C : Configuration} {I : Instance}
    (pk : PublicKey C I) (tail : List Bool) :
    PublicKey.read C I (pk.word ++ tail) = some (pk, tail) := by
  cases pk
  simp only [PublicKey.read, PublicKey.word, List.append_assoc, readFixed_append_word,
    Cslib.BitString.ofFn_ofList, bind, Option.bind_some, guard, readFields_append_ofFn,
    instructionList_read_word, Option.pure_def, Function.comp_def, ite_true]

/-- On a serialized payload the arity reader passes the original routing word to the layout decoder. -/
theorem readKeyLayoutWord_keyLayoutWord {q N : ℕ} (o : ℕ)
    (layout : Routing.Layout q N (routedArity o)) :
    readKeyLayoutWord q N o (keyLayoutWord o layout) =
      readLayoutWord q N (routedArity o) (Routing.layoutWord layout) := by
  simp [readKeyLayoutWord, keyLayoutWord, WordParser.readNat_append, guard]

/-- The layout frame charges the arity word at the outer delimiter's bit rate. -/
theorem FunctionalKey.layoutFrame_length {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) :
    key.layoutFrame.length =
      (delimit (Routing.layoutWord key.layout)).length + 2 * (natWord o).length := by
  simp only [FunctionalKey.layoutFrame, keyLayoutWord, length_delimit, List.length_append, Nat.mul_add]
  omega

/-- The functional key round trip follows from the underlying routing layout decoder's round trip. -/
theorem FunctionalKey.read_word {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (tail : List Bool)
    (readLayout : readLayoutWord (C.gridLog I) I.messageWidth (routedArity o)
      (Routing.layoutWord key.layout) = some key.layout) :
    FunctionalKey.read C I o (key.word ++ tail) = some (key, tail) := by
  cases key
  simp only [FunctionalKey.read, FunctionalKey.word, FunctionalKey.layoutFrame, List.append_assoc,
    PublicKey.read_word, bind, Option.bind_some, readFrame_append, readKeyLayoutWord_keyLayoutWord,
    readLayout, readFields_append_ofFn, Option.pure_def]

end Obfuscation.FE1

end
