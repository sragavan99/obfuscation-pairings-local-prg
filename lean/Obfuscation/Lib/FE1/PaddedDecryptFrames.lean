module

public import Obfuscation.Lib.FE1.PublicWorkParser
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
Outside Lean: cslib-frontier's `Decoder.list`, `Decoder.bits`, `Decoder.decode_enc`
and the canonical list encoding; cslib's `undelimit_delimit_append` and
`dropDelimited_delimit_append`.
Checks that the native framed-list reader has a polynomial-time exact
implementation, including missing delimiters and noncanonical items.
-/

@[expose] public section

namespace Obfuscation.FE1.WordParser

open Cslib.Encoding (delimit undelimit dropDelimited delimit_cons length_delimit
  undelimit_delimit_append dropDelimited_delimit_append undelimit_true_cons_cons
  dropDelimited_true_cons_cons)
open Turing.MultiTapeTM

private theorem readFrame_prefix (word rest : List Bool) :
    readFrame (delimit word ++ rest) = some (word, rest) := by
  have mark : ∀ w : List Bool, (delimit w ++ rest)[2 * w.length]? = some false := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [delimit_cons, List.cons_append, List.cons_append, List.length_cons,
        show 2 * (w.length + 1) = 2 * w.length + 1 + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih
  simp only [readFrame, undelimit_delimit_append, dropDelimited_delimit_append, mark, ite_true]

private theorem readFrame_parts_aux : ∀ {word : List Bool},
    word[2 * (undelimit word).length]? = some false → word = delimit (undelimit word) ++ dropDelimited word
  | [], h => by cases h
  | false :: rest, _ => rfl
  | [true], h => by cases h
  | true :: bit :: rest, h => by
    simp only [undelimit_true_cons_cons, List.length_cons,
      show 2 * ((undelimit rest).length + 1) = 2 * (undelimit rest).length + 1 + 1 by omega,
      List.getElem?_cons_succ] at h
    simp only [undelimit_true_cons_cons, delimit_cons, dropDelimited_true_cons_cons, List.cons_append]
    exact congrArg (fun rest => true :: bit :: rest) (readFrame_parts_aux h)

/-- A successful frame consumes its original canonical prefix. -/
theorem readFrame_parts {word field rest : List Bool} (h : readFrame word = some (field, rest)) :
    word = delimit field ++ rest := by
  unfold readFrame at h
  dsimp only at h
  split at h
  · rename_i marker
    cases h
    exact readFrame_parts_aux marker
  · cases h

private theorem decodeCanonical_iff_eq {α : Type} {enc : α ↪ List Bool} (d : Decoder enc)
    (word : List Bool) (x : α) : decodeCanonical d word = some x ↔ word = enc x := by
  constructor
  · unfold decodeCanonical
    by_cases h : enc (d.decode word) = word
    · intro eq
      simp only [guard, h, ite_true, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at eq
      exact h.symm.trans (congrArg enc eq)
    · simp [guard, h]
  · rintro rfl
    simp [decodeCanonical, Decoder.decode_enc, guard]

private theorem framedItems_canonical {α : Type} {enc : α ↪ List Bool} (d : Decoder enc)
    (fuel : ℕ) (word : List Bool) (acc : List α) {out : List α}
    (h : readFramedList.readItems (decodeCanonical d) fuel word acc = some out) :
    ∃ items, out = acc.reverse ++ items ∧ word = encList enc items := by
  induction fuel generalizing word acc with
  | zero =>
    cases word with
    | nil => exact ⟨[], by simpa [readFramedList.readItems] using h.symm, rfl⟩
    | cons b tail => cases h
  | succ fuel ih =>
    cases word with
    | nil => exact ⟨[], by simpa [readFramedList.readItems] using h.symm, rfl⟩
    | cons b tail =>
      simp only [readFramedList.readItems] at h
      cases first : readFrame (b :: tail) with
      | none => simp [first, bind] at h
      | some fields =>
        rcases fields with ⟨field, rest⟩
        simp only [first, bind, Option.bind_some] at h
        cases item : decodeCanonical d field with
        | none => simp [item] at h
        | some x =>
          simp only [item, Option.bind_some] at h
          obtain ⟨items, output, remaining⟩ := ih rest (x :: acc) h
          refine ⟨x :: items, ?_, ?_⟩
          · simp only [output, List.reverse_cons, List.append_assoc, List.singleton_append]
          · rw [readFrame_parts first, (decodeCanonical_iff_eq d _ _).mp item, remaining]
            rfl

private theorem framedItems_read {α : Type} {enc : α ↪ List Bool} (d : Decoder enc)
    (items : List α) (fuel : ℕ) (acc : List α) (hFuel : items.length ≤ fuel) :
    readFramedList.readItems (decodeCanonical d) fuel (encList enc items) acc = some (acc.reverse ++ items) := by
  induction items generalizing fuel acc with
  | nil => cases fuel <;> simp [readFramedList.readItems]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hFuel
    | succ n =>
      have hFirst := readFrame_prefix (enc x) (encList enc xs)
      have hItem := (decodeCanonical_iff_eq d _ _).mpr (show enc x = enc x from rfl)
      have hNext := ih n (x :: acc) (by simpa using hFuel)
      have hWord : encList enc (x :: xs) ≠ [] := by
        change delimit (enc x) ++ encList enc xs ≠ []
        exact fun h => Cslib.Encoding.delimit_ne_nil _ (List.append_eq_nil_iff.mp h).1
      obtain ⟨b, tail, eq⟩ := List.exists_cons_of_ne_nil hWord
      change readFrame (encList enc (x :: xs)) = some (enc x, encList enc xs) at hFirst
      rw [eq]
      simp only [readFramedList.readItems]
      rw [← eq, hFirst]
      simpa only [bind, Option.bind_some, hItem, List.reverse_cons, List.append_assoc, List.singleton_append] using hNext

private theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (items : List α) :
    items.length ≤ (encList enc items).length := by
  induction items with
  | nil => rfl
  | cons a items ih =>
    change items.length + 1 ≤ (delimit (enc a) ++ encList enc items).length
    simp only [List.length_append, length_delimit]
    omega

/-- The native reader is exactly canonical decoding of the list encoding. -/
theorem readFramedList_eq_decodeCanonical {α : Type} {enc : α ↪ List Bool} (d : Decoder enc)
    (word : List Bool) : readFramedList (decodeCanonical d) word = decodeCanonical (Decoder.list d) word := by
  apply Option.ext
  intro items
  constructor
  · intro h
    unfold readFramedList at h
    obtain ⟨actual, hOut, hw⟩ := framedItems_canonical d word.length word [] h
    have equal : items = actual := by simpa using hOut
    exact (decodeCanonical_iff_eq (Decoder.list d) _ _).mpr (hw.trans (congrArg (encList enc) equal.symm))
  · intro h
    have hw := (decodeCanonical_iff_eq (Decoder.list d) _ _).mp h
    subst word
    unfold readFramedList
    simpa only [List.reverse_nil, List.nil_append] using framedItems_read d items
      (encList enc items).length [] (length_le_encList enc items)

theorem computable_readFramedListCanonical {α : Type} {enc : α ↪ List Bool} (d : Decoder enc) :
    ComputableInPolyTime (readFramedList (decodeCanonical d)) encBits (encSilentOption (encList enc)) :=
  (computable_decodeCanonical (Decoder.list d)).of_enc_eq
    (fun word => congrArg _ (readFramedList_eq_decodeCanonical d word))

/-- Identity items have the raw bit-list encoding. -/
theorem computable_readFramedListBits :
    ComputableInPolyTime (readFramedList some) encBits (encSilentOption (encList encBits)) := by
  have item : decodeCanonical Decoder.bits = some := by
    funext word
    simp [decodeCanonical, Decoder.bits, guard]
  simpa only [item] using computable_readFramedListCanonical Decoder.bits

end Obfuscation.FE1.WordParser

end
