module

public import Obfuscation.Defs.FE1.WordParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's encoding length bounds, the natural-word
decoder, and polynomial-time option, iteration and list composition laws.
Checks polynomial-time parsing of counted fields with remainder bounds.
-/

@[expose] public section

namespace Obfuscation.FE1.WordParser

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev resultEncoding {α : Type} (enc : α ↪ List Bool) :=
  encSilentOption (encProd enc encBits)

def SuffixBound {α : Type} (parse : WordParser α) : Prop :=
  ∀ word value rest, parse word = some (value, rest) → rest.length ≤ word.length

def rawFixed (width : ℕ) (word : List Bool) : Option (List Bool × List Bool) :=
  let field := word.take width
  if field.length = width then some (field, word.drop width) else none

theorem computable_rawFixed :
    ComputableInPolyTime (fun p : ℕ × List Bool => rawFixed p.1 p.2)
      (encProd encUnary encBits) (resultEncoding encBits) := by
  have w := fst encUnary encBits
  have b := snd encUnary encBits
  have take := bitsTakeWithInput b w
  have drop := bitsDropWithInput b w
  have machine := (unary_beq (length_bits.comp take) w).ite
    ((optionSome _).comp (take.prod drop)) (const none)
  exact machine.of_enc_eq fun p => by simp [rawFixed]

theorem rawFixed_suffixBound (width : ℕ) : SuffixBound (rawFixed width) := by
  intro word value rest h
  unfold rawFixed at h
  dsimp only at h
  split at h
  · cases h
    exact (List.length_drop ..).trans_le (Nat.sub_le ..)
  · contradiction

theorem rawFixed_append {width : ℕ} (field : def_bits width) (rest : List Bool) :
    rawFixed width (List.ofFn field ++ rest) = some (List.ofFn field, rest) := by
  have h (head : List Bool) : rawFixed head.length (head ++ rest) = some (head, rest) := by
    simp [rawFixed]
  simpa only [List.length_ofFn] using h (List.ofFn field)

theorem computable_readFrame : ComputableInPolyTime readFrame encBits (resultEncoding encBits) := by
  have len := unary_mul' (const 2) (length_bits.comp undelimit)
  have bit := bitsGetElem? id' len
  have test : ComputableInPolyTime (fun b : Option Bool => decide (b = some false))
      (encSilentOption encBool) encBool := of_finite _
  exact ite_decide (test.comp bit) ((optionSome _).comp (undelimit.prod dropDelimited)) (const none)

theorem readFrame_suffixBound : SuffixBound readFrame := by
  intro word value rest h
  unfold readFrame at h
  dsimp only at h
  split at h
  · cases h
    exact Cslib.Encoding.length_dropDelimited_le _
  · contradiction

theorem computable_decodeCanonical {α : Type} {enc : α ↪ List Bool} (dec : Decoder enc) :
    ComputableInPolyTime (decodeCanonical dec) encBits (encSilentOption enc) := by
  have hValue := dec.computableInPolyTime
  have encode : ComputableInPolyTime (fun a => enc a) enc encBits := id'.of_enc_eq fun _ => rfl
  have valueWord := encode.comp hValue
  exact ((beq valueWord id').ite ((optionSome enc).comp hValue) (const none)).of_enc_eq fun w => by
    simp only [decodeCanonical, Function.comp_def, beq_iff_eq]
    split <;> simp_all [guard]

theorem computable_bindOption {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → Option β} {g : α → β → Option γ}
    (hf : ComputableInPolyTime f encA (encSilentOption encB))
    (hg : ComputableInPolyTime (fun p : α × β => g p.1 p.2)
      (encProd encA encB) (encSilentOption encC)) :
    ComputableInPolyTime (fun a => (f a).bind (g a)) encA (encSilentOption encC) :=
  (optionElimWithInput hf (const none) hg).of_enc_eq fun x => by cases f x <;> rfl

theorem computable_readNat : ComputableInPolyTime readNat encBits (resultEncoding encNat) := by
  unfold readNat
  apply computable_bindOption computable_readFrame
  apply computable_bindOption ((computable_decodeCanonical Decoder.nat).comp (snd _ _).fst')
  exact (optionSome _).comp ((snd _ _).prod (fst _ _).snd'.snd')

theorem readNat_suffixBound : SuffixBound readNat := by
  intro word value rest h
  unfold readNat at h
  cases frames : readFrame word with
  | none => simp [frames] at h
  | some result =>
    rcases result with ⟨field, tail⟩
    simp only [frames, bind, Option.bind_some] at h
    cases canonical : decodeCanonical Decoder.nat field with
    | none => simp [canonical] at h
    | some result =>
      simp only [canonical, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ readFrame_suffixBound word field tail frames

def sequenceStep {α : Type} (parse : WordParser α)
    (state : Option (List α × List Bool)) : Option (List α × List Bool) := do
  let s ← state
  let part ← parse s.2
  pure (part.1 :: s.1, part.2)

private theorem computable_sequenceStep {α : Type} {enc : α ↪ List Bool} {parse : WordParser α}
    (h : ComputableInPolyTime parse encBits (resultEncoding enc)) :
    ComputableInPolyTime (sequenceStep parse) (resultEncoding (encList enc)) (resultEncoding (encList enc)) := by
  unfold sequenceStep
  apply computable_bindOption id'
  apply computable_bindOption (h.comp (snd _ _).snd')
  let state := encProd (encList enc) encBits
  let parsed := encProd enc encBits
  let context := encProd (resultEncoding (encList enc)) state
  have value := (snd context parsed).fst'
  have previous := (fst context parsed).snd'.fst'
  exact (optionSome _).comp ((cons' value previous).prod (snd context parsed).snd')

def readSequence {α : Type} (parse : WordParser α) (count : ℕ) : WordParser (List α) :=
  fun word => ((sequenceStep parse)^[count] (some ([], word))).map fun state => (state.1.reverse, state.2)

private theorem sequence_agrees {α : Type} (parse : WordParser α) (count : ℕ)
    (word : List Bool) (items : List α) :
    ((sequenceStep parse)^[count] (some (items, word))).map (fun state => (state.1.reverse, state.2)) =
      readList.readItems parse count word items := by
  induction count generalizing word items with
  | zero => rfl
  | succ count ih =>
    rw [Function.iterate_succ_apply, readList.readItems]
    cases h : parse word with
    | none =>
      have hnone : ∀ n, (sequenceStep parse)^[n] none = none := fun n =>
        Function.iterate_fixed (f := sequenceStep parse) (show sequenceStep parse none = none from rfl) n
      simp only [sequenceStep, bind, Option.bind_some, h, Option.bind_none, hnone, Option.map_none]
    | some value =>
      simpa only [sequenceStep, bind, Option.bind_some, h, Option.pure_def] using ih value.2 (value.1 :: items)

theorem readSequence_suffixBound {α : Type} {parse : WordParser α} (h : SuffixBound parse)
    (count : ℕ) : SuffixBound (readSequence parse count) := by
  have restBound (word : List Bool) (n : ℕ) :
      ∀ s, (sequenceStep parse)^[n] (some ([], word)) = some s → s.2.length ≤ word.length := by
    induction n with
    | zero => intro s hs; cases hs; exact le_rfl
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply'] at hs
      cases before : (sequenceStep parse)^[n] (some ([], word)) with
      | none => simp [sequenceStep, before] at hs
      | some v =>
        rw [before] at hs
        cases item : parse v.2 with
        | none => simp [sequenceStep, item] at hs
        | some x =>
          simp only [sequenceStep, bind, Option.bind_some, item, Option.pure_def, Option.some.injEq] at hs
          exact hs ▸ (h v.2 x.1 x.2 (by cases x; exact item)).trans (ih v before)
  intro word value rest hs
  unfold readSequence at hs
  cases state : (sequenceStep parse)^[count] (some ([], word)) with
  | none => simp [state] at hs
  | some v =>
    simp only [state, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    exact hs.2 ▸ restBound word count v state

theorem computable_readSequence {α : Type} {enc : α ↪ List Bool} {parse : WordParser α}
    (h : ComputableInPolyTime parse encBits (resultEncoding enc)) (suffix : SuffixBound parse) :
    ComputableInPolyTime (fun p : ℕ × List Bool => readSequence parse p.1 p.2)
      (encProd encUnary encBits) (resultEncoding (encList enc)) := by
  let encState := resultEncoding (encList enc)
  obtain ⟨c, d, hOut⟩ := h.polyBounded_length.exists_le
  let width (word : List Bool) := c * (word.length + 1) ^ d
  have itemBound {word : List Bool} {a : α} {rest : List Bool} (hp : parse word = some (a, rest)) :
      (enc a).length ≤ width word := by
    have hs := hOut word
    rw [hp] at hs
    simp only [resultEncoding, encSilentOption_some, List.length_cons, length_encProd] at hs
    change _ ≤ c * (word.length + 1) ^ d at hs
    change _ ≤ c * (word.length + 1) ^ d
    omega
  let cost (p : ℕ × List Bool) :=
    2 * (p.1 * (2 * width p.2 + 1)) + 1 + p.2.length + 1
  have costPoly : ComputableInPolyTime cost (encProd encUnary encBits) encUnary := by
    have count := fst encUnary encBits
    have len := length_bits.comp (snd encUnary encBits)
    have w := unary_mul' (const c) ((unary_pow d).comp (unary_add' len (const 1)))
    have entries := unary_mul' count (unary_add' (unary_mul' (const 2) w) (const 1))
    exact unary_add' (unary_add' (unary_add' (unary_mul' (const 2) entries) (const 1)) len) (const 1)
  have hStates (p : ℕ × List Bool) (n : ℕ) :
      ∀ s, (sequenceStep parse)^[n] (some ([], p.2)) = some s →
        s.1.length = n ∧ s.2.length ≤ p.2.length ∧ ∀ a ∈ s.1, (enc a).length ≤ width p.2 := by
    induction n with
    | zero =>
      intro s hs
      cases hs
      simp
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply'] at hs
      cases before : (sequenceStep parse)^[n] (some ([], p.2)) with
      | none => simp [sequenceStep, before] at hs
      | some v =>
        rw [before] at hs
        obtain ⟨hl, hr, hm⟩ := ih v before
        cases item : parse v.2 with
        | none => simp [sequenceStep, item] at hs
        | some x =>
          rcases x with ⟨a, rest⟩
          simp only [sequenceStep, bind, Option.bind_some, item, Option.pure_def, Option.some.injEq] at hs
          subst s
          refine ⟨congrArg (· + 1) hl, (suffix _ _ _ item).trans hr, ?_⟩
          intro a' ha'
          rcases List.mem_cons.mp ha' with rfl | ha'
          · have hWidth : width v.2 ≤ width p.2 := by
              unfold width
              exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) d)
            exact (itemBound item).trans hWidth
          · exact hm _ ha'
  have hLoop : ComputableInPolyTime (fun p : ℕ × List Bool =>
        (sequenceStep parse)^[p.1] (some ([], p.2))) (encProd encUnary encBits) encState := by
    apply iterate (fst _ _) ((optionSome _).comp ((const []).prod (snd _ _)))
      (computable_sequenceStep h) costPoly.polyBounded
    intro p n hn
    apply length_encOption_le
    intro s hs
    obtain ⟨hl, hr, hm⟩ := hStates p n s hs
    have len := length_encList_le_mul enc (hl.le.trans hn) hm
    simp only [length_encProd]
    change 2 * (encList enc s.1).length + 1 + s.2.length ≤ _
    omega
  exact optionMapWithInput hLoop ((listReverse _ |>.comp (snd _ _).fst').prod (snd _ _).snd')

theorem computable_readList {α : Type} {enc : α ↪ List Bool} {parse : WordParser α}
    (h : ComputableInPolyTime parse encBits (resultEncoding enc)) (suffix : SuffixBound parse) :
    ComputableInPolyTime (readList parse) encBits (resultEncoding (encList enc)) := by
  have count := (snd encBits (encProd encNat encBits)).fst'
  have word := (snd encBits (encProd encNat encBits)).snd'
  have len := length_bits.comp word
  have clamp := binary_min_unary' len count
  have check := binary_le' count (unary_to_binary.comp len)
  have run := (computable_readSequence h suffix).comp (clamp.prod word)
  have body := ite_decide check run (const none)
  have machine := computable_bindOption
    (g := fun _ p => if p.1 ≤ p.2.length then readSequence parse (min p.2.length p.1) p.2 else none)
    computable_readNat body
  exact machine.of_enc_eq fun bits => by
    unfold readList
    cases readNat bits with
    | none => rfl
    | some result =>
      rcases result with ⟨n, tail⟩
      change resultEncoding (encList enc) (do
        guard (n ≤ tail.length)
        readList.readItems parse n tail []) =
        resultEncoding (encList enc) (if n ≤ tail.length then readSequence parse (min tail.length n) tail else none)
      by_cases hn : n ≤ tail.length
      · simp [hn, guard, readSequence, sequence_agrees]
      · simp [hn, guard]

theorem readList_suffixBound {α : Type} {parse : WordParser α} (h : SuffixBound parse) :
    SuffixBound (readList parse) := by
  intro word value rest hs
  unfold readList at hs
  cases lead : readNat word with
  | none => simp [lead] at hs
  | some result =>
    rcases result with ⟨count, tail⟩
    by_cases fit : count ≤ tail.length
    · simp only [lead, bind, Option.bind_some, guard, fit, ite_true, Option.pure_def] at hs
      have out : readSequence parse count tail = some (value, rest) :=
        (sequence_agrees parse count tail []).trans hs
      exact (readSequence_suffixBound h count tail value rest out).trans
        (readNat_suffixBound word count tail lead)
    · simp [lead, guard, fit] at hs

theorem computable_readBit : ComputableInPolyTime readBit encBits (resultEncoding encBool) := by
  have head := bitsGetElem? id' (const 0)
  have tail := bitsDropWithInput (fst encBits encBool) (const 1)
  have machine := optionElimWithInput (body := fun word bit => some (bit, word.drop 1)) head (const none)
    ((optionSome _).comp ((snd encBits encBool).prod tail))
  exact machine.of_enc_eq fun word => by cases word <;> rfl

theorem readBit_suffixBound : SuffixBound readBit := by
  intro word value rest hs
  cases word with
  | nil => cases hs
  | cons bit tail =>
    cases hs
    exact Nat.le_succ _

theorem readList_map_success {α β : Type} (r : WordParser α) (q : WordParser β) (f : α → β)
    (mapItem : ∀ word value rest, r word = some (value, rest) → q word = some (f value, rest))
    {word : List Bool} {items : List α} {rest : List Bool}
    (h : readList r word = some (items, rest)) :
    readList q word = some (items.map f, rest) := by
  have go (n : ℕ) (word : List Bool) (acc : List α) (items : List α) (rest : List Bool)
      (h : readList.readItems r n word acc = some (items, rest)) :
      readList.readItems q n word (acc.map f) = some (items.map f, rest) := by
    induction n generalizing word acc with
    | zero =>
      simp only [readList.readItems, Option.some.injEq, Prod.mk.injEq] at h
      simp only [readList.readItems, ← List.map_reverse, h.1, h.2]
    | succ n ih =>
      unfold readList.readItems at h ⊢
      cases hr : r word with
      | none => simp [hr] at h
      | some step =>
        rcases step with ⟨item, tail⟩
        simp only [hr, bind, Option.bind_some] at h
        simp only [mapItem word item tail hr, bind, Option.bind_some, ← List.map_cons]
        exact ih tail (item :: acc) h
  unfold readList at h ⊢
  cases head : readNat word with
  | none => simp [head] at h
  | some data =>
    rcases data with ⟨n, tail⟩
    by_cases fit : n ≤ tail.length
    · simp only [head, bind, Option.bind_some, guard, fit, ite_true, Option.pure_def] at h ⊢
      exact go n tail [] items rest h
    · simp [head, guard, fit] at h

end Obfuscation.FE1.WordParser

end
