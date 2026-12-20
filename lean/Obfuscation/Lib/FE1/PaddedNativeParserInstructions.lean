module

public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's binary comparisons, parser combinator
machines, and option and list composition rules.
Checks raw instruction decoding with the native tag, field count, and level count checks.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.WordParser

open Turing.MultiTapeTM ComputableInPolyTime

/-- Read a record and change its representation without changing its suffix. -/
def mapParsed {α β : Type} (f : α → β) (p : WordParser α) : WordParser β := fun word =>
  (p word).map fun a => (f a.1, a.2)

theorem computable_mapParsed {α β : Type} {a : α ↪ List Bool} {b : β ↪ List Bool}
    {f : α → β} {p : WordParser α} (hf : ComputableInPolyTime f a b)
    (hp : ComputableInPolyTime p encBits (resultEncoding a)) :
    ComputableInPolyTime (mapParsed f p) encBits (resultEncoding b) := by
  have parsed := snd encBits (encProd a encBits)
  have yes := (optionSome (encProd b encBits)).comp ((hf.comp parsed.fst').prod parsed.snd')
  exact (optionElimWithInput (encC := resultEncoding b)
      (body := fun _ (x : α × List Bool) => some (f x.1, x.2)) hp (const none) yes).of_enc_eq fun word => by
    cases h : p word <;> simp [mapParsed, h]

theorem mapParsed_suffixBound {α β : Type} {f : α → β} {p : WordParser α} (hp : SuffixBound p) :
    SuffixBound (mapParsed f p) := by
  intro word value rest h
  obtain ⟨⟨v, tail⟩, hp', obs⟩ := Option.map_eq_some_iff.mp h
  cases obs
  exact hp _ _ _ hp'

/-- Read two consecutive records. -/
def parseTogether {α β : Type} (p : WordParser α) (q : WordParser β) : WordParser (α × β) := fun word => do
  let (x, rest) ← p word
  let (y, rest) ← q rest
  pure ((x, y), rest)

theorem computable_parseTogether {α β : Type} {a : α ↪ List Bool} {b : β ↪ List Bool}
    {p : WordParser α} {q : WordParser β}
    (hp : ComputableInPolyTime p encBits (resultEncoding a))
    (hq : ComputableInPolyTime q encBits (resultEncoding b)) :
    ComputableInPolyTime (parseTogether p q) encBits (resultEncoding (encProd a b)) :=
  PublicWorkNetwork.computable_parsePair hp hq

theorem parseTogether_suffixBound {α β : Type} {p : WordParser α} {q : WordParser β}
    (hp : SuffixBound p) (hq : SuffixBound q) : SuffixBound (parseTogether p q) := by
  intro word value rest h
  unfold parseTogether at h
  cases h₁ : p word with
  | none => simp [h₁] at h
  | some a =>
    rcases a with ⟨x, tail⟩
    cases h₂ : q tail with
    | none => simp [h₁, h₂] at h
    | some b =>
      rcases b with ⟨y, ending⟩
      simp only [h₁, h₂, bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact (hq _ _ _ h₂).trans (hp _ _ _ h₁)

theorem readList_mapParsed {α β : Type} (p : WordParser α) (f : α → β) :
    readList (mapParsed f p) = mapParsed (List.map f) (readList p) := by
  have go (n : ℕ) (word : List Bool) (acc : List α) :
      readList.readItems (mapParsed f p) n word (acc.map f) =
        mapParsed (List.map f) (fun w => readList.readItems p n w acc) word := by
    induction n generalizing word acc with
    | zero => simp [readList.readItems, mapParsed, List.map_reverse]
    | succ n ih =>
      cases h : p word with
      | none => simp [readList.readItems, mapParsed, h]
      | some a =>
        rcases a with ⟨v, tail⟩
        simp only [readList.readItems, mapParsed, h, Option.map_some, bind, Option.bind_some]
        exact ih tail (v :: acc)
  funext word
  unfold readList
  cases h : readNat word with
  | none => simp [mapParsed, h]
  | some a =>
    rcases a with ⟨n, tail⟩
    by_cases fit : n ≤ tail.length
    · simpa [mapParsed, h, guard, fit] using go n tail []
    · simp [mapParsed, h, guard, fit]

theorem parseTogether_mapParsed {α β γ δ : Type} (f : α → γ) (g : β → δ)
    (p : WordParser α) (q : WordParser β) :
    parseTogether (mapParsed f p) (mapParsed g q) = mapParsed (Prod.map f g) (parseTogether p q) := by
  funext word
  cases hp : p word with
  | none => simp [parseTogether, mapParsed, hp]
  | some a =>
    rcases a with ⟨v, tail⟩
    cases hq : q tail <;> simp [parseTogether, mapParsed, hp, hq]

end Obfuscation.FE1.WordParser

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime

def readExactPointer : WordParser RawPointer := fun word => do
  let (fields, rest) ← readList readNat word
  guard (fields.length = 5 ∧ fields.getD 0 0 ≤ 2)
  if fields.getD 0 0 = 0 then
    let (bit, rest) ← readBit rest
    pure ((fields, bit), rest)
  else pure ((fields, false), rest)

private theorem computable_readExactPointer :
    ComputableInPolyTime readExactPointer encBits (resultEncoding rawPointerEncoding) := by
  let fields := encProd (encList encNat) encBits
  have read := computable_readList computable_readNat readNat_suffixBound
  let input := encProd encBits fields
  have ns := (snd encBits fields).fst'
  have tail := (snd encBits fields).snd'
  have len := (length_list encNat).comp ns
  have tag := listGetD_binary (encA := encNat) 0 ns (const 0)
  have check := bool_and.comp ((unary_beq len (const 5)).prod (binary_le' tag (const 2)))
  have readSign : ComputableInPolyTime (fun p : List Bool × (List ℕ × List Bool) => do
      let (bit, rest) ← readBit p.2.2
      pure ((p.2.1, bit), rest)) input (resultEncoding rawPointerEncoding) := by
    apply computable_bindOption (computable_readBit.comp tail)
    have sign := snd input (encProd encBool encBits)
    exact (optionSome _).comp (((fst input (encProd encBool encBits)).snd'.fst'.prod sign.fst').prod sign.snd')
  have unsigned := (optionSome (encProd rawPointerEncoding encBits)).comp ((ns.prod (const false)).prod tail)
  unfold readExactPointer
  apply computable_bindOption read
  exact (check.ite ((binary_le' tag (const 0)).ite readSign unsigned) (const none)).of_enc_eq (fun p => by
    rcases p with ⟨word, ns, tail⟩
    simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.le_zero, guard]
    split <;> rfl)

private theorem readExactPointer_eq : readExactPointer = mapParsed BitPointer.raw BitPointer.read := by
  funext word
  unfold readExactPointer BitPointer.read mapParsed
  cases h : readList readNat word with
  | none => simp [h]
  | some a =>
    rcases a with ⟨ns, tail⟩
    simp only [h, bind, Option.bind_some]
    by_cases fit : ns.length = 5 ∧ ns.getD 0 0 ≤ 2
    · have hShape := fit.1
      simp only [List.length_eq_succ_iff, List.length_eq_zero_iff] at hShape
      obtain ⟨tag, _, rfl, g, _, rfl, m, _, rfl, i, _, rfl, b, _, rfl, rfl⟩ := hShape
      have tags : tag = 0 ∨ tag = 1 ∨ tag = 2 := by
        have ht := fit.2
        rw [List.getD_cons_zero] at ht
        omega
      rcases tags with rfl | rfl | rfl
      · cases readBit tail <;> simp [guard, BitPointer.raw]
      · simp [guard, BitPointer.raw]
      · simp [guard, BitPointer.raw]
    · rw [guard, ite_eq_right fit]
      change none = _
      split <;> simp_all

private theorem readExactPointer_suffixBound : SuffixBound readExactPointer := by
  intro word value rest ok
  unfold readExactPointer at ok
  cases h : readList readNat word with
  | none => simp [h] at ok
  | some a =>
    rcases a with ⟨ns, tail⟩
    have hTail := readList_suffixBound readNat_suffixBound _ _ _ h
    by_cases fit : ns.length = 5 ∧ ns.getD 0 0 ≤ 2
    · simp only [h, bind, Option.bind_some, guard, ite_eq_left fit, Option.pure_def] at ok
      by_cases sign : ns.getD 0 0 = 0
      · cases bit : readBit tail with
        | none => simp only [sign, ite_true, bit, Option.bind_none, reduceCtorEq] at ok
        | some b =>
          rcases b with ⟨positive, ending⟩
          simp only [sign, ite_true, bit, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ok
          obtain ⟨_, _, rfl⟩ := ok
          exact (readBit_suffixBound _ _ _ bit).trans hTail
      · simp only [sign, ite_false, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, _, rfl⟩ := ok
        exact hTail
    · simp only [h, bind, Option.bind_some, guard, ite_eq_right fit] at ok
      cases ok

def readExactProduct : WordParser RawProduct :=
  parseTogether readBit (readList readExactPointer)

private theorem computable_readExactProduct :
    ComputableInPolyTime readExactProduct encBits (resultEncoding rawProductEncoding) :=
  computable_parseTogether computable_readBit (computable_readList computable_readExactPointer readExactPointer_suffixBound)

private theorem readExactProduct_suffixBound : SuffixBound readExactProduct :=
  parseTogether_suffixBound readBit_suffixBound (readList_suffixBound readExactPointer_suffixBound)

private theorem readExactProduct_eq : readExactProduct = mapParsed BitProduct.raw BitProduct.read := by
  rw [readExactProduct, readExactPointer_eq, readList_mapParsed]
  have hBit : readBit = mapParsed id readBit := by
    funext word
    cases h : readBit word <;> simp [h, mapParsed]
  conv_lhs => rw [hBit]
  rw [parseTogether_mapParsed]
  funext word
  cases h : readBit word with
  | none => simp [parseTogether, mapParsed, BitProduct.read, h]
  | some a =>
    rcases a with ⟨v, tail⟩
    cases h' : readList BitPointer.read tail <;> simp [parseTogether, mapParsed, BitProduct.read, h, h', BitProduct.raw]

def readExactSecond : WordParser (Option RawProduct) := fun word => do
  let (present, tail) ← readBit word
  if present then mapParsed some readExactProduct tail else pure (none, tail)

private theorem computable_readExactSecond :
    ComputableInPolyTime readExactSecond encBits (resultEncoding (encSilentOption rawProductEncoding)) := by
  let head := encProd encBool encBits
  have record := snd encBits head
  unfold readExactSecond
  apply computable_bindOption computable_readBit
  apply record.fst'.ite _ ((optionSome _).comp ((const none).prod record.snd'))
  exact (computable_mapParsed (optionSome rawProductEncoding) computable_readExactProduct).comp record.snd'

private theorem readExactSecond_suffixBound : SuffixBound readExactSecond := by
  intro word value rest h
  unfold readExactSecond at h
  cases h₁ : readBit word with
  | none => simp [h₁] at h
  | some a =>
    rcases a with ⟨b, tail⟩
    have hTail := readBit_suffixBound _ _ _ h₁
    cases b
    · simp [h₁] at h
      obtain ⟨_, rfl⟩ := h
      exact hTail
    · simp only [h₁, bind, Option.bind_some, ite_true] at h
      exact ((mapParsed_suffixBound (f := some) readExactProduct_suffixBound) _ _ _ h).trans hTail

private theorem readExactSecond_eq : readExactSecond = mapParsed (Option.map BitProduct.raw) readSecondInstruction := by
  funext word
  cases h : readBit word with
  | none => simp [readExactSecond, readSecondInstruction, mapParsed, h]
  | some a =>
    rcases a with ⟨b, tail⟩
    cases b
    · simp [readExactSecond, readSecondInstruction, h, mapParsed]
    · cases hp : BitProduct.read tail <;>
        simp [readExactSecond, readSecondInstruction, h, readExactProduct_eq, mapParsed, hp]

def readExactSelector : WordParser RawSelector := fun word => do
  let (s, tail) ← parseTogether (readList readNat) (readList readNat) word
  guard (s.1.length = 8)
  pure (s, tail)

private theorem computable_readExactSelector :
    ComputableInPolyTime readExactSelector encBits (resultEncoding rawSelectorEncoding) := by
  have item := computable_readList computable_readNat readNat_suffixBound
  let fields := encProd rawSelectorEncoding encBits
  have result := snd encBits fields
  have len := (length_list encNat).comp result.fst'.fst'
  unfold readExactSelector
  apply computable_bindOption (computable_parseTogether item item)
  exact ((unary_beq len (const 8)).ite ((optionSome _).comp result) (const none)).of_enc_eq fun p => by
    simp only [guard, Function.comp_apply, beq_iff_eq]
    split <;> rfl

private theorem readExactSelector_suffixBound : SuffixBound readExactSelector := by
  intro word value rest h
  unfold readExactSelector at h
  cases ok : parseTogether (readList readNat) (readList readNat) word with
  | none => simp [ok] at h
  | some a =>
    rcases a with ⟨s, tail⟩
    by_cases fit : s.1.length = 8
    · simp [ok, guard, fit] at h
      obtain ⟨rfl, rfl⟩ := h
      exact parseTogether_suffixBound (readList_suffixBound readNat_suffixBound)
        (readList_suffixBound readNat_suffixBound) _ _ _ ok
    · simp [ok, guard, fit] at h

private theorem readExactSelector_eq : readExactSelector = mapParsed SelectionInstructions.raw SelectionInstructions.read := by
  funext word
  unfold readExactSelector SelectionInstructions.read mapParsed parseTogether
  cases h : readList readNat word with
  | none => simp [h]
  | some a =>
    rcases a with ⟨ns, tail⟩
    cases h' : readList readNat tail with
    | none => simp [h, h']
    | some b =>
      rcases b with ⟨os, ending⟩
      simp only [h, h', bind, Option.bind_some, Option.pure_def]
      split
      · simp [guard, SelectionInstructions.raw]
      · by_cases fit : ns.length = 8
        · simp only [List.length_eq_succ_iff, List.length_eq_zero_iff] at fit
          obtain ⟨node, _, rfl, cap, _, rfl, grid, _, rfl, matchings, _, rfl,
            start, _, rfl, first, _, rfl, second, _, rfl, cols, _, rfl, rfl⟩ := fit
          rename_i impossible
          exact (impossible node cap grid matchings start first second cols rfl).elim
        · rw [guard, ite_eq_right fit]
          rfl

def readExactLevel : WordParser RawLevel :=
  parseTogether readNat (parseTogether (readList readExactProduct)
    (parseTogether (readList readExactSecond) (readList readExactSelector)))

private theorem computable_readExactLevel : ComputableInPolyTime readExactLevel encBits (resultEncoding rawLevelEncoding) :=
  computable_parseTogether computable_readNat
    (computable_parseTogether (computable_readList computable_readExactProduct readExactProduct_suffixBound)
      (computable_parseTogether (computable_readList computable_readExactSecond readExactSecond_suffixBound)
        (computable_readList computable_readExactSelector readExactSelector_suffixBound)))

private theorem readExactLevel_suffixBound : SuffixBound readExactLevel :=
  parseTogether_suffixBound readNat_suffixBound
    (parseTogether_suffixBound (readList_suffixBound readExactProduct_suffixBound)
      (parseTogether_suffixBound (readList_suffixBound readExactSecond_suffixBound)
        (readList_suffixBound readExactSelector_suffixBound)))

private theorem readExactLevel_eq : readExactLevel = mapParsed LevelInstructions.raw LevelInstructions.read := by
  simp only [readExactLevel, readExactProduct_eq, readExactSecond_eq, readExactSelector_eq, readList_mapParsed,
    parseTogether_mapParsed]
  have hNat : readNat = mapParsed id readNat := by
    funext word
    cases h : readNat word <;> simp [h, mapParsed]
  conv_lhs => rw [hNat]
  rw [parseTogether_mapParsed]
  funext word
  unfold parseTogether mapParsed LevelInstructions.read
  cases h : readNat word with
  | none => simp [h]
  | some a =>
    rcases a with ⟨n, tail⟩
    cases h₁ : readList BitProduct.read tail with
    | none => simp [h, h₁]
    | some a =>
      rcases a with ⟨first, tail⟩
      cases h₂ : readList readSecondInstruction tail with
      | none => simp [h, h₁, h₂]
      | some a =>
        rcases a with ⟨second, tail⟩
        cases h₃ : readList SelectionInstructions.read tail <;>
          simp [h, h₁, h₂, h₃, LevelInstructions.raw, Prod.map]

/-- Parse the exact native instruction list into a uniform raw representation. -/
def readExactInstructions (k : ℕ) : WordParser RawInstructions := fun word => do
  let (data, tail) ← parseTogether readNat (readList readExactLevel) word
  guard (data.2.length = k)
  pure (data, tail)

theorem computable_readExactInstructions (k : ℕ) :
    ComputableInPolyTime (readExactInstructions k) encBits (resultEncoding rawInstructionsEncoding) := by
  let fields := encProd rawInstructionsEncoding encBits
  have result := snd encBits fields
  have len := (length_list rawLevelEncoding).comp result.fst'.snd'
  unfold readExactInstructions
  apply computable_bindOption (computable_parseTogether computable_readNat
    (computable_readList computable_readExactLevel readExactLevel_suffixBound))
  exact ((unary_beq len (const k)).ite ((optionSome _).comp result) (const none)).of_enc_eq fun p => by
    simp only [guard, Function.comp_apply, beq_iff_eq]
    split <;> rfl

theorem readExactInstructions_eq (k : ℕ) :
    readExactInstructions k = mapParsed InstructionList.raw (InstructionList.read k) := by
  unfold readExactInstructions
  rw [readExactLevel_eq, readList_mapParsed]
  have hNat : readNat = mapParsed id readNat := by
    funext word
    cases h : readNat word <;> simp [h, mapParsed]
  conv_lhs => rw [hNat]
  rw [parseTogether_mapParsed]
  funext word
  unfold parseTogether mapParsed InstructionList.read
  cases h : readNat word with
  | none => simp [h]
  | some a =>
    rcases a with ⟨n, tail⟩
    cases h' : readList LevelInstructions.read tail with
    | none => simp [h, h']
    | some a =>
      rcases a with ⟨lv, tail⟩
      by_cases fit : lv.length = k
      · subst k
        simp [h, h', guard, InstructionList.raw, Prod.map]
        exact (List.ofFn_getElem_eq_map lv LevelInstructions.raw).symm
      · simp [h, h', guard, fit, Prod.map]

end Obfuscation.FE1.PublicWorkNetwork

end
