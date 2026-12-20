module

public import Obfuscation.Defs.FE1.InstructionCodec
public import Obfuscation.Lib.FE1.PublicWorkParser
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's polynomial-time option, list and product
composition theorems.
Checks reading public instruction records from their native binary frames.
-/

@[expose] public section

namespace Obfuscation.FE1

open WordParser Turing.MultiTapeTM ComputableInPolyTime

namespace PublicWorkNetwork

abbrev RawPointer := List ℕ × Bool
abbrev RawProduct := Bool × List RawPointer
abbrev RawSelector := List ℕ × List ℕ
abbrev RawLevel := ℕ × List RawProduct × List (Option RawProduct) × List RawSelector
abbrev RawInstructions := ℕ × List RawLevel

abbrev rawPointerEncoding : RawPointer ↪ List Bool := encProd (encList encNat) encBool
abbrev rawProductEncoding : RawProduct ↪ List Bool := encProd encBool (encList rawPointerEncoding)
abbrev rawSelectorEncoding : RawSelector ↪ List Bool := encProd (encList encNat) (encList encNat)
abbrev rawLevelEncoding : RawLevel ↪ List Bool :=
  encProd encNat (encProd (encList rawProductEncoding)
    (encProd (encList (encSilentOption rawProductEncoding)) (encList rawSelectorEncoding)))
abbrev rawInstructionsEncoding : RawInstructions ↪ List Bool := encProd encNat (encList rawLevelEncoding)

end PublicWorkNetwork

open PublicWorkNetwork

def BitPointer.raw : BitPointer → RawPointer
  | .seed u a j b s => ([0, u, a, j, b], s)
  | .gridWeight n i g b => ([1, n, i, g, b], false)
  | .matchingWeight n i m b => ([2, n, i, m, b], false)

def BitProduct.raw (p : BitProduct) : RawProduct := (p.active, p.pointers.map BitPointer.raw)

def SelectionInstructions.raw (s : SelectionInstructions) : RawSelector :=
  ([s.node, s.matchingCap, s.grids, s.matchings, s.tapeStart, s.firstStart, s.secondStart, s.columnStart],
    s.omissions.toList)

def LevelInstructions.raw (l : LevelInstructions) : RawLevel :=
  (l.rowStart, l.first.toList.map BitProduct.raw, l.second.toList.map (Option.map BitProduct.raw),
    l.selectors.map SelectionInstructions.raw)

def InstructionList.raw {k : ℕ} (ins : InstructionList k) : RawInstructions :=
  (ins.prefixWidth, (List.ofFn ins.levels).map LevelInstructions.raw)

namespace PublicWorkNetwork

def readRawPointer : WordParser RawPointer := fun word => do
  let (fields, rest) ← readList readNat word
  if fields.getD 0 0 = 0 then
    let (bit, rest) ← readBit rest
    pure ((fields, bit), rest)
  else pure ((fields, false), rest)

def readRawProduct : WordParser RawProduct := fun word => do
  let (active, rest) ← readBit word
  let (pointers, rest) ← readList readRawPointer rest
  pure ((active, pointers), rest)

def readRawSecond : WordParser (Option RawProduct) := fun word => do
  let (present, rest) ← readBit word
  if present then
    let (product, rest) ← readRawProduct rest
    pure (some product, rest)
  else pure (none, rest)

def readRawSelector : WordParser RawSelector := fun word => do
  let (shape, rest) ← readList readNat word
  let (omissions, rest) ← readList readNat rest
  pure ((shape, omissions), rest)

def readRawLevel : WordParser RawLevel := fun word => do
  let (row, rest) ← readNat word
  let (first, rest) ← readList readRawProduct rest
  let (second, rest) ← readList readRawSecond rest
  let (selectors, rest) ← readList readRawSelector rest
  pure ((row, first, second, selectors), rest)

def readRawInstructions : WordParser RawInstructions := fun word => do
  let (width, rest) ← readNat word
  let (levels, rest) ← readList readRawLevel rest
  pure ((width, levels), rest)

/-- A parser for a second record can start at the end of the first record. -/
theorem computable_parsePair {α β : Type} {a : α ↪ List Bool} {b : β ↪ List Bool}
    {p : WordParser α} {q : WordParser β}
    (hp : ComputableInPolyTime p encBits (resultEncoding a))
    (hq : ComputableInPolyTime q encBits (resultEncoding b)) :
    ComputableInPolyTime (fun word => do
        let first ← p word
        let second ← q first.2
        pure ((first.1, second.1), second.2))
      encBits (resultEncoding (encProd a b)) := by
  apply computable_bindOption hp
  apply computable_bindOption (hq.comp (snd _ _).snd')
  exact (optionSome _).comp (((fst _ _).snd'.fst'.prod (snd _ _).fst').prod (snd _ _).snd')

private theorem splitSuffix {α : Type} (parse : WordParser α)
    (h : SuffixBound parse) {word : List Bool} {value : α} {rest : List Bool}
    (p : parse word = some (value, rest)) : rest.length ≤ word.length := h _ _ _ p

private theorem rawPointer_suffixBound : SuffixBound readRawPointer := by
  intro word value rest ok
  unfold readRawPointer at ok
  cases head : readList readNat word with
  | none => simp [head] at ok
  | some result =>
    rcases result with ⟨fields, tail⟩
    have htail := splitSuffix _ (readList_suffixBound readNat_suffixBound) head
    simp only [head, bind, Option.bind_some] at ok
    split at ok
    · cases bit : readBit tail with
      | none => simp [bit] at ok
      | some data =>
        rcases data with ⟨b, ending⟩
        simp only [bit, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
        exact ok.2 ▸ (splitSuffix _ readBit_suffixBound bit).trans htail
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      exact ok.2 ▸ htail

private theorem computable_readRawPointer :
    ComputableInPolyTime readRawPointer encBits (resultEncoding rawPointerEncoding) := by
  unfold readRawPointer
  apply computable_bindOption (computable_readList computable_readNat readNat_suffixBound)
  let frame := encProd (encList encNat) encBits
  let input := encProd encBits frame
  have value := snd encBits frame
  have tag := listGetD_binary (encA := encNat) 0 value.fst' (const 0)
  have test : ComputableInPolyTime (fun p : List Bool × (List ℕ × List Bool) =>
      decide (p.2.1.getD 0 0 = 0)) input encBool := (beq tag (const 0)).of_enc_eq fun p => by
    have h : (p.2.1.getD 0 0 == 0) = decide (p.2.1.getD 0 0 = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact congrArg encBool h.symm
  apply ite_decide test _ ((optionSome _).comp ((value.fst'.prod (const false)).prod value.snd'))
  apply computable_bindOption (computable_readBit.comp value.snd')
  have bit := snd input (encProd encBool encBits)
  exact (optionSome _).comp (((fst input _).snd'.fst'.prod bit.fst').prod bit.snd')

private theorem computable_readRawProduct :
    ComputableInPolyTime readRawProduct encBits (resultEncoding rawProductEncoding) :=
  computable_parsePair computable_readBit (computable_readList computable_readRawPointer rawPointer_suffixBound)

private theorem rawProduct_suffixBound : SuffixBound readRawProduct := by
  intro word value rest ok
  unfold readRawProduct at ok
  cases first : readBit word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨active, tail⟩
    cases second : readList readRawPointer tail with
    | none => simp [first, second] at ok
    | some ps =>
      rcases ps with ⟨pointers, ending⟩
      simp only [first, second, bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      exact ok.2 ▸ (splitSuffix _ (readList_suffixBound rawPointer_suffixBound) second).trans
        (splitSuffix _ readBit_suffixBound first)

private theorem computable_readRawSecond :
    ComputableInPolyTime readRawSecond encBits (resultEncoding (encSilentOption rawProductEncoding)) := by
  unfold readRawSecond
  apply computable_bindOption computable_readBit
  have parsed := snd encBits (encProd encBool encBits)
  apply parsed.fst'.ite _ ((optionSome _).comp ((const none).prod parsed.snd'))
  apply computable_bindOption (computable_readRawProduct.comp parsed.snd')
  have p := snd (encProd encBits (encProd encBool encBits)) (encProd rawProductEncoding encBits)
  exact (optionSome _).comp (((optionSome _).comp p.fst').prod p.snd')

private theorem rawSecond_suffixBound : SuffixBound readRawSecond := by
  intro word value rest ok
  unfold readRawSecond at ok
  cases first : readBit word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨present, tail⟩
    cases present with
    | false =>
      simp only [first, bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at ok
      exact ok.2 ▸ splitSuffix _ readBit_suffixBound first
    | true =>
      cases next : readRawProduct tail with
      | none => simp [first, next] at ok
      | some data =>
        rcases data with ⟨p, ending⟩
        simp only [first, next, bind, Option.bind_some, ite_true, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at ok
        exact ok.2 ▸ (splitSuffix _ rawProduct_suffixBound next).trans (splitSuffix _ readBit_suffixBound first)

private theorem computable_readRawSelector :
    ComputableInPolyTime readRawSelector encBits (resultEncoding rawSelectorEncoding) := by
  have p := computable_readList computable_readNat readNat_suffixBound
  exact computable_parsePair p p

private theorem rawSelector_suffixBound : SuffixBound readRawSelector := by
  intro word value rest ok
  let p := readList readNat
  have hp := readList_suffixBound (parse := readNat) readNat_suffixBound
  change (do let (a, tail) ← p word; let (b, ending) ← p tail; pure ((a, b), ending)) = some (value, rest) at ok
  cases first : p word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨a, tail⟩
    cases next : p tail with
    | none => simp [first, next] at ok
    | some data =>
      rcases data with ⟨b, ending⟩
      simp only [first, next, bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      exact ok.2 ▸ (splitSuffix _ hp next).trans (splitSuffix _ hp first)

private def parsePair {α β : Type} (p : WordParser α) (q : WordParser β) : WordParser (α × β) :=
  fun word => do
    let (a, tail) ← p word
    let (b, rest) ← q tail
    pure ((a, b), rest)

private theorem parsePair_suffixBound {α β : Type} {p : WordParser α} {q : WordParser β}
    (hp : SuffixBound p) (hq : SuffixBound q) : SuffixBound (parsePair p q) := by
  intro word value rest ok
  unfold parsePair at ok
  cases first : p word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨a, tail⟩
    cases next : q tail with
    | none => simp [first, next] at ok
    | some data =>
      rcases data with ⟨b, ending⟩
      simp only [first, next, bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      exact ok.2 ▸ (splitSuffix _ hq next).trans (splitSuffix _ hp first)

private theorem readRawLevel_eq :
    readRawLevel = parsePair readNat (parsePair (readList readRawProduct)
      (parsePair (readList readRawSecond) (readList readRawSelector))) := by
  funext word
  simp only [readRawLevel, parsePair, bind, Option.bind_assoc, Option.pure_def, Option.bind_some]

private theorem rawLevel_suffixBound : SuffixBound readRawLevel := by
  rw [readRawLevel_eq]
  exact parsePair_suffixBound readNat_suffixBound
    (parsePair_suffixBound (readList_suffixBound rawProduct_suffixBound)
      (parsePair_suffixBound (readList_suffixBound rawSecond_suffixBound)
        (readList_suffixBound rawSelector_suffixBound)))

private theorem computable_readRawLevel :
    ComputableInPolyTime readRawLevel encBits (resultEncoding rawLevelEncoding) := by
  rw [readRawLevel_eq]
  exact computable_parsePair computable_readNat
    (computable_parsePair (computable_readList computable_readRawProduct rawProduct_suffixBound)
      (computable_parsePair (computable_readList computable_readRawSecond rawSecond_suffixBound)
        (computable_readList computable_readRawSelector rawSelector_suffixBound)))

theorem computable_readRawInstructions :
    ComputableInPolyTime readRawInstructions encBits (resultEncoding rawInstructionsEncoding) :=
  computable_parsePair computable_readNat (computable_readList computable_readRawLevel rawLevel_suffixBound)

private theorem readRawPointer_success (word : List Bool) (p : BitPointer) (rest : List Bool)
    (ok : BitPointer.read word = some (p, rest)) :
    readRawPointer word = some (p.raw, rest) := by
  unfold BitPointer.read at ok
  unfold readRawPointer
  cases fields : readList readNat word with
  | none => simp [fields] at ok
  | some data =>
    rcases data with ⟨ns, tail⟩
    simp only [fields, bind, Option.bind_some] at ok ⊢
    split at ok
    · cases bit : readBit tail with
      | none => simp [bit] at ok
      | some data =>
        rcases data with ⟨positive, ending⟩
        simp only [bit, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [BitPointer.raw]
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      rfl
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      rfl
    · contradiction

private theorem readRawProduct_success (word : List Bool) (p : BitProduct) (rest : List Bool)
    (ok : BitProduct.read word = some (p, rest)) :
    readRawProduct word = some (p.raw, rest) := by
  unfold BitProduct.read at ok
  unfold readRawProduct
  cases first : readBit word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨active, tail⟩
    cases pointers : readList BitPointer.read tail with
    | none => simp [first, pointers] at ok
    | some data =>
      rcases data with ⟨ps, ending⟩
      simp only [first, pointers, bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      have rs := readList_map_success BitPointer.read readRawPointer BitPointer.raw readRawPointer_success pointers
      simp [rs, BitProduct.raw]

private theorem readRawSecond_success (word : List Bool) (p : Option BitProduct) (rest : List Bool)
    (ok : readSecondInstruction word = some (p, rest)) :
    readRawSecond word = some (p.map BitProduct.raw, rest) := by
  unfold readSecondInstruction at ok
  unfold readRawSecond
  cases first : readBit word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨present, tail⟩
    cases present with
    | false =>
      simp [first, Option.pure_def] at ok
      obtain ⟨rfl, rfl⟩ := ok
      simp
    | true =>
      cases next : BitProduct.read tail with
      | none => simp [first, next] at ok
      | some data =>
        rcases data with ⟨product, ending⟩
        simp [first, next, Option.pure_def] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [readRawProduct_success _ _ _ next]

private theorem readRawSelector_success (word : List Bool) (s : SelectionInstructions) (rest : List Bool)
    (ok : SelectionInstructions.read word = some (s, rest)) :
    readRawSelector word = some (s.raw, rest) := by
  unfold SelectionInstructions.read at ok
  unfold readRawSelector
  cases first : readList readNat word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨shape, tail⟩
    cases next : readList readNat tail with
    | none => simp [first, next] at ok
    | some data =>
      rcases data with ⟨omissions, ending⟩
      simp only [first, next, bind, Option.bind_some] at ok ⊢
      split at ok
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [SelectionInstructions.raw]
      · contradiction

private theorem readRawLevel_success (word : List Bool) (l : LevelInstructions) (rest : List Bool)
    (ok : LevelInstructions.read word = some (l, rest)) :
    readRawLevel word = some (l.raw, rest) := by
  unfold LevelInstructions.read at ok
  unfold readRawLevel
  cases row : readNat word with
  | none => simp [row] at ok
  | some data =>
    rcases data with ⟨base, tail⟩
    cases first : readList BitProduct.read tail with
    | none => simp [row, first] at ok
    | some data =>
      rcases data with ⟨firstList, tail'⟩
      cases second : readList readSecondInstruction tail' with
      | none => simp [row, first, second] at ok
      | some data =>
        rcases data with ⟨secondList, tail''⟩
        cases ss : readList SelectionInstructions.read tail'' with
        | none => simp [row, first, second, ss] at ok
        | some data =>
          rcases data with ⟨selectors, ending⟩
          simp only [row, first, second, ss, bind, Option.bind_some, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at ok
          obtain ⟨rfl, rfl⟩ := ok
          simp [readList_map_success _ _ _ readRawProduct_success first,
            readList_map_success _ _ _ readRawSecond_success second,
            readList_map_success _ _ _ readRawSelector_success ss, LevelInstructions.raw]

theorem readRawInstructions_success {k : ℕ} (word : List Bool) (ins : InstructionList k)
    (rest : List Bool) (ok : InstructionList.read k word = some (ins, rest)) :
    readRawInstructions word = some (ins.raw, rest) := by
  unfold InstructionList.read at ok
  unfold readRawInstructions
  cases first : readNat word with
  | none => simp [first] at ok
  | some data =>
    rcases data with ⟨width, tail⟩
    cases next : readList LevelInstructions.read tail with
    | none => simp [first, next] at ok
    | some data =>
      rcases data with ⟨levels, ending⟩
      simp only [first, next, bind, Option.bind_some] at ok
      split at ok
      · rename_i len
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        have levels_eq : List.ofFn (fun i : Fin k => levels.get (Fin.cast len.symm i)) = levels := by
          subst k
          simp
        simp only [bind, Option.bind_some]
        rw [readList_map_success _ _ _ readRawLevel_success next]
        simp only [Option.bind_some, Option.pure_def, InstructionList.raw, levels_eq]
      · contradiction

end PublicWorkNetwork

end Obfuscation.FE1

end
