module

public import Obfuscation.Lib.FE1.PublicWorkMachine
public import Obfuscation.Lib.FE1.PublicWorkParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

/-!
Checks polynomial-time framing of the public parameter word, compiled
wiring blocks, and fixed-width public-key fields.
Outside Lean: cslib-frontier's delimiter, binary conversion, list-map,
and polynomial-time composition rules. Uses Lean's indexed list equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime

private theorem computable_natWord :
    ComputableInPolyTime natWord encUnary encBits := by
  unfold natWord
  have code : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits :=
    id'.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.delimit.comp (code.comp unary_to_binary)

theorem computable_instanceWord :
    ComputableInPolyTime (fun shape => (instanceOfShape shape).word) shapeEncoding encBits := by
  let numbers := encProd encUnary encUnary
  let fst := ComputableInPolyTime.fst encUnary numbers
  let snd := ComputableInPolyTime.snd encUnary numbers
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend (computable_natWord.comp fst) (computable_natWord.comp snd.fst'))
    (computable_natWord.comp snd.snd')

private theorem rawFixed_word (field tail : List Bool) :
    rawFixed field.length (field ++ tail) = some (field, tail) := by
  simp [rawFixed]

/-- Split a fixed-width batch into its words in the serialized order. -/
def readWiringBlocks (count width : ℕ) (word : List Bool) :
    Option (List (List Bool) × List Bool) := do
  let (flat, rest) ← rawFixed (count * width) word
  pure (((List.range count).map fun i => (flat.drop (i * width)).take width), rest)

theorem computable_readWiringBlocks :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => readWiringBlocks p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) (resultEncoding (encList encBits)) := by
  let counts := encProd encUnary encUnary
  let input := encProd counts encBits
  have count := (fst counts encBits).fst'
  have width := (fst counts encBits).snd'
  have parse := computable_rawFixed.comp ((unary_mul' count width).prod (snd _ _))
  have mapped : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => (p.1.2.drop (p.2 * p.1.1)).take p.1.1)
      (encProd (encProd encUnary encBits) encUnary) encBits := by
    have width := (fst (encProd encUnary encBits) encUnary).fst'
    exact bitsTakeWithInput (bitsDropWithInput (fst _ _).snd' (unary_mul' (snd _ _) width)) width
  have params := (fst input (encProd encBits encBits)).fst'
  have field := (snd input (encProd encBits encBits)).fst'
  have rest := (snd input (encProd encBits encBits)).snd'
  have blocks := mapWith mapped (params.snd'.prod field) (range.comp params.fst')
  exact computable_bindOption parse ((optionSome _).comp (blocks.prod rest))

private theorem listBlock_flatMap {n width : ℕ} (fields : Fin n → def_bits width) (i : Fin n) :
    (((List.finRange n).flatMap (List.ofFn ∘ fields)).drop (i.val * width)).take width =
      List.ofFn (fields i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [List.finRange_succ, List.flatMap_cons, Fin.val_zero, Nat.zero_mul, List.drop_zero,
        Function.comp_apply]
      simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn (fields 0))
        (l₂ := (List.map Fin.succ (List.finRange n)).flatMap (List.ofFn ∘ fields)))
    · simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_succ,
        Nat.succ_mul, Function.comp_apply]
      rw [Nat.add_comm (i.val * width), ← List.drop_drop]
      have hd : (List.ofFn (fields 0) ++ (List.finRange n).flatMap (fun a => List.ofFn (fields a.succ))).drop
          width = (List.finRange n).flatMap (fun a => List.ofFn (fields a.succ)) := by simp
      rw [hd]
      exact ih (fields ∘ Fin.succ) i

theorem readWiringBlocks_word {count width : ℕ} (fields : Fin count → def_bits width) (tail : List Bool) :
    readWiringBlocks count width ((List.finRange count).flatMap (List.ofFn ∘ fields) ++ tail) =
      some (List.ofFn (List.ofFn ∘ fields), tail) := by
  let flat := (List.finRange count).flatMap (List.ofFn ∘ fields)
  have hlen : flat.length = count * width := by simp [flat, List.length_flatMap, Function.comp_def]
  unfold readWiringBlocks
  rw [← hlen, rawFixed_word]
  simp only [bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, and_true]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
    exact listBlock_flatMap fields ⟨j, by simpa using hj'⟩

/-- Read public parameters and the compiled wirings preceding the instruction list. -/
def readRawKeyHead (C : Configuration) (p : PrinterInput) :
    Option (List (List Bool) × List Bool) := do
  let I := instanceOfShape p.1
  let (parameters, rest) ← rawFixed I.word.length p.2
  guard (parameters = I.word)
  readWiringBlocks (C.shares I) (C.wiringWidth I) rest

theorem computable_readRawKeyHead (C : Configuration) :
    ComputableInPolyTime (readRawKeyHead C) printerEncoding (resultEncoding (encList encBits)) := by
  let head := encProd encBits encBits
  have shape := fst shapeEncoding encBits
  have parameter := computable_instanceWord.comp shape
  have part := computable_rawFixed.comp ((length_bits.comp parameter).prod (snd _ _))
  have ctx := fst printerEncoding head
  have word := snd printerEncoding head
  have test := beq word.fst' (parameter.comp ctx)
  have count := (computable_shares C).comp (shape.comp ctx)
  have width := (computable_wiringWidth C).comp (shape.comp ctx)
  have tail := computable_readWiringBlocks.comp ((count.prod width).prod word.snd')
  unfold readRawKeyHead
  apply computable_bindOption part
  exact (test.ite tail (const none)).of_enc_eq fun p => by
    rcases p with ⟨input, parameters, rest⟩
    simp only [guard, Function.comp_apply, beq_iff_eq]
    split <;> rfl

theorem readRawKeyHead_word (C : Configuration) (I : Instance)
    (wirings : C.CompiledWirings I) (tail : List Bool) :
    readRawKeyHead C ((I.security, I.messageWidth, I.functionCap),
      I.word ++ (List.finRange (C.shares I)).flatMap (List.ofFn ∘ wirings) ++ tail) =
      some (List.ofFn (List.ofFn ∘ wirings), tail) := by
  have h : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold readRawKeyHead
  simp only [h, List.append_assoc, rawFixed_word, bind, Option.bind_some, guard, ite_true]
  exact readWiringBlocks_word wirings tail

/-- Read the next fixed number of fields using the supplied individual widths. -/
def readKeyBlocks : ℕ → List ℕ → WordParser (List (List Bool))
  | 0, _ => fun rest => some ([], rest)
  | n + 1, widths => fun word => do
      let (head, tail) ← rawFixed (widths.headD 0) word
      let (fields, rest) ← readKeyBlocks n widths.tail tail
      pure (head :: fields, rest)

theorem computable_readKeyBlocks (n : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × List Bool => readKeyBlocks n p.1 p.2)
      (encProd (encList encUnary) encBits) (resultEncoding (encList encBits)) := by
  induction n with
  | zero => exact (optionSome _).comp ((const []).prod (snd _ _))
  | succ n ih =>
    dsimp only [readKeyBlocks]
    let input := encProd (encList encUnary) encBits
    let field := encProd encBits encBits
    let fields := encProd (encList encBits) encBits
    have read := computable_rawFixed.comp ((listHeadDWithInput (fst _ _) (const 0)).prod (snd _ _))
    apply computable_bindOption read
    have next : ComputableInPolyTime (fun p : (List ℕ × List Bool) × (List Bool × List Bool) =>
        readKeyBlocks n p.1.1.tail p.2.2) (encProd input field) (resultEncoding (encList encBits)) := by
      refine (ih.comp ((listDropWithInput (fst input field).fst' (const 1)).prod (snd _ _).snd')).of_enc_eq ?_
      intro p
      rcases p with ⟨⟨widths, word⟩, field, rest⟩
      cases widths <;> rfl
    apply computable_bindOption next
    have head := (fst (encProd input field) fields).snd'.fst'
    have tail := (snd (encProd input field) fields).fst'
    have rest := (snd (encProd input field) fields).snd'
    exact (optionSome _).comp ((cons' head tail).prod rest)

theorem readKeyBlocks_word {n : ℕ} (widths : Fin n → ℕ) (fields : (i : Fin n) → def_bits (widths i))
    (tail : List Bool) :
    readKeyBlocks n (List.ofFn widths) ((List.finRange n).flatMap (fun i => List.ofFn (fields i)) ++ tail) =
      some (List.ofFn (fun i => List.ofFn (fields i)), tail) := by
  induction n with
  | zero => simp [readKeyBlocks]
  | succ n ih =>
    have h := ih (fun i => widths i.succ) (fun i => fields i.succ)
    simp only [readKeyBlocks, List.finRange_succ, List.ofFn_succ, List.headD_cons, List.tail_cons,
      List.flatMap_cons, List.flatMap_map, List.append_assoc, rawFixed_append,
      bind, Option.bind_some, h, Option.pure_def]

end Obfuscation.FE1.PublicWorkNetwork

end
