module

public import Obfuscation.Lib.FE1.PaddedNativeParserWidths
public import Obfuscation.Lib.FE1.PaddedNativeParserInstructions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: cslib-frontier's clamped binary conversion, list slicing and
option composition machines, and its `BitString` list conversion equations.
Checks exact polynomial-time prefix reading of an arbitrary native public-key word.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime

theorem computable_readBinaryFixed :
    ComputableInPolyTime (fun p : ℕ × List Bool => rawFixed p.1 p.2)
      (encProd encNat encBits) (resultEncoding encBits) := by
  have width := fst encNat encBits
  have word := snd encNat encBits
  have available := (length_bits.comp word)
  have checked := binary_le' width (unary_to_binary.comp available)
  have bounded := binary_min_unary' available width
  have output := (bitsTakeWithInput word bounded).prod (bitsDropWithInput word bounded)
  refine (checked.ite ((optionSome _).comp output) (const none)).of_enc_eq ?_
  intro p
  rcases p with ⟨n, word⟩
  by_cases fit : n ≤ word.length
  · simp [rawFixed, List.length_take, fit]
  · simp [rawFixed, List.length_take, fit]

theorem computable_readBinaryKeyBlocks (n : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × List Bool => readKeyBlocks n p.1 p.2)
      (encProd (encList encNat) encBits) (resultEncoding (encList encBits)) := by
  induction n with
  | zero => exact (optionSome _).comp ((const []).prod (snd _ _))
  | succ n ih =>
    dsimp only [readKeyBlocks]
    let input := encProd (encList encNat) encBits
    let field := encProd encBits encBits
    let fields := encProd (encList encBits) encBits
    have read := computable_readBinaryFixed.comp ((listHeadDWithInput (fst _ _) (const 0)).prod (snd _ _))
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

theorem rawFixed_eq_readFixed (n : ℕ) : rawFixed n = mapParsed List.ofFn (readFixed n) := by
  funext word
  unfold rawFixed mapParsed readFixed
  dsimp only
  split
  · rename_i fit
    simp [fit, Cslib.BitString.ofFn_ofList]
  · rfl

theorem readKeyBlocks_eq_readFields {n : ℕ} (widths : Fin n → ℕ) :
    readKeyBlocks n (List.ofFn widths) =
      mapParsed (fun (fields : (i : Fin n) → def_bits (widths i)) => List.ofFn fun i => List.ofFn (fields i))
        (readFields n fun i => readFixed (widths i)) := by
  funext word
  induction n generalizing word with
  | zero => simp [readKeyBlocks, readFields, mapParsed]
  | succ n ih =>
    simp only [readKeyBlocks, List.ofFn_succ, List.headD_cons, List.tail_cons, readFields,
      rawFixed_eq_readFixed, ih, mapParsed]
    cases h : readFixed (widths 0) word with
    | none => simp
    | some a =>
      rcases a with ⟨bits, tail⟩
      cases ht : readFields n (fun i => readFixed (widths i.succ)) tail <;> simp [ht]

private theorem readFixed_split {n : ℕ} {word : List Bool} {field : def_bits n} {tail : List Bool}
    (h : readFixed n word = some (field, tail)) : word = List.ofFn field ++ tail := by
  unfold readFixed at h
  dsimp only at h
  split at h
  · rename_i fit
    cases h
    rw [Cslib.BitString.ofFn_ofList]
    · exact (List.take_append_drop n word).symm
    · exact fit
  · contradiction

private theorem fixedFields_split {n : ℕ} (widths : Fin n → ℕ) (word : List Bool)
    (fields : (i : Fin n) → def_bits (widths i)) (tail : List Bool)
    (h : readFields n (fun i => readFixed (widths i)) word = some (fields, tail)) :
    word = (List.finRange n).flatMap (fun i => List.ofFn (fields i)) ++ tail := by
  induction n generalizing word with
  | zero =>
    simp only [readFields, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]
  | succ n ih =>
    unfold readFields at h
    cases h₁ : readFixed (widths 0) word with
    | none => simp [h₁] at h
    | some a =>
      rcases a with ⟨head, rest⟩
      cases h₂ : readFields n (fun i => readFixed (widths i.succ)) rest with
      | none => simp [h₁, h₂] at h
      | some a =>
        rcases a with ⟨rem, ending⟩
        simp only [h₁, h₂, bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.cases_zero, Fin.cases_succ]
        rw [List.append_assoc, ← ih _ _ _ h₂, ← readFixed_split h₁]

private theorem fixedFields_exists (n width : ℕ) (word : List Bool) (fit : n * width ≤ word.length) :
    ∃ fields tail, readFields n (fun _ => readFixed width) word = some (fields, tail) := by
  induction n generalizing word with
  | zero => exact ⟨(fun i => nomatch i), word, rfl⟩
  | succ n ih =>
    have first : width ≤ word.length := by rw [Nat.succ_mul] at fit; omega
    have remaining : n * width ≤ (word.drop width).length := by
      rw [List.length_drop, Nat.succ_mul] at *
      omega
    obtain ⟨fields, tail, htail⟩ := ih _ remaining
    let x := Cslib.BitString.ofList width (word.take width)
    refine ⟨Fin.cases x fields, tail, ?_⟩
    simp [readFields, readFixed, List.length_take, Nat.min_eq_left first, x, htail]

private theorem readWiringBlocks_eq (n width : ℕ) : readWiringBlocks n width =
    mapParsed (fun (fields : Fin n → def_bits width) => List.ofFn (List.ofFn ∘ fields))
      (readFields n fun _ => readFixed width) := by
  funext word
  cases h : readFields n (fun _ => readFixed width) word with
  | none =>
    have hFit : ¬n * width ≤ word.length := fun fit => by
      obtain ⟨fields, tail, ok⟩ := fixedFields_exists n width word fit
      simp [ok] at h
    simp [readWiringBlocks, rawFixed, mapParsed, h, hFit, List.length_take]
  | some a =>
    rcases a with ⟨fields, tail⟩
    have split := fixedFields_split (fun _ => width) word fields tail h
    simpa only [mapParsed, h, Option.map_some] using split ▸ readWiringBlocks_word fields tail

theorem readRawKeyHead_eq (C : Configuration) (I : Instance) (word : List Bool) :
    readRawKeyHead C ((I.security, I.messageWidth, I.functionCap), word) =
      mapParsed (fun (fields : C.CompiledWirings I) => List.ofFn (List.ofFn ∘ fields))
        (fun bits => do
          let (parameter, rest) ← readFixed I.word.length bits
          guard (List.ofFn parameter = I.word)
          readFields (C.shares I) (fun _ => readFixed (C.wiringWidth I)) rest) word := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold readRawKeyHead
  simp only [hI, rawFixed_eq_readFixed, readWiringBlocks_eq, mapParsed]
  cases h : readFixed I.word.length word with
  | none => simp
  | some a =>
    rcases a with ⟨parameters, rest⟩
    by_cases hEq : List.ofFn parameters = I.word <;> simp [guard, hEq]

def exactRawKeyLevelWidths (C : Configuration) (p : InstructionInput) : List ℕ :=
  List.ofFn fun t : Fin C.levels => exactRawLevelKeyWidth C p t.val

theorem computable_exactRawKeyLevelWidths (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (exactRawKeyLevelWidths C) instructionInputEncoding (encList encNat) := by
  refine (mapConst (List.finRange C.levels) (fun t _ => computable_exactRawLevelKeyWidth C valid t.val)).of_enc_eq ?_
  intro p
  simp only [exactRawKeyLevelWidths, List.finRange, List.map_ofFn]
  rfl

def rawPublicKey {C : Configuration} {I : Instance} (pk : PublicKey C I) : RawPublicKey :=
  (List.ofFn (List.ofFn ∘ pk.wirings), pk.instructions.raw, List.ofFn fun t => List.ofFn (pk.levels t))

def readRawPublicKeyPrefix (C : Configuration) (p : PrinterInput) : Option (RawPublicKey × List Bool) := do
  let (wirings, headTail) ← readRawKeyHead C p
  let (instructions, instructionTail) ← readExactInstructions C.levels headTail
  let (keys, rest) ← readKeyBlocks C.levels (exactRawKeyLevelWidths C (p.1, instructions)) instructionTail
  pure ((wirings, instructions, keys), rest)

theorem computable_readRawPublicKeyPrefix (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (readRawPublicKeyPrefix C) printerEncoding (resultEncoding rawPublicKeyEncoding) := by
  let head := encProd (encList encBits) encBits
  let instr := encProd rawInstructionsEncoding encBits
  let fields := encProd (encList encBits) encBits
  let afterHead := encProd printerEncoding head
  let afterInstr := encProd afterHead instr
  unfold readRawPublicKeyPrefix
  apply computable_bindOption (computable_readRawKeyHead C)
  apply computable_bindOption ((computable_readExactInstructions C.levels).comp (snd printerEncoding head).snd')
  have shape := (fst afterHead instr).fst'.fst'
  have r := (snd afterHead instr).fst'
  have widths := (computable_exactRawKeyLevelWidths C valid).comp (shape.prod r)
  have suffix := (snd afterHead instr).snd'
  apply computable_bindOption ((computable_readBinaryKeyBlocks C.levels).comp (widths.prod suffix))
  have headValue := (fst afterInstr fields).fst'.snd'.fst'
  have instructions := (fst afterInstr fields).snd'.fst'
  have keys := (snd afterInstr fields).fst'
  have rest := (snd afterInstr fields).snd'
  exact (optionSome _).comp ((headValue.prod (instructions.prod keys)).prod rest)

theorem readRawPublicKeyPrefix_eq (C : Configuration) (I : Instance) (word : List Bool) :
    readRawPublicKeyPrefix C ((I.security, I.messageWidth, I.functionCap), word) =
      mapParsed rawPublicKey (PublicKey.read C I) word := by
  unfold readRawPublicKeyPrefix PublicKey.read
  rw [readRawKeyHead_eq, readExactInstructions_eq]
  simp only [mapParsed]
  cases h : readFixed I.word.length word with
  | none => simp
  | some a =>
    rcases a with ⟨parameters, tail⟩
    by_cases param : List.ofFn parameters = I.word
    · simp only [bind, Option.bind_some, guard, param, ite_true, Option.pure_def]
      cases hW : readFields (C.shares I) (fun _ => readFixed (C.wiringWidth I)) tail with
      | none => simp
      | some a =>
        rcases a with ⟨wiring, tail⟩
        simp only [Option.map_some, Option.bind_some]
        cases hI : InstructionList.read C.levels tail with
        | none => simp
        | some a =>
          rcases a with ⟨instructions, tail⟩
          simp only [Option.map_some, Option.bind_some]
          have widths : exactRawKeyLevelWidths C ((I.security, I.messageWidth, I.functionCap), instructions.raw) =
              List.ofFn (fun t => quadPublicKeyLength C.pairing (C.groupIndex I)
                (instructions.firstWidth (C := C) (I := I) t) (instructions.secondWidth (C := C) (I := I) t)) := by
            unfold exactRawKeyLevelWidths
            congr 1
            funext t
            exact exactRawLevelKeyWidth_eq_native C I instructions t
          rw [widths, readKeyBlocks_eq_readFields]
          cases hK : readFields C.levels (fun t => readFixed (quadPublicKeyLength C.pairing (C.groupIndex I)
            (instructions.firstWidth (C := C) (I := I) t) (instructions.secondWidth (C := C) (I := I) t))) tail <;>
            simp [mapParsed, hK, rawPublicKey]
    · simp [guard, param]

end Obfuscation.FE1.PublicWorkNetwork

end
