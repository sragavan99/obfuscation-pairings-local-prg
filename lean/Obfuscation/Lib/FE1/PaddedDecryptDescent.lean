module

public import Obfuscation.Lib.FE1.PaddedDecryptLevel
public import Obfuscation.Lib.FE1.PaddedNativeParserFunctionalKey
public import Obfuscation.Lib.FE1.PaddedDecryptCiphertextReader

/-!
Outside Lean: cslib-frontier's polynomial-time list lookup and option
composition, and Lean's array lookup and monadic list fold equations.
Checks the full descending evaluation of a parsed key and ciphertext,
given their coefficient tables, including failure in any selector or level.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

abbrev PaddedDecryptTables := List (List PaddedDecryptCoefficientMatrix)
abbrev PaddedDecryptTablesEncoding := encList (encList PaddedDecryptCoefficientEncoding)

abbrev PaddedDecryptParsed := Shape × RawFunctionalKey × RawCiphertext
abbrev PaddedDecryptParsedEncoding := encProd shapeEncoding (encProd rawFunctionalKeyEncoding rawCiphertextEncoding)

abbrev PaddedDecryptDescentInput := PaddedDecryptParsed × PaddedDecryptTables
abbrev PaddedDecryptDescentEncoding := encProd PaddedDecryptParsedEncoding PaddedDecryptTablesEncoding

abbrev PaddedDecryptDescentState := List RawRecoveredColumn × List (List Bool)
abbrev PaddedDecryptDescentStateEncoding := encProd (encList RawRecoveredColumnEncoding) (encList encBits)

abbrev PaddedDecryptDescentStep := PaddedDecryptDescentInput × PaddedDecryptDescentState
abbrev PaddedDecryptDescentStepEncoding := encProd PaddedDecryptDescentEncoding PaddedDecryptDescentStateEncoding

def paddedDecryptDescentLevelInput (t : ℕ) (p : PaddedDecryptDescentStep) :
    PaddedDecryptLevelWithCoefficients :=
  let pub := p.1.1.2.1.1
  let secret := p.1.1.2.1.2.2
  let ciphertext := p.1.1.2.2.2
  let input : PaddedDecryptLevelInput :=
    (((p.1.1.1, pub.2.1), pub.2.2.getD t []),
      (secret.getD t [], ciphertext.getD t []), p.2.1)
  (input, p.1.2.getD t [])

theorem paddedDecryptDescentLevelInput_polyTime (t : ℕ) :
    ComputableInPolyTime (paddedDecryptDescentLevelInput t) PaddedDecryptDescentStepEncoding
      PaddedDecryptLevelWithCoefficientsEncoding := by
  let p := id' (encIn := PaddedDecryptDescentStepEncoding)
  let parsed := p.fst'.fst'
  let pk := parsed.snd'.fst'.fst'
  let ins := parsed.fst'.prod pk.snd'.fst'
  let pub := listGetDWithInput pk.snd'.snd' (const t) []
  let key := listGetDWithInput parsed.snd'.fst'.snd'.snd' (const t) []
  let ct := listGetDWithInput parsed.snd'.snd'.snd' (const t) []
  let tab := listGetDWithInput p.fst'.snd' (const t) []
  exact ((ins.prod pub).prod ((key.prod ct).prod p.snd'.fst')).prod tab

def paddedDecryptDescentRecoverInput (C : Configuration) (t prev : ℕ)
    (p : PaddedDecryptDescentStep × List (List Bool)) : PaddedSelectorLevel :=
  let shape := p.1.1.1.1
  let pk := p.1.1.1.2.1.1
  let old := paddedDecryptLevelGroup C (shape, pk.2.2.getD prev [])
  let next := paddedDecryptLevelGroup C (shape, pk.2.2.getD t [])
  let selectors := (rawLevelAt pk.2.1 prev).2.2.2
  (((old, next), p.2), selectors)

theorem paddedDecryptDescentRecoverInput_polyTime (C : Configuration) (valid : C.Valid) (t prev : ℕ) :
    ComputableInPolyTime (paddedDecryptDescentRecoverInput C t prev)
      (encProd PaddedDecryptDescentStepEncoding (encList encBits)) PaddedSelectorLevelEncoding := by
  let p := id' (encIn := encProd PaddedDecryptDescentStepEncoding (encList encBits))
  let shape := p.fst'.fst'.fst'.fst'
  let pk := p.fst'.fst'.fst'.snd'.fst'.fst'
  let group (i : ℕ) := (paddedDecryptLevelGroup_polyTime C valid).comp
    (shape.prod (listGetDWithInput pk.snd'.snd' (const i) []))
  let selectors := ((computable_rawLevelAt prev).comp pk.snd'.fst').snd'.snd'.snd'
  exact (((group prev).prod (group t)).prod p.snd').prod selectors

def paddedDecryptDescentStep (C : Configuration) (t : Fin C.levels) (p : PaddedDecryptDescentStep) :
    Option PaddedDecryptDescentState := do
  let columns ← paddedDecryptLevelOutputs C t.val (paddedDecryptDescentLevelInput t.val p)
  match InstructionList.previousLevel t with
  | none => pure ([], columns)
  | some prev =>
    let recovered ← paddedRecoverLevel C.pairing (paddedDecryptDescentRecoverInput C t.val prev.val (p, columns))
    pure (recovered, [])

theorem paddedDecryptDescentStep_polyTime (C : Configuration) (valid : C.Valid) (t : Fin C.levels) :
    ComputableInPolyTime (paddedDecryptDescentStep C t) PaddedDecryptDescentStepEncoding
      (encSilentOption PaddedDecryptDescentStateEncoding) := by
  unfold paddedDecryptDescentStep
  apply WordParser.computable_bindOption ((paddedDecryptLevelOutputs_polyTime C valid t.val).comp
    (paddedDecryptDescentLevelInput_polyTime t.val))
  cases h : InstructionList.previousLevel t with
  | none =>
    exact (optionSome PaddedDecryptDescentStateEncoding).comp
      ((const []).prod (snd PaddedDecryptDescentStepEncoding (encList encBits)))
  | some prev =>
    apply WordParser.computable_bindOption ((paddedRecoverLevel_polyTime valid.2.1).comp
      (paddedDecryptDescentRecoverInput_polyTime C valid t.val prev.val))
    exact (optionSome PaddedDecryptDescentStateEncoding).comp
      ((snd (encProd PaddedDecryptDescentStepEncoding (encList encBits))
        (encList RawRecoveredColumnEncoding)).prod (const []))

def paddedDecryptDescent (C : Configuration) (p : PaddedDecryptDescentInput) : Option (List (List Bool)) :=
  (((List.finRange C.levels).reverse.foldlM (fun state t => paddedDecryptDescentStep C t (p, state))
      (([], []) : PaddedDecryptDescentState))).map Prod.snd

theorem paddedDecryptDescent_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptDescent C) PaddedDecryptDescentEncoding
      (encSilentOption (encList encBits)) := by
  have loop (ts : List (Fin C.levels)) : ComputableInPolyTime
      (fun p : PaddedDecryptDescentStep => ts.foldlM (fun state t => paddedDecryptDescentStep C t (p.1, state)) p.2)
      PaddedDecryptDescentStepEncoding (encSilentOption PaddedDecryptDescentStateEncoding) := by
    induction ts with
    | nil =>
      exact (optionSome PaddedDecryptDescentStateEncoding).comp
        (snd PaddedDecryptDescentEncoding PaddedDecryptDescentStateEncoding)
    | cons t ts ih =>
      simp only [List.foldlM_cons]
      have step := paddedDecryptDescentStep_polyTime C valid t
      let p := id' (encIn := encProd PaddedDecryptDescentStepEncoding PaddedDecryptDescentStateEncoding)
      exact WordParser.computable_bindOption step (ih.comp (p.fst'.fst'.prod p.snd'))
  let initial := (id' (encIn := PaddedDecryptDescentEncoding)).prod
    (const ([], []) (encOut := PaddedDecryptDescentStateEncoding))
  let columns := (loop (List.finRange C.levels).reverse).comp initial
  exact optionMapWithInput (f := fun _ result => result.2) columns
    (snd PaddedDecryptDescentEncoding PaddedDecryptDescentStateEncoding).snd'

section Typed

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev PaddedDecryptTypedCiphertextFields (key : FunctionalKey C I o) :=
  (t : Fin C.levels) → def_bits (PartialQuadWords.wordWidth C.pairing (C.groupIndex I)
    (key.publicKey.instructions.firstWidth (C := C) (I := I) t)
    (key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t))

def paddedDecryptTypedCiphertext (key : FunctionalKey C I o) (powerB : MatrixBWord C I)
    (fields : PaddedDecryptTypedCiphertextFields key) : Ciphertext C I key.publicKey.instructions :=
  (powerB, fun t => partialQuadFromWord C.pairing (C.groupIndex I)
    (key.publicKey.instructions.firstWidth (C := C) (I := I) t)
    (key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t) (List.ofFn (fields t)))

def paddedDecryptTypedDescentInput (key : FunctionalKey C I o) (powerB : MatrixBWord C I)
    (fields : PaddedDecryptTypedCiphertextFields key)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I)) :
    PaddedDecryptDescentInput :=
  (((I.security, I.messageWidth, I.functionCap),
    rawFunctionalKey key, (List.ofFn powerB, List.ofFn fun t => List.ofFn (fields t))),
    List.ofFn fun t => paddedDecryptTypedCoefficientTable key P data t)

abbrev PaddedDecryptNativeState (C : Configuration) (I : Instance) :=
  FunctionalKey.Recovered (C := C) (I := I) × Array (FunctionalKey.TargetWord (C := C) (I := I))

def paddedDecryptEncodeState (state : PaddedDecryptNativeState C I) : PaddedDecryptDescentState :=
  (state.1.map rawRecoveredColumn, state.2.toList.map List.ofFn)

def paddedDecryptNativeStep (key : FunctionalKey C I o) (P : PublicPlan C I)
    (data : PublicPlan.SharingData (C := C) (I := I)) (ct : Ciphertext C I key.publicKey.instructions)
    (t : Fin C.levels) (state : PaddedDecryptNativeState C I) :
    Option (PaddedDecryptNativeState C I) := do
  let pk := key.publicKey
  let columns ← key.levelOutputs P data t (ct.2 t) state.1
  match InstructionList.previousLevel t with
  | none => pure ([], columns)
  | some previous =>
    let next := (pk.quad t).group
    let recovered ← recoverLevel (pk.quad previous).group next (pk.instructions.levels previous).selectors
      (fun i => columns[i]?.getD (next.zero .target))
    pure (recovered, #[])

theorem paddedDecryptDescentLevelInput_eq (key : FunctionalKey C I o) (powerB : MatrixBWord C I)
    (fields : PaddedDecryptTypedCiphertextFields key)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I))
    (t : Fin C.levels) (state : PaddedDecryptNativeState C I) :
    paddedDecryptDescentLevelInput t.val
      (paddedDecryptTypedDescentInput key powerB fields P data, paddedDecryptEncodeState state) =
      (paddedDecryptTypedLevelInput key t (List.ofFn (fields t)) state.1,
        paddedDecryptTypedCoefficientTable key P data t) := by
  simp only [paddedDecryptDescentLevelInput, paddedDecryptTypedDescentInput, rawFunctionalKey,
    rawPublicKey, paddedDecryptEncodeState, paddedDecryptTypedLevelInput, selector_getD_ofFn, t.isLt, dite_true]

private theorem paddedDecryptLevelOutputs_length (key : FunctionalKey C I o)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I))
    (ct : Ciphertext C I key.publicKey.instructions) (t : Fin C.levels)
    (recovered : FunctionalKey.Recovered (C := C) (I := I))
    (columns : Array (FunctionalKey.TargetWord (C := C) (I := I)))
    (h : key.levelOutputs P data t (ct.2 t) recovered = some columns) :
    columns.size = key.publicKey.instructions.columns (C := C) (I := I) t := by
  unfold FunctionalKey.levelOutputs at h
  dsimp only at h
  by_cases ok : (key.publicKey.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t).toList.all
      (fun j => ((recovered.find? fun x => x.1 == j.val).map Prod.snd).isSome) = true
  · simp only [guard, ok, ite_true, bind, pure, Option.bind_some, Option.some.injEq] at h
    rw [← h]
    simp only [List.size_toArray, List.length_map, List.length_finRange]
  · simp only [guard, ok, bind] at h
    cases h

private theorem paddedDecryptPreviousColumns (key : FunctionalKey C I o) {t prev : Fin C.levels}
    (previous : InstructionList.previousLevel t = some prev) :
    ((key.publicKey.instructions.levels prev).selectors.map fun node =>
      node.outputCount C.pairing (C.groupIndex I)).sum =
      key.publicKey.instructions.columns (C := C) (I := I) t := by
  have pos : 0 < t.val := by
    unfold InstructionList.previousLevel at previous
    split at previous
    · assumption
    · cases previous
  simp only [InstructionList.columns, InstructionList.keyColumnCount, Nat.ne_of_gt pos, ite_false,
    InstructionList.incoming, previous, Option.elim_some]

private theorem paddedDecryptArrayWords {α β : Type} (words : Array α) (encode : α → β) :
    List.ofFn (fun i : Fin words.size => encode words[i.val]) = words.toList.map encode := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_ofFn, List.length_map, Array.length_toList]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]

private theorem paddedDecryptArrayWord {α : Type} (words : Array α) (i : ℕ) (fallback : α) :
    (if h : i < words.size then words[i] else fallback) = words[i]?.getD fallback := by
  by_cases h : i < words.size
  · simp only [h, dite_true, Array.getElem?_eq_getElem h, Option.getD_some]
  · simp only [h, dite_false, Array.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none]

theorem paddedDecryptDescentStep_eq (key : FunctionalKey C I o) (powerB : MatrixBWord C I)
    (fields : PaddedDecryptTypedCiphertextFields key)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I))
    (t : Fin C.levels) (state : PaddedDecryptNativeState C I) :
    paddedDecryptDescentStep C t
      (paddedDecryptTypedDescentInput key powerB fields P data, paddedDecryptEncodeState state) =
      (paddedDecryptNativeStep key P data (paddedDecryptTypedCiphertext key powerB fields) t state).map
        paddedDecryptEncodeState := by
  unfold paddedDecryptDescentStep paddedDecryptNativeStep
  rw [paddedDecryptDescentLevelInput_eq, paddedDecryptLevelOutputs_eq]
  let ct := paddedDecryptTypedCiphertext key powerB fields
  change Option.bind ((key.levelOutputs P data t (ct.2 t) state.1).map
      (fun words => words.toList.map List.ofFn)) _ =
      Option.map paddedDecryptEncodeState (Option.bind (key.levelOutputs P data t (ct.2 t) state.1) _)
  cases output : key.levelOutputs P data t (ct.2 t) state.1 with
  | none => rfl
  | some columns =>
    simp only [Option.map_some, Option.bind_some]
    cases previous : InstructionList.previousLevel t with
    | none => rfl
    | some prev =>
      unfold paddedDecryptDescentRecoverInput
      simp only [paddedDecryptTypedDescentInput, rawFunctionalKey, rawPublicKey, selector_getD_ofFn,
        t.isLt, prev.isLt, dite_true, paddedDecryptLevelGroup_eq, rawLevelAt_eq, LevelInstructions.raw]
      have fit := (paddedDecryptPreviousColumns key previous).trans
        (paddedDecryptLevelOutputs_length key P data ct t state.1 columns output).symm
      rw [← paddedDecryptArrayWords columns]
      have recoverLaw := paddedRecoverLevel_eq (key.publicKey.quad prev).group (key.publicKey.quad t).group
        (fun i : Fin columns.size => columns[i.val]) (key.publicKey.instructions.levels prev).selectors fit.le
      dsimp only at recoverLaw
      rw [recoverLaw]
      have wordLaw : (fun j => if h : j < columns.size then columns[j]
          else (key.publicKey.quad t).group.zero .target) =
          (fun j => columns[j]?.getD ((key.publicKey.quad t).group.zero .target)) :=
        funext fun j => paddedDecryptArrayWord columns j _
      rw [wordLaw]
      cases recoverLevel (key.publicKey.quad prev).group (key.publicKey.quad t).group
        (key.publicKey.instructions.levels prev).selectors
        (fun j => columns[j]?.getD ((key.publicKey.quad t).group.zero .target)) <;> rfl

theorem paddedDecryptDescent_eq (key : FunctionalKey C I o) (powerB : MatrixBWord C I)
    (fields : PaddedDecryptTypedCiphertextFields key)
    (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I)) :
    paddedDecryptDescent C (paddedDecryptTypedDescentInput key powerB fields P data) =
      (key.rootOutputs P data (paddedDecryptTypedCiphertext key powerB fields)).map
        (fun words => words.toList.map List.ofFn) := by
  let p := paddedDecryptTypedDescentInput key powerB fields P data
  let f := fun state t => paddedDecryptNativeStep key P data (paddedDecryptTypedCiphertext key powerB fields) t state
  have loop (ts : List (Fin C.levels)) (state : PaddedDecryptNativeState C I) :
      ts.foldlM (fun s t => paddedDecryptDescentStep C t (p, s)) (paddedDecryptEncodeState state) =
        (ts.foldlM f state).map paddedDecryptEncodeState := by
    induction ts generalizing state with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.foldlM_cons, bind]
      rw [paddedDecryptDescentStep_eq]
      change Option.bind ((f state t).map paddedDecryptEncodeState) _ =
        Option.map paddedDecryptEncodeState (Option.bind (f state t) _)
      cases f state t with
      | none => rfl
      | some s => exact ih s
  unfold paddedDecryptDescent FunctionalKey.rootOutputs
  change Option.map Prod.snd ((List.finRange C.levels).reverse.foldlM
      (fun s t => paddedDecryptDescentStep C t (p, s)) (paddedDecryptEncodeState (([], #[]) : PaddedDecryptNativeState C I))) =
      ((List.finRange C.levels).reverse.foldlM f ([], #[]) |>.bind
        (fun state => some state.2)).map (fun words => words.toList.map List.ofFn)
  rw [loop]
  cases (List.finRange C.levels).reverse.foldlM f ([], #[]) <;> rfl

end Typed

end Obfuscation.FE1

end
