module

public import Obfuscation.Lib.FE1.PaddedDecryptBlocks
public import Obfuscation.Lib.FE1.PaddedNativeParserCiphertext
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `idxOf`, `findWithInput`, `filterWithInput`
and Boolean and natural number composition.
Checks the exact placement of the transmitted and recovered quadratic
ciphertext words, including arbitrary omission and recovery records.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

def partialQuadFromWord (F : def_pairing) (κ u : ℕ) {v : ℕ} (omissions : Finset (Fin v))
    (field : List Bool) : PartialQuadWords F κ u v omissions :=
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let easy := PartialQuadWords.easyOrder omissions
  let rank := fun (j : EasyPosition omissions) => easy.idxOf j
  let left := 3 + u
  let right := left + 2 * easy.length
  ⟨fun i => tapeWord one (i.val * one) field,
    fun i => tapeWord one ((3 + i.val) * one) field,
    fun i j => tapeWord one ((left + i.val * easy.length + rank j) * one) field,
    fun j i => tapeWord one ((right + 2 * j.val + i.val) * one) field,
    fun j => tapeWord two ((right + 2 * u) * one + rank j * two) field⟩

theorem partialQuadWords_read_eq (F : def_pairing) (κ u : ℕ) {v : ℕ} (omissions : Finset (Fin v))
    (word : List Bool) :
    PartialQuadWords.read F κ u omissions word =
      (WordParser.readFixed (PartialQuadWords.wordWidth F κ u omissions) word).map
        (fun p => (partialQuadFromWord F κ u omissions (List.ofFn p.1), p.2)) := by
  unfold PartialQuadWords.read
  cases WordParser.readFixed (PartialQuadWords.wordWidth F κ u omissions) word <;> rfl

abbrev PaddedDecryptEasyInput := ℕ × List (Option RawProduct)
abbrev PaddedDecryptEasyEncoding := encProd encUnary (encList (encSilentOption rawProductEncoding))

def paddedDecryptEasy (p : PaddedDecryptEasyInput) : List ℕ :=
  (List.range p.1).filter fun j => !((p.2[j]?).any Option.isNone)

theorem paddedDecryptEasy_polyTime :
    ComputableInPolyTime paddedDecryptEasy PaddedDecryptEasyEncoding (encList encUnary) := by
  let h := id' (encIn := PaddedDecryptEasyEncoding)
  let p := id' (encIn := encProd PaddedDecryptEasyEncoding encUnary)
  let lookup := listGetDWithInput p.fst'.snd' p.snd' (some (false, []))
  have test := optionIsSome lookup
  apply (filterWithInput (test := fun q j => (q.2.getD j (some (false, []))).isSome)
    (range.comp h.fst') test).of_enc_eq
  intro a
  apply congrArg (encList encUnary)
  unfold paddedDecryptEasy
  apply List.filter_congr
  intro j _
  simp only [List.getD_eq_getElem?_getD]
  cases a.2[j]? with
  | none => rfl
  | some x => cases x <;> rfl

theorem paddedDecryptEasy_eq {k : ℕ} (ins : InstructionList k) (t : Fin k)
    {F : def_pairing} {κ : ℕ} :
    let v := ins.secondCount F κ t
    paddedDecryptEasy (v, (ins.levels t).raw.2.2.1) =
      (PartialQuadWords.easyOrder (ins.omitted (F := F) (κ := κ) t)).map fun j => j.val.val := by
  intro v
  unfold paddedDecryptEasy PartialQuadWords.easyOrder
  rw [← selector_finValues, List.filter_map, List.map_filterMap]
  rw [← List.filterMap_eq_filter, List.map_filterMap]
  apply List.filterMap_congr rfl
  intro j _
  have test : ((ins.levels t).raw.2.2.1[j.val]?).any Option.isNone = ins.isOmitted t j.val := by
    simp only [LevelInstructions.raw, List.getElem?_map, Array.getElem?_toList, InstructionList.isOmitted]
    cases (ins.levels t).second[j.val]? with
    | none => rfl
    | some x => cases x <;> rfl
  simp only [Function.comp_def, Option.guard, test]
  by_cases h : ins.isOmitted t j.val = true
  · have mem : j ∈ ins.omitted (F := F) (κ := κ) t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, mem, not_true_eq_false, dite_false, Option.map_none]
  · have mem : j ∉ ins.omitted (F := F) (κ := κ) t := fun m => h (Finset.mem_filter.mp m).2
    simp only [Bool.eq_false_iff.mpr h, Bool.not_false, ite_true, mem, not_false_eq_true, dite_true, Option.map_some]

theorem paddedDecryptEasy_mem {v : ℕ} (omissions : Finset (Fin v)) (j : Fin v) :
    j.val ∈ (PartialQuadWords.easyOrder omissions).map (fun i => i.val.val) ↔ j ∉ omissions := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    have typed : i.val = j := Fin.ext hi
    exact typed ▸ i.property
  · intro h
    refine ⟨⟨j, h⟩, ?_, rfl⟩
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [h]⟩

theorem paddedDecryptEasy_rank {v : ℕ} (omissions : Finset (Fin v)) (j : EasyPosition omissions) :
    ((PartialQuadWords.easyOrder omissions).map (fun i => i.val.val)).idxOf j.val.val =
      (PartialQuadWords.easyOrder omissions).idxOf j := by
  simp only [List.idxOf, List.findIdx_map, Function.comp_def]
  congr 1

abbrev PaddedDecryptCiphertextInput :=
  (PaddedDecryptGroup × (ℕ × ℕ)) × (List ℕ × List Bool) × List RawRecoveredColumn
abbrev PaddedDecryptCiphertextEncoding := encProd
  (encProd PaddedDecryptGroupEncoding (encProd encUnary encUnary))
  (encProd (encProd (encList encUnary) encBits) (encList RawRecoveredColumnEncoding))

def paddedDecryptFindRecovered (p : PaddedDecryptCiphertextInput) (j : ℕ) :
    Option RawSelectorTriple :=
  (p.2.2.find? fun x => x.1 == j).map Prod.snd

theorem paddedDecryptFindRecovered_polyTime :
    ComputableInPolyTime (fun p : PaddedDecryptCiphertextInput × ℕ => paddedDecryptFindRecovered p.1 p.2)
      (encProd PaddedDecryptCiphertextEncoding encUnary) (encSilentOption RawSelectorTripleEncoding) := by
  let encIn := encProd PaddedDecryptCiphertextEncoding encUnary
  let p := id' (encIn := encIn)
  let q := id' (encIn := encProd encIn RawRecoveredColumnEncoding)
  let test := decide_eq' q.snd'.fst' (unary_to_binary.comp q.fst'.snd')
  have hFind := findWithInput
    (test := fun (a : PaddedDecryptCiphertextInput × ℕ) x => decide (x.1 = a.2))
    p.fst'.snd'.snd' test
  refine (optionMapWithInput (f := fun _ x => x.2) hFind
    (snd encIn RawRecoveredColumnEncoding).snd').of_enc_eq fun p => congrArg _ ?_
  unfold paddedDecryptFindRecovered
  congr 1

theorem paddedDecryptFindRecovered_eq {F : def_pairing} {κ : ℕ} (group : PaddedDecryptGroup)
    (dims : ℕ × ℕ) (easy : List ℕ) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) (j : ℕ) :
    paddedDecryptFindRecovered ((group, dims), (easy, word), recovered.map rawRecoveredColumn) j =
      ((recovered.find? fun x => x.1 == j).map Prod.snd).map rawSelectorTriple := by
  simp only [paddedDecryptFindRecovered, List.find?_map, Option.map_map, Function.comp_def,
    rawRecoveredColumn]

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

def paddedDecryptRecovered (F : def_pairing) (p : PaddedDecryptCiphertextInput) (j : ℕ) :
    RawSelectorTriple :=
  let G := p.1.1
  let one := paddedDecryptZero F .one G
  let two := paddedDecryptZero F .two G
  (paddedDecryptFindRecovered p j).getD (two, one, one)

theorem paddedDecryptRecovered_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptCiphertextInput × ℕ => paddedDecryptRecovered F p.1 p.2)
      (encProd PaddedDecryptCiphertextEncoding encUnary) RawSelectorTripleEncoding := by
  let p := id' (encIn := encProd PaddedDecryptCiphertextEncoding encUnary)
  let zero (s : PairingSide) := (paddedDecryptZero_polyTime valid s).comp p.fst'.fst'.fst'
  exact optionGetDWithInput paddedDecryptFindRecovered_polyTime ((zero .two).prod ((zero .one).prod (zero .one)))

theorem paddedDecryptRecovered_eq {κ : ℕ} (G : EncodedGroup F κ)
    (dims : ℕ × ℕ) (easy : List ℕ) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) (j : ℕ) :
    paddedDecryptRecovered F ((G.paddedDecryptGroup, dims), (easy, word), recovered.map rawRecoveredColumn) j =
      rawSelectorTriple (((recovered.find? fun x => x.1 == j).map Prod.snd).getD
        (G.zero .two, fun _ => G.zero .one)) := by
  unfold paddedDecryptRecovered
  simp only [paddedDecryptFindRecovered_eq, paddedDecryptZero_eq]
  cases recovered.find? (fun x => x.1 == j) <;> rfl

def paddedDecryptCiphertextLeft (F : def_pairing) (p : PaddedDecryptCiphertextInput) (i j : ℕ) :
    List Bool :=
  let easy := p.2.1.1
  let rank := easy.idxOf j
  let width := F.elementLength .one p.1.1.1
  if rank < easy.length then
    paddedDecryptSlice (width, (3 + p.1.2.1 + i * easy.length + rank) * width, p.2.1.2)
  else
    let entry := paddedDecryptRecovered F p j
    if i = 0 then entry.2.1 else entry.2.2

def paddedDecryptCiphertextTwo (F : def_pairing) (p : PaddedDecryptCiphertextInput) (j : ℕ) :
    List Bool :=
  let easy := p.2.1.1
  let rank := easy.idxOf j
  let one := F.elementLength .one p.1.1.1
  let two := F.elementLength .two p.1.1.1
  if rank < easy.length then
    paddedDecryptSlice (two, (3 + p.1.2.1 + 2 * easy.length + 2 * p.1.2.1) * one + rank * two, p.2.1.2)
  else
    (paddedDecryptRecovered F p j).1

theorem paddedDecryptCiphertextLeft_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptCiphertextInput × ℕ × ℕ =>
      paddedDecryptCiphertextLeft F p.1 p.2.1 p.2.2)
      (encProd PaddedDecryptCiphertextEncoding (encProd encUnary encUnary)) encBits := by
  let p := id' (encIn := encProd PaddedDecryptCiphertextEncoding (encProd encUnary encUnary))
  let i := p.snd'.fst'
  let j := p.snd'.snd'
  let easy := p.fst'.snd'.fst'.fst'
  let rank := (idxOf encUnary).comp (easy.prod j)
  let n := (length_list encUnary).comp easy
  let width := ((computable_pairingWidths valid).2.2 .one).comp p.fst'.fst'.fst'.fst'
  let start := unary_mul' (unary_add' (unary_add' (unary_add' (const 3) p.fst'.fst'.snd'.fst')
    (unary_mul' i n)) rank) width
  let transmitted := paddedDecryptSlice_polyTime.comp (width.prod (start.prod p.fst'.snd'.fst'.snd'))
  let received := (paddedDecryptRecovered_polyTime valid).comp (p.fst'.prod j)
  exact ite_decide (unary_lt' rank n) transmitted
    (ite_decide (decide_eq' i (const 0)) received.snd'.fst' received.snd'.snd')

theorem paddedDecryptCiphertextTwo_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptCiphertextInput × ℕ =>
      paddedDecryptCiphertextTwo F p.1 p.2)
      (encProd PaddedDecryptCiphertextEncoding encUnary) encBits := by
  let p := id' (encIn := encProd PaddedDecryptCiphertextEncoding encUnary)
  let easy := p.fst'.snd'.fst'.fst'
  let rank := (idxOf encUnary).comp (easy.prod p.snd')
  let n := (length_list encUnary).comp easy
  let u := p.fst'.fst'.snd'.fst'
  let width (s : PairingSide) := ((computable_pairingWidths valid).2.2 s).comp p.fst'.fst'.fst'.fst'
  let origin := unary_add' (unary_add' (unary_add' (const 3) u) (unary_mul' (const 2) n)) (unary_mul' (const 2) u)
  let start := unary_add' (unary_mul' origin (width .one)) (unary_mul' rank (width .two))
  let transmitted := paddedDecryptSlice_polyTime.comp ((width .two).prod (start.prod p.fst'.snd'.fst'.snd'))
  exact ite_decide (unary_lt' rank n) transmitted (paddedDecryptRecovered_polyTime valid).fst'

def paddedDecryptCtInput {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) : PaddedDecryptCiphertextInput :=
  ((G.paddedDecryptGroup, (u, v)),
    ((PartialQuadWords.easyOrder omissions).map (fun j => j.val.val), word),
    recovered.map rawRecoveredColumn)

def paddedDecryptCompleted {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) : QuadEncodedCiphertext F κ u v :=
  (partialQuadFromWord F κ u omissions word).complete fun j _ =>
    ((recovered.find? fun x => x.1 == j.val).map Prod.snd).getD (G.zero .two, fun _ => G.zero .one)

theorem paddedDecryptCiphertextLeft_eq {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) (i : Fin 2) (j : Fin v) :
    paddedDecryptCiphertextLeft F (paddedDecryptCtInput (u := u) G omissions word recovered) i.val j.val =
      List.ofFn ((paddedDecryptCompleted (u := u) G omissions word recovered).y₀ (.inl (i, j))) := by
  unfold paddedDecryptCiphertextLeft paddedDecryptCtInput
  dsimp only
  simp only [List.idxOf_lt_length_iff, paddedDecryptEasy_mem]
  simp only [paddedDecryptCompleted, PartialQuadWords.complete, List.length_map]
  by_cases miss : j ∈ omissions
  · simp only [miss, not_true_eq_false, ite_false, dite_true]
    rw [paddedDecryptRecovered_eq G]
    by_cases hi : i.val = 0
    · have h : i = 0 := Fin.ext hi
      subst i
      rfl
    · have h : i = 1 := Fin.ext (by omega)
      subst i
      rfl
  · simp only [miss, not_false_eq_true, ite_true, dite_false, paddedDecryptSlice_eq]
    rw [paddedDecryptEasy_rank omissions ⟨j, miss⟩]
    rfl

theorem paddedDecryptCiphertextTwo_eq {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) (j : Fin v) :
    paddedDecryptCiphertextTwo F (paddedDecryptCtInput (u := u) G omissions word recovered) j.val =
      List.ofFn ((paddedDecryptCompleted (u := u) G omissions word recovered).y₂ j) := by
  unfold paddedDecryptCiphertextTwo paddedDecryptCtInput
  dsimp only
  simp only [List.idxOf_lt_length_iff, paddedDecryptEasy_mem]
  simp only [paddedDecryptCompleted, PartialQuadWords.complete, List.length_map]
  by_cases miss : j ∈ omissions
  · simp only [miss, not_true_eq_false, ite_false, dite_true]
    rw [paddedDecryptRecovered_eq G]
    rfl
  · simp only [miss, not_false_eq_true, ite_true, dite_false, paddedDecryptSlice_eq]
    rw [paddedDecryptEasy_rank omissions ⟨j, miss⟩]
    rfl

end Obfuscation.FE1

end
