module

public import Obfuscation.Lib.FE1.PaddedDecryptSelector
public import Obfuscation.Lib.FE1.PaddedNativeParserWidths
public import Obfuscation.Defs.FE1.Decrypt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: cslib-frontier's `binary_min_unary'`, `listGetD_binary`,
`flatMapWithInput`, `mapWithInput`, and Lean's list enumerations.
Checks exact selector column addressing and bounded enumeration over the
previous level's grids, matching slots and guesses.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

abbrev PaddedSelectorColumns := (PaddedDecryptGroup × PaddedDecryptGroup) × List (List Bool)
abbrev PaddedSelectorColumnsEncoding :=
  encProd (encProd PaddedDecryptGroupEncoding PaddedDecryptGroupEncoding) (encList encBits)

abbrev PaddedSelectorNode := PaddedSelectorColumns × RawSelector
abbrev PaddedSelectorNodeEncoding := encProd PaddedSelectorColumnsEncoding rawSelectorEncoding

def paddedSelectorDigitBase (p : PaddedSelectorNode) : ℕ :=
  min p.1.2.length (Bilinear.digitBase (p.2.1.getD 1 0))

theorem paddedSelectorDigitBase_polyTime :
    ComputableInPolyTime paddedSelectorDigitBase PaddedSelectorNodeEncoding encUnary := by
  let h := id' (encIn := PaddedSelectorNodeEncoding)
  exact binary_min_unary' ((length_list encBits).comp h.fst'.snd')
    (computable_exactDigitBase.comp (listGetD_binary 0 h.snd'.fst' (const 1)))

def paddedSelectorTriples (p : PaddedSelectorNode) : ℕ :=
  min p.1.2.length (p.2.1.getD 2 0 * p.2.1.getD 3 0)

theorem paddedSelectorTriples_polyTime :
    ComputableInPolyTime paddedSelectorTriples PaddedSelectorNodeEncoding encUnary := by
  let h := id' (encIn := PaddedSelectorNodeEncoding)
  exact binary_min_unary' ((length_list encBits).comp h.fst'.snd')
    (binary_mul' (listGetD_binary 0 h.snd'.fst' (const 2)) (listGetD_binary 0 h.snd'.fst' (const 3)))

def paddedSelectorPayloadLength (F : def_pairing) (p : PaddedSelectorNode) : ℕ :=
  SelectorPayloadLength F p.1.1.2.1

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

theorem paddedSelectorPayloadLength_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorPayloadLength F) PaddedSelectorNodeEncoding encUnary := by
  let h := id' (encIn := PaddedSelectorNodeEncoding)
  let k := h.fst'.fst'.snd'.fst'
  let one := ((computable_pairingWidths valid).2.2 .one).comp k
  let two := ((computable_pairingWidths valid).2.2 .two).comp k
  let pay := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  exact unary_add' (const 1) (unary_mul' (const 2) pay)

theorem paddedDecryptLookup_polyTime {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {entries : α → List β} {index : α → ℕ} {fallback : α → β}
    (hs : ComputableInPolyTime entries enc (encList encB))
    (hi : ComputableInPolyTime index enc encNat)
    (hf : ComputableInPolyTime fallback enc encB) :
    ComputableInPolyTime (fun a => (entries a).getD (index a) (fallback a)) enc encB := by
  let someEntry := (map (f := some) (optionSome encB)).comp hs
  let lookup := listGetD_binary (encA := encSilentOption encB) none someEntry hi
  refine (optionGetDWithInput lookup hf).of_enc_eq fun a => congrArg encB ?_
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (entries a)[index a]? <;> rfl

abbrev PaddedSelectorAddress := PaddedSelectorNode × (ℕ × ℕ × ℕ) × ℕ
abbrev PaddedSelectorAddressEncoding := encProd PaddedSelectorNodeEncoding
  (encProd (encProd encNat (encProd encNat encNat)) encNat)

def paddedSelectorAddress (F : def_pairing) (p : PaddedSelectorAddress) (component : ℕ) : ℕ :=
  let D := Bilinear.digitBase (p.1.2.1.getD 1 0)
  let (triple, high, low) := p.2.1
  let L := paddedSelectorPayloadLength F p.1
  let atGuess := (triple * D + high) * D + low
  p.1.2.1.getD 7 0 + (atGuess * L + p.2.2) * 2 + component

theorem paddedSelectorAddress_polyTime (valid : P.Valid) (component : ℕ) :
    ComputableInPolyTime (fun p => paddedSelectorAddress F p component)
      PaddedSelectorAddressEncoding encNat := by
  let h := id' (encIn := PaddedSelectorAddressEncoding)
  let get (i : ℕ) := listGetD_binary (encA := encNat) 0 h.fst'.snd'.fst' (const i)
  let D := computable_exactDigitBase.comp (get 1)
  let L := unary_to_binary.comp ((paddedSelectorPayloadLength_polyTime valid).comp h.fst')
  let triple := h.snd'.fst'.fst'
  let high := h.snd'.fst'.snd'.fst'
  let low := h.snd'.fst'.snd'.snd'
  let guess := binary_add' (binary_mul' (binary_add' (binary_mul' triple D) high) D) low
  let bit := binary_add' (binary_mul' guess L) h.snd'.snd'
  exact binary_add' (binary_add' (get 7) (binary_mul' bit (const 2))) (const component)

def paddedSelectorBitWords (F : def_pairing) (p : PaddedSelectorAddress) : List Bool × List Bool :=
  let fallback := paddedDecryptZero F .target p.1.1.1.2
  (p.1.1.2.getD (paddedSelectorAddress F p 0) fallback,
   p.1.1.2.getD (paddedSelectorAddress F p 1) fallback)

theorem paddedSelectorBitWords_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorBitWords F) PaddedSelectorAddressEncoding (encProd encBits encBits) := by
  let h := id' (encIn := PaddedSelectorAddressEncoding)
  let fallback := (paddedDecryptZero_polyTime valid .target).comp h.fst'.fst'.fst'.snd'
  exact (paddedDecryptLookup_polyTime h.fst'.fst'.snd' (paddedSelectorAddress_polyTime valid 0) fallback).prod
    (paddedDecryptLookup_polyTime h.fst'.fst'.snd' (paddedSelectorAddress_polyTime valid 1) fallback)

abbrev PaddedSelectorGuess := PaddedSelectorNode × (ℕ × ℕ × ℕ)
abbrev PaddedSelectorGuessEncoding := encProd PaddedSelectorNodeEncoding (encProd encNat (encProd encNat encNat))

def paddedSelectorGuess (F : def_pairing) (p : PaddedSelectorGuess) : RawSelectorGuessWords :=
  (List.range (paddedSelectorPayloadLength F p.1)).map fun bit => paddedSelectorBitWords F (p.1, p.2, bit)

theorem paddedSelectorGuess_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorGuess F) PaddedSelectorGuessEncoding RawSelectorGuessWordsEncoding := by
  let h := id' (encIn := PaddedSelectorGuessEncoding)
  let output := (range_binary).comp ((paddedSelectorPayloadLength_polyTime valid).comp h.fst')
  let p := id' (encIn := encProd PaddedSelectorGuessEncoding encNat)
  exact mapWithInput (f := fun q bit => paddedSelectorBitWords F (q.1, q.2, bit)) output
    ((paddedSelectorBitWords_polyTime valid).comp (p.fst'.fst'.prod (p.fst'.snd'.prod p.snd')))

abbrev PaddedSelectorTripleInput := PaddedSelectorNode × ℕ
abbrev PaddedSelectorTripleInputEncoding := encProd PaddedSelectorNodeEncoding encNat

def paddedSelectorHigh (F : def_pairing) (p : PaddedSelectorTripleInput × ℕ) :
    List RawSelectorGuessWords :=
  (List.range (paddedSelectorDigitBase p.1.1)).map fun low =>
    paddedSelectorGuess F (p.1.1, p.1.2, p.2, low)

theorem paddedSelectorHigh_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorHigh F) (encProd PaddedSelectorTripleInputEncoding encNat)
      (encList RawSelectorGuessWordsEncoding) := by
  let input := encProd PaddedSelectorTripleInputEncoding encNat
  let h := id' (encIn := input)
  let lows := range_binary.comp (paddedSelectorDigitBase_polyTime.comp h.fst'.fst')
  let p := id' (encIn := encProd input encNat)
  exact mapWithInput (f := fun q low => paddedSelectorGuess F (q.1.1, q.1.2, q.2, low)) lows
    ((paddedSelectorGuess_polyTime valid).comp
      (p.fst'.fst'.fst'.prod (p.fst'.fst'.snd'.prod (p.fst'.snd'.prod p.snd'))))

def paddedSelectorGuesses (F : def_pairing) (p : PaddedSelectorTripleInput) :
    List RawSelectorGuessWords :=
  (List.range (paddedSelectorDigitBase p.1)).flatMap fun high => paddedSelectorHigh F (p, high)

theorem paddedSelectorGuesses_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorGuesses F) PaddedSelectorTripleInputEncoding
      (encList RawSelectorGuessWordsEncoding) := by
  let h := id' (encIn := PaddedSelectorTripleInputEncoding)
  let highs := range_binary.comp (paddedSelectorDigitBase_polyTime.comp h.fst')
  exact flatMapWithInput (f := fun q high => paddedSelectorHigh F (q, high)) highs
    (paddedSelectorHigh_polyTime valid)

def paddedSelectorRecoverAt (F : def_pairing) (p : PaddedSelectorTripleInput) : Option RawSelectorTriple :=
  rawSelectorRecover F (p.1.1.1, paddedSelectorGuesses F p)

theorem paddedSelectorRecoverAt_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorRecoverAt F) PaddedSelectorTripleInputEncoding
      (encSilentOption RawSelectorTripleEncoding) := by
  let h := id' (encIn := PaddedSelectorTripleInputEncoding)
  exact (rawSelectorRecover_polyTime valid).comp
    (h.fst'.fst'.fst'.prod (paddedSelectorGuesses_polyTime valid))

theorem selector_finValues (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  exact (List.ofFn_eq_map).symm.trans (Routing.ofFn_val_eq_range n)

theorem selector_getD_ofFn {α : Type} {n : ℕ} (value : Fin n → α) (index : ℕ) (fallback : α) :
    (List.ofFn value).getD index fallback =
      if fit : index < n then value ⟨index, fit⟩ else fallback := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases fit : index < n
  · have h : index < (List.ofFn value).length := by simpa using fit
    simp only [fit, dite_true, List.getElem?_eq_getElem h, List.getElem_ofFn, Option.getD_some]
  · have h : (List.ofFn value).length ≤ index := by simpa using Nat.le_of_not_gt fit
    simp only [fit, dite_false, List.getElem?_eq_none h, Option.getD_none]

theorem paddedSelectorGuesses_eq {κ n : ℕ} (old next : EncodedGroup F κ)
    (columns : Fin n → next.Word .target) (S : SelectionInstructions)
    (base_lt : S.digitBase ≤ n) (pair : Fin S.grids × Fin S.matchings) :
    let p := (((old.paddedDecryptGroup, next.paddedDecryptGroup),
      List.ofFn fun j => List.ofFn (columns j)), S.raw)
    let col := fun j => if h : j < n then columns ⟨j, h⟩ else next.zero .target
    paddedSelectorGuesses F (p, pair.1.val * S.matchings + pair.2.val) =
      (selectorGuessOrder S.matchingCap).map (rawSelectorGuessWords
        (fun guess bit component => col (S.outputColumn pair guess bit component))) := by
  intro p col
  have base : paddedSelectorDigitBase p = S.digitBase := by
    simpa only [p, paddedSelectorDigitBase, SelectionInstructions.raw, List.getD_cons_zero,
      List.getD_cons_succ, List.length_ofFn] using Nat.min_eq_right base_lt
  have look (j : ℕ) :
      p.1.2.getD j (paddedDecryptZero F .target p.1.1.2) = List.ofFn (col j) := by
    simp only [p, paddedDecryptZero_eq, selector_getD_ofFn, col]
    split <;> rfl
  unfold paddedSelectorGuesses paddedSelectorHigh selectorGuessOrder
  dsimp only
  rw [base, ← selector_finValues]
  simp only [List.map_flatMap, List.flatMap_map]
  congr 1
  funext high
  simp only [List.map_map, Function.comp_def]
  congr 1
  funext low
  unfold paddedSelectorGuess rawSelectorGuessWords
  change (List.range (SelectorPayloadLength F κ)).map _ = _
  rw [← selector_finValues, List.map_map, List.ofFn_eq_map]
  congr 1
  funext bit
  simp only [Function.comp_def, paddedSelectorBitWords, look]
  rfl

end Obfuscation.FE1

end
