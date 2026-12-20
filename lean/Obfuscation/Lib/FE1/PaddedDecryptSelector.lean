module

public import Obfuscation.Lib.FE1.PaddedDecryptSelectorFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Outside Lean: cslib-frontier's `findWithInput`, `allWithInput`,
`mapToBitsWithInput`, `optionElimWithInput` and encoded word comparison.
Checks exact polynomial-time selection of the first pair of zero flags,
validation of the surviving payload and recombination in the old group.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev RawSelectorGuessWords := List (List Bool × List Bool)
abbrev RawSelectorGuessWordsEncoding := encList (encProd encBits encBits)
abbrev RawSelectorRecoveryInput := (PaddedDecryptGroup × PaddedDecryptGroup) × List RawSelectorGuessWords
abbrev RawSelectorRecoveryInputEncoding :=
  encProd (encProd PaddedDecryptGroupEncoding PaddedDecryptGroupEncoding) (encList RawSelectorGuessWordsEncoding)

def rawSelectorGuessWords {F : def_pairing} {κ r : ℕ} (words : SelectorTargetWords F κ r)
    (guess : SelectorGuess r) : RawSelectorGuessWords :=
  List.ofFn fun bit => (List.ofFn (words guess bit 0), List.ofFn (words guess bit 1))

def rawSelectorZeroFlag (zero : List Bool) (words : RawSelectorGuessWords) : Bool :=
  let flag := words.headD ([], [])
  decide (flag.1 = zero ∧ flag.2 = zero)

theorem rawSelectorZeroFlag_polyTime :
    ComputableInPolyTime (fun p : List Bool × RawSelectorGuessWords => rawSelectorZeroFlag p.1 p.2)
      (encProd encBits RawSelectorGuessWordsEncoding) encBool := by
  let h := id' (encIn := encProd encBits RawSelectorGuessWordsEncoding)
  let flag := listHeadDWithInput h.snd' (const ([], []))
  exact bool_and' (decide_eq' flag.fst' h.fst') (decide_eq' flag.snd' h.fst')

def rawSelectorMultiply (F : def_pairing) (old : PaddedDecryptGroup) (hi lo : RawSelectorTriple) :
    RawSelectorTriple :=
  (paddedDecryptAdd F .two (old, hi.1, lo.1),
   paddedDecryptAdd F .one (old, hi.2.1, lo.2.1),
   paddedDecryptAdd F .one (old, hi.2.2, lo.2.2))

theorem rawSelectorMultiply_eq {F : def_pairing} {κ : ℕ} (old : EncodedGroup F κ)
    (hi lo : SelectorEncodedTriple F κ) :
    rawSelectorMultiply F old.paddedDecryptGroup (rawSelectorTriple hi) (rawSelectorTriple lo) =
      rawSelectorTriple (selectorMultiplyShares F κ old.description hi lo) := by
  simp only [rawSelectorMultiply, rawSelectorTriple, paddedDecryptAdd_eq]
  rfl

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

theorem rawSelectorMultiply_polyTime {α : Type} {enc : α ↪ List Bool}
    {g : α → PaddedDecryptGroup} {hi lo : α → RawSelectorTriple}
    (valid : P.Valid) (hg : ComputableInPolyTime g enc PaddedDecryptGroupEncoding)
    (hhi : ComputableInPolyTime hi enc RawSelectorTripleEncoding)
    (hlo : ComputableInPolyTime lo enc RawSelectorTripleEncoding) :
    ComputableInPolyTime (fun a => rawSelectorMultiply F (g a) (hi a) (lo a)) enc RawSelectorTripleEncoding :=
  ((paddedDecryptAdd_polyTime valid .two).comp (hg.prod (hhi.fst'.prod hlo.fst'))).prod
    (((paddedDecryptAdd_polyTime valid .one).comp (hg.prod (hhi.snd'.fst'.prod hlo.snd'.fst'))).prod
     ((paddedDecryptAdd_polyTime valid .one).comp (hg.prod (hhi.snd'.snd'.prod hlo.snd'.snd'))))

def rawSelectorReadPayload (F : def_pairing) (old : PaddedDecryptGroup) (bits : List Bool) :
    Option RawSelectorTriple :=
  let widths := (F.elementLength .two old.1, F.elementLength .one old.1)
  let payWidth := SelectorPayWidth F old.1
  let hi := rawSelectorShare (widths, (bits.drop 1).take payWidth)
  let lo := rawSelectorShare (widths, (bits.drop 1).drop payWidth)
  if hi.isSome && lo.isSome then
    some (rawSelectorMultiply F old (hi.getD ([], [], [])) (lo.getD ([], [], [])))
  else none

theorem rawSelectorReadPayload_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptGroup × List Bool => rawSelectorReadPayload F p.1 p.2)
      (encProd PaddedDecryptGroupEncoding encBits) (encSilentOption RawSelectorTripleEncoding) := by
  let h := id' (encIn := encProd PaddedDecryptGroupEncoding encBits)
  let len := computable_pairingWidths valid |>.2.2
  let two := (len .two).comp h.fst'.fst'
  let one := (len .one).comp h.fst'.fst'
  let pay := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  let tail := bitsDropWithInput h.snd' (const 1)
  let hi := rawSelectorShare_polyTime.comp ((two.prod one).prod (bitsTakeWithInput tail pay))
  let lo := rawSelectorShare_polyTime.comp ((two.prod one).prod (bitsDropWithInput tail pay))
  let result := rawSelectorMultiply_polyTime valid h.fst'
    (optionGetDWithInput hi (const ([], [], []))) (optionGetDWithInput lo (const ([], [], [])))
  exact (bool_and' (optionIsSome hi) (optionIsSome lo)).ite
    ((optionSome RawSelectorTripleEncoding).comp result) (const none)

private theorem ofFn_headD {α : Type} {n : ℕ} (f : Fin (n + 1) → α) (d : α) :
    (List.ofFn f).headD d = f 0 := by
  rw [List.ofFn_succ]
  rfl

theorem rawSelectorReadPayload_eq {κ : ℕ} (old : EncodedGroup F κ)
    (payload : def_bits (1 + (SelectorPayWidth F κ + SelectorPayWidth F κ))) :
    rawSelectorReadPayload F old.paddedDecryptGroup (List.ofFn payload) =
      (do
        let hi ← selectorReadShare F κ (bitsLeft (bitsRight payload))
        let lo ← selectorReadShare F κ (bitsRight (bitsRight payload))
        pure (rawSelectorTriple (selectorMultiplyShares F κ old.description hi lo)) :
        Option RawSelectorTriple) := by
  let body := bitsRight payload
  have split := selectorBits_split payload
  have tail : (List.ofFn payload).drop 1 = List.ofFn body := by
    rw [split]
    have head : List.ofFn (bitsLeft payload) = [payload 0] := by rw [List.ofFn_succ]; rfl
    rw [head]
    rfl
  have take : (List.ofFn body).take (SelectorPayWidth F κ) = List.ofFn (bitsLeft body) := by
    rw [selectorBits_split body]
    simpa only [List.length_ofFn] using
      List.take_left (l₁ := List.ofFn (bitsLeft body)) (l₂ := List.ofFn (bitsRight body))
  have drop : (List.ofFn body).drop (SelectorPayWidth F κ) = List.ofFn (bitsRight body) := by
    rw [selectorBits_split body]
    simpa only [List.length_ofFn] using
      List.drop_left (l₁ := List.ofFn (bitsLeft body)) (l₂ := List.ofFn (bitsRight body))
  unfold rawSelectorReadPayload
  change (let hi := rawSelectorShare ((F.elementLength .two κ, F.elementLength .one κ),
      ((List.ofFn payload).drop 1).take (SelectorPayWidth F κ))
    let lo := rawSelectorShare ((F.elementLength .two κ, F.elementLength .one κ),
      ((List.ofFn payload).drop 1).drop (SelectorPayWidth F κ))
    if hi.isSome && lo.isSome then some (rawSelectorMultiply F old.paddedDecryptGroup
      (hi.getD ([], [], [])) (lo.getD ([], [], []))) else none) = _
  rw [tail, take, drop, rawSelectorShare_eq, rawSelectorShare_eq]
  cases selectorReadShare F κ (bitsLeft body) <;> cases selectorReadShare F κ (bitsRight body) <;>
    simp only [Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, Option.getD_some,
      bind, Option.bind_none, Option.bind_some, Option.pure_def, rawSelectorMultiply_eq]

def rawSelectorPayload (F : def_pairing) (groups : PaddedDecryptGroup × PaddedDecryptGroup)
    (words : RawSelectorGuessWords) : Option RawSelectorTriple :=
  let zero := paddedDecryptZero F .target groups.2
  let one := paddedDecryptGenerator F .target groups.2
  if words.all (fun bit => decide (bit.1 = zero ∨ bit.1 = one)) then
    rawSelectorReadPayload F groups.1 (words.map (fun bit => paddedDecryptReadBit F (groups.2, bit.1)))
  else none

theorem rawSelectorPayload_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : (PaddedDecryptGroup × PaddedDecryptGroup) × RawSelectorGuessWords =>
      rawSelectorPayload F p.1 p.2)
      (encProd (encProd PaddedDecryptGroupEncoding PaddedDecryptGroupEncoding) RawSelectorGuessWordsEncoding)
      (encSilentOption RawSelectorTripleEncoding) := by
  let input := encProd (encProd PaddedDecryptGroupEncoding PaddedDecryptGroupEncoding) RawSelectorGuessWordsEncoding
  let h := id' (encIn := input)
  let p := id' (encIn := encProd input (encProd encBits encBits))
  let zero := (paddedDecryptZero_polyTime valid .target).comp p.fst'.fst'.snd'
  let one := (paddedDecryptGenerator_polyTime valid .target).comp p.fst'.fst'.snd'
  let all := allWithInput (test := fun q bit => decide (bit.1 = paddedDecryptZero F .target q.1.2 ∨
    bit.1 = paddedDecryptGenerator F .target q.1.2)) h.snd' (bool_or' (decide_eq' p.snd'.fst' zero) (decide_eq' p.snd'.fst' one))
  let bits := mapToBitsWithInput (f := fun q bit => paddedDecryptReadBit F (q.1.2, bit.1)) h.snd' ((paddedDecryptReadBit_polyTime valid).comp
    (p.fst'.fst'.snd'.prod p.snd'.fst'))
  let checked := (rawSelectorReadPayload_polyTime valid).comp (h.fst'.fst'.prod bits)
  exact (all.ite checked (const none)).of_enc_eq fun p => by
    simp only [Function.comp_apply, rawSelectorPayload]

def rawSelectorRecover (F : def_pairing) (p : RawSelectorRecoveryInput) : Option RawSelectorTriple :=
  let flag := rawSelectorZeroFlag (paddedDecryptZero F .target p.1.2)
  (p.2.find? flag).elim none (rawSelectorPayload F p.1)

theorem rawSelectorRecover_polyTime (valid : P.Valid) :
    ComputableInPolyTime (rawSelectorRecover F) RawSelectorRecoveryInputEncoding
      (encSilentOption RawSelectorTripleEncoding) := by
  let h := id' (encIn := RawSelectorRecoveryInputEncoding)
  let p := id' (encIn := encProd RawSelectorRecoveryInputEncoding RawSelectorGuessWordsEncoding)
  let zero := (paddedDecryptZero_polyTime valid .target).comp p.fst'.fst'.snd'
  have test : ComputableInPolyTime (fun q : RawSelectorRecoveryInput × RawSelectorGuessWords =>
      rawSelectorZeroFlag (paddedDecryptZero F .target q.1.1.2) q.2)
      (encProd RawSelectorRecoveryInputEncoding RawSelectorGuessWordsEncoding) encBool :=
    rawSelectorZeroFlag_polyTime.comp (zero.prod p.snd')
  let find := findWithInput (test := fun (q : RawSelectorRecoveryInput) row =>
    rawSelectorZeroFlag (paddedDecryptZero F .target q.1.2) row) h.snd' test
  exact optionElimWithInput find (const none)
    ((rawSelectorPayload_polyTime valid).comp (p.fst'.fst'.prod p.snd'))

theorem rawSelectorRecover_eq {κ r : ℕ} (old next : EncodedGroup F κ)
    (words : SelectorTargetWords F κ r) :
    rawSelectorRecover F ((old.paddedDecryptGroup, next.paddedDecryptGroup),
        (selectorGuessOrder r).map (rawSelectorGuessWords words)) =
      (selectorRecoverEncoded old next r words).map (rawSelectorTriple ∘ Prod.snd) := by
  have flag (g : SelectorGuess r) :
      rawSelectorZeroFlag (List.ofFn (next.zero .target)) (rawSelectorGuessWords words g) =
        decide (words g (selectorFlagBit F κ) 0 = next.zero .target ∧
          words g (selectorFlagBit F κ) 1 = next.zero .target) := by
    have head : (rawSelectorGuessWords words g).headD ([], []) =
        (List.ofFn (words g (selectorFlagBit F κ) 0), List.ofFn (words g (selectorFlagBit F κ) 1)) := by
      unfold rawSelectorGuessWords
      exact ofFn_headD (n := SelectorPayloadLength F κ - 1)
        (fun bit : SelectorPayloadBit F κ => (List.ofFn (words g bit 0), List.ofFn (words g bit 1))) ([], [])
    simp only [rawSelectorZeroFlag, head, List.ofFn_inj]
  unfold rawSelectorRecover selectorRecoverEncoded selectorRecoverShares selectorFindZeroFlag
  simp only [paddedDecryptZero_eq, List.find?_map, Function.comp_def, flag]
  cases h : (selectorGuessOrder r).find? (fun g =>
      decide (words g (selectorFlagBit F κ) 0 = next.zero .target ∧
        words g (selectorFlagBit F κ) 1 = next.zero .target)) with
  | none => rfl
  | some g =>
    simp only [Option.map_some, Option.elim, bind, Option.bind_some]
    unfold rawSelectorPayload
    simp only [rawSelectorGuessWords, paddedDecryptZero_eq, paddedDecryptGenerator_eq]
    rw [List.ofFn_eq_map, List.all_map]
    simp only [Function.comp_def, List.ofFn_inj]
    by_cases valid : (List.finRange (SelectorPayloadLength F κ)).all
        (fun bit => decide (words g bit 0 = next.zero .target ∨ words g bit 0 = next.generator .target)) = true
    · simp only [valid, ite_true]
      rw [List.map_map, ← List.ofFn_eq_map]
      simp only [Function.comp_def, paddedDecryptReadBit_eq]
      have width : 1 + (SelectorPayWidth F κ + SelectorPayWidth F κ) = SelectorPayloadLength F κ := by
        simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength, selectorPayWidth, Bilinear.payloadLength]
        omega
      let payload := fun i => next.readBit (words g i 0)
      rw [← selectorBits_cast width payload, rawSelectorReadPayload_eq]
      cases selectorReadShare F κ (bitsLeft (bitsRight (fun i => payload (Fin.cast width i)))) <;>
        cases selectorReadShare F κ (bitsRight (bitsRight (fun i => payload (Fin.cast width i)))) <;> rfl
    · simp only [valid, Bool.false_eq_true, ite_false, Option.bind_none, Option.map_none]

end Obfuscation.FE1

end
