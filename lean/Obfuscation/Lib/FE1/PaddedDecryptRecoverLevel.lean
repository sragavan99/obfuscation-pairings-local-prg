module

public import Obfuscation.Lib.FE1.PaddedDecryptSelectorColumns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Foundations.Data.List.Blocks

/-!
Outside Lean: cslib-frontier's `List.flatMap_range_mul`,
`mapWithInput`, `allWithInput`, and list and option composition laws.
Checks exact runtime selector recovery for every instruction in a level
and the output-column bound that pays for its enumeration.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

private theorem paddedMapM_eq {α : Type} (xs : List (Option α)) (default : α) :
    (if xs.all Option.isSome then some (xs.map fun x => x.getD default) else none) =
      xs.mapM id := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => rfl
    | some a =>
      cases test : tail.all Option.isSome <;>
        simp only [List.all_cons, List.map_cons, Option.isSome_some, Bool.true_and, test,
          Bool.false_eq_true, ite_false, ite_true, Option.getD_some, List.mapM_cons, id_eq, bind,
          Option.bind_some, Option.pure_def] at ih ⊢
      · simp only [← ih, Option.bind_none]
      · simp only [← ih, Option.bind_some]

theorem paddedDecryptMapM_polyTime {α β γ : Type}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {xs : α → List β} {f : α → β → Option γ}
    (hs : ComputableInPolyTime xs enc (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2) (encProd enc encB) (encSilentOption encC))
    (default : γ) :
    ComputableInPolyTime (fun a => (xs a).mapM (f a)) enc (encSilentOption (encList encC)) := by
  let option := encSilentOption encC
  let values := mapWithInput (encB := option) (f := f) hs hf
  let all := allWithInput (test := fun _ x => x.isSome) values (optionIsSome (snd enc option))
  let get := optionGetDWithInput (value := id) (id' (encIn := option)) (const default)
  let output := (optionSome (encList encC)).comp ((map get).comp values)
  refine (all.ite output (const none)).of_enc_eq fun a => congrArg _ ?_
  simpa only [List.mapM_map, Function.comp_def, id_eq] using (paddedMapM_eq ((xs a).map (f a)) default).symm

abbrev RawRecoveredColumn := ℕ × RawSelectorTriple
abbrev RawRecoveredColumnEncoding := encProd encNat RawSelectorTripleEncoding

def rawRecoveredColumn {F : def_pairing} {κ : ℕ} (column : ℕ × SelectorEncodedTriple F κ) :
    RawRecoveredColumn :=
  (column.1, rawSelectorTriple column.2)

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

def paddedSelectorRecoveryAt (F : def_pairing) (p : PaddedSelectorTripleInput) :
    Option RawRecoveredColumn :=
  (paddedSelectorRecoverAt F p).map fun triple => (p.1.2.2.getD p.2 0, triple)

theorem paddedSelectorRecoveryAt_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorRecoveryAt F) PaddedSelectorTripleInputEncoding
      (encSilentOption RawRecoveredColumnEncoding) := by
  let p := id' (encIn := encProd PaddedSelectorTripleInputEncoding RawSelectorTripleEncoding)
  exact optionMapWithInput (f := fun q triple => (q.1.2.2.getD q.2 0, triple))
    (paddedSelectorRecoverAt_polyTime valid)
    ((listGetD_binary (encA := encNat) 0 p.fst'.fst'.snd'.snd' p.fst'.snd').prod p.snd')

def paddedSelectorRecoverNode (F : def_pairing) (p : PaddedSelectorNode) :
    Option (List RawRecoveredColumn) :=
  (List.range (paddedSelectorTriples p)).mapM fun j => paddedSelectorRecoveryAt F (p, j)

theorem paddedSelectorRecoverNode_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedSelectorRecoverNode F) PaddedSelectorNodeEncoding
      (encSilentOption (encList RawRecoveredColumnEncoding)) :=
  paddedDecryptMapM_polyTime (f := fun p j => paddedSelectorRecoveryAt F (p, j))
    (range_binary.comp paddedSelectorTriples_polyTime) (paddedSelectorRecoveryAt_polyTime valid)
    (0, [], [], [])

private theorem selectorTripleRange (g m : ℕ) :
    (selectorTripleOrder (List.finRange g) (List.finRange m)).map
      (fun pair => pair.1.val * m + pair.2.val) = List.range (g * m) := by
  unfold selectorTripleOrder
  rw [← List.flatMap_range_mul, ← selector_finValues g, List.flatMap_map, List.map_flatMap]
  congr 1
  funext i
  rw [← selector_finValues m, List.map_map, List.map_map]
  rfl

private theorem selectorColumns_ge {κ n : ℕ} (S : SelectionInstructions)
    (fit : S.outputCount F κ ≤ n) :
    S.triples ≤ n ∧ (0 < S.triples → S.digitBase ≤ n) := by
  have d : 0 < S.digitBase := Nat.two_pow_pos _
  have l : 0 < 2 * SelectorPayloadLength F κ :=
    Nat.mul_pos (by decide) (by unfold SelectorPayloadLength selectorPayloadLength Bilinear.payloadLength; omega)
  have first := Nat.le_mul_of_pos_left S.triples l
  have sq : 0 < S.digitBase ^ 2 := Nat.pow_pos d
  have out : (2 * SelectorPayloadLength F κ * S.triples) * S.digitBase ^ 2 = S.outputCount F κ := rfl
  have triple := (first.trans (Nat.le_mul_of_pos_right _ sq)).trans (out.le.trans fit)
  refine ⟨triple, fun h => ?_⟩
  have dSq : S.digitBase ≤ S.digitBase ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ d
  exact (dSq.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos l h))).trans (out.le.trans fit)

private theorem paddedMapM_pack {α β γ : Type} (xs : List α) (f : α → Option β) (pack : β → γ) :
    (xs.mapM f).map (List.map pack) = xs.mapM (fun x => (f x).map pack) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp only [List.mapM_cons, hx, bind, Option.bind_none, Option.map_none]
    | some a =>
      simp only [List.mapM_cons, hx, ih.symm, bind, Option.bind_some, Option.map_some, Option.pure_def]
      cases xs.mapM f <;> rfl

def selectRecoveredNative {κ : ℕ} (old next : EncodedGroup F κ)
    (column : ℕ → next.Word .target) (S : SelectionInstructions)
    (pair : Fin S.grids × Fin S.matchings) : Option (ℕ × SelectorEncodedTriple F κ) := do
  let (_, triple) ← selectorRecoverEncoded old next S.matchingCap
    (fun guess bit component => column (S.outputColumn pair guess bit component))
  pure (S.position pair.1 pair.2, triple)

theorem paddedSelectorRecoverNode_eq {κ n : ℕ} (old next : EncodedGroup F κ)
    (columns : Fin n → next.Word .target) (S : SelectionInstructions)
    (fit : S.outputCount F κ ≤ n) :
    let p := (((old.paddedDecryptGroup, next.paddedDecryptGroup),
      List.ofFn fun j => List.ofFn (columns j)), S.raw)
    let col := fun j => if h : j < n then columns ⟨j, h⟩ else next.zero .target
    paddedSelectorRecoverNode F p =
      ((selectorTripleOrder (List.finRange S.grids) (List.finRange S.matchings)).mapM
        (selectRecoveredNative old next col S)).map (List.map rawRecoveredColumn) := by
  intro p col
  have bounds := selectorColumns_ge (F := F) (κ := κ) S fit
  have triples : paddedSelectorTriples p = S.triples := by
    simpa only [p, paddedSelectorTriples, SelectionInstructions.raw, List.getD_cons_zero,
      List.getD_cons_succ, List.length_ofFn, SelectionInstructions.triples] using Nat.min_eq_right bounds.1
  unfold paddedSelectorRecoverNode
  rw [triples, SelectionInstructions.triples, ← selectorTripleRange, List.mapM_map, paddedMapM_pack]
  congr 1
  funext pair
  have active : 0 < S.triples := Nat.mul_pos (Nat.zero_lt_of_lt pair.1.isLt)
    (Nat.zero_lt_of_lt pair.2.isLt)
  have guesses := paddedSelectorGuesses_eq old next columns S (bounds.2 active) pair
  unfold paddedSelectorRecoveryAt paddedSelectorRecoverAt
  simp only [Function.comp_def]
  rw [guesses]
  have recovery := rawSelectorRecover_eq old next
    (fun guess bit component => col (S.outputColumn pair guess bit component))
  change Option.map _ (rawSelectorRecover F ((old.paddedDecryptGroup, next.paddedDecryptGroup), _)) = _
  rw [recovery]
  have position : S.raw.2.getD (pair.1.val * S.matchings + pair.2.val) 0 =
      S.position pair.1 pair.2 := by
    simp only [SelectionInstructions.raw, SelectionInstructions.position, List.getD_eq_getElem?_getD,
      Array.getElem?_toList]
  unfold selectRecoveredNative
  change (Option.map
    (fun triple => (S.raw.2.getD (pair.1.val * S.matchings + pair.2.val) 0, triple)) _) = _
  rw [position]
  cases selectorRecoverEncoded old next S.matchingCap
    (fun guess bit component => col (S.outputColumn pair guess bit component)) <;> rfl

abbrev PaddedSelectorLevel := PaddedSelectorColumns × List RawSelector
abbrev PaddedSelectorLevelEncoding := encProd PaddedSelectorColumnsEncoding (encList rawSelectorEncoding)

def paddedRecoverLevel (F : def_pairing) (p : PaddedSelectorLevel) : Option (List RawRecoveredColumn) :=
  ((p.2.mapM fun S => paddedSelectorRecoverNode F (p.1, S))).map List.flatten

theorem paddedRecoverLevel_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedRecoverLevel F) PaddedSelectorLevelEncoding
      (encSilentOption (encList RawRecoveredColumnEncoding)) := by
  let encOut := encList RawRecoveredColumnEncoding
  let p := id' (encIn := encProd PaddedSelectorLevelEncoding rawSelectorEncoding)
  have each : ComputableInPolyTime
      (fun q : PaddedSelectorLevel × RawSelector => paddedSelectorRecoverNode F (q.1.1, q.2))
      (encProd PaddedSelectorLevelEncoding rawSelectorEncoding) (encSilentOption encOut) :=
    (paddedSelectorRecoverNode_polyTime valid).comp (p.fst'.fst'.prod p.snd')
  let input := id' (encIn := PaddedSelectorLevelEncoding)
  have all : ComputableInPolyTime
      (fun q : PaddedSelectorLevel => q.2.mapM fun S => paddedSelectorRecoverNode F (q.1, S))
      PaddedSelectorLevelEncoding (encSilentOption (encList encOut)) :=
    paddedDecryptMapM_polyTime (enc := PaddedSelectorLevelEncoding) (encB := rawSelectorEncoding)
      (encC := encOut) (f := fun (q : PaddedSelectorLevel) (S : RawSelector) => paddedSelectorRecoverNode F (q.1, S))
      input.snd' each []
  exact optionMapWithInput (f := fun _ xs => xs.flatten) all
    ((flatten RawRecoveredColumnEncoding).comp (snd PaddedSelectorLevelEncoding (encList encOut)))

private theorem paddedMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem paddedRecoverLevel_eq {κ n : ℕ} (old next : EncodedGroup F κ)
    (columns : Fin n → next.Word .target) (S : List SelectionInstructions)
    (fit : (S.map fun s => s.outputCount F κ).sum ≤ n) :
    let col := fun j => if h : j < n then columns ⟨j, h⟩ else next.zero .target
    paddedRecoverLevel F (((old.paddedDecryptGroup, next.paddedDecryptGroup),
      List.ofFn fun j => List.ofFn (columns j)), S.map SelectionInstructions.raw) =
      (recoverLevel old next S col).map (List.map rawRecoveredColumn) := by
  intro col
  let f := fun s => (selectorTripleOrder (List.finRange s.grids) (List.finRange s.matchings)).mapM
    (selectRecoveredNative old next col s)
  have each (s : SelectionInstructions) (h : s ∈ S) :
      paddedSelectorRecoverNode F (((old.paddedDecryptGroup, next.paddedDecryptGroup),
        List.ofFn fun j => List.ofFn (columns j)), s.raw) = (f s).map (List.map rawRecoveredColumn) :=
    paddedSelectorRecoverNode_eq old next columns s
      ((List.le_sum_of_mem (List.mem_map_of_mem h)).trans fit)
  unfold paddedRecoverLevel recoverLevel
  dsimp only
  rw [List.mapM_map]
  simp only [Function.comp_def]
  rw [paddedMapM_congr S _ (fun s => (f s).map (List.map rawRecoveredColumn))
    (fun s hs => each s hs), ← paddedMapM_pack]
  change Option.map List.flatten (Option.map (List.map (List.map rawRecoveredColumn)) (S.mapM f)) =
    Option.map (List.map rawRecoveredColumn) (do let recovered ← S.mapM f; pure recovered.flatten)
  cases S.mapM f <;> simp only [Option.map_none, Option.map_some, bind, Option.bind_some, Option.bind_none,
    Option.pure_def, List.map_flatten]

end Obfuscation.FE1

end
