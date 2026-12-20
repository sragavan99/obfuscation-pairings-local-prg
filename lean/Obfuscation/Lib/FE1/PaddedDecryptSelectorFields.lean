module

public import Obfuscation.Lib.FE1.PaddedDecryptArithmetic
public import Obfuscation.Defs.FE1.EncodedSelector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
Outside Lean: cslib-frontier's `dropWhileWithInput`, `bitsReverse`,
`bitsPadWord`, `unary_div'` and option composition.
Checks uniform parsing of three selector share fields and exact native
agreement on every fixed-width written share.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev RawSelectorTriple := List Bool × List Bool × List Bool
abbrev RawSelectorTripleEncoding := encProd encBits (encProd encBits encBits)

def rawSelectorTriple {F : def_pairing} {κ : ℕ} (triple : SelectorEncodedTriple F κ) :
    RawSelectorTriple :=
  (List.ofFn triple.1, List.ofFn (triple.2 0), List.ofFn (triple.2 1))

def rawSelectorField (word : List Bool) : Option (List Bool) :=
  let rest := word.reverse.dropWhile Bool.not
  if rest.isEmpty then none else some rest.tail.reverse

theorem rawSelectorField_polyTime :
    ComputableInPolyTime rawSelectorField encBits (encSilentOption encBits) := by
  let rev := bitsToList.comp bitsReverse
  let rest := dropWhileWithInput (pred := fun (_ : List Bool) => Bool.not) rev
    (bool_not.comp (snd encBits encBool))
  let tail := (listTail encBool).comp rest
  let payload := bitsReverse.comp (listToBits.comp tail)
  exact ((listIsEmpty' encBool).comp rest).ite (const none) ((optionSome encBits).comp payload)

theorem rawSelectorField_eq {cap : ℕ} (word : def_bits (cap + 1)) :
    rawSelectorField (List.ofFn word) = selectorReadField word := by
  unfold rawSelectorField selectorReadField
  cases (List.ofFn word).reverse.dropWhile Bool.not <;> rfl

abbrev RawSelectorElementInput := ℕ × List Bool
abbrev RawSelectorElementInputEncoding := encProd encUnary encBits

def rawSelectorElement (p : RawSelectorElementInput) : Option (List Bool) :=
  (rawSelectorField p.2).elim none fun raw =>
    let cap := p.1 / 2
    if raw.length ≤ cap then some (paddedDecryptSlice (p.1, 0, BitString.padWord cap raw)) else none

theorem rawSelectorElement_polyTime :
    ComputableInPolyTime rawSelectorElement RawSelectorElementInputEncoding
      (encSilentOption encBits) := by
  let p := id' (encIn := RawSelectorElementInputEncoding)
  let h := id' (encIn := encProd RawSelectorElementInputEncoding encBits)
  let cap := unary_div' h.fst'.fst' (const 2)
  let padded := bitsPadWord cap h.snd'
  let sliced := paddedDecryptSlice_polyTime.comp (h.fst'.fst'.prod ((const 0).prod padded))
  exact optionElimWithInput ((rawSelectorField_polyTime).comp p.snd') (const none)
    (ite_decide (unary_le' (length_bits_comp h.snd') cap) ((optionSome encBits).comp sliced) (const none))

theorem rawSelectorElement_eq (F : def_pairing) (κ : ℕ) (side : PairingSide)
    (word : def_bits (F.elementLength side κ + 1)) :
    rawSelectorElement (F.elementLength side κ, List.ofFn word) =
      (selectorReadElement F κ side word).map List.ofFn := by
  have cap : F.elementLength side κ / 2 = (F.format κ).elementCap side := by
    change (2 * (F.format κ).elementCap side + 1) / 2 = _
    omega
  unfold rawSelectorElement selectorReadElement
  simp only [rawSelectorField_eq, cap]
  cases selectorReadField word with
  | none => rfl
  | some raw =>
    dsimp only [Option.elim]
    by_cases fits : raw.length ≤ (F.format κ).elementCap side
    · simp only [bind, Option.bind_some, fits, ite_true, Option.map_some, paddedDecryptSlice_eq]
      rfl
    · simp only [bind, Option.bind_some, fits, ite_false, Option.map_none]

theorem selectorBits_split {a b : ℕ} (word : def_bits (a + b)) :
    List.ofFn word = List.ofFn (bitsLeft word) ++ List.ofFn (bitsRight word) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (Fin.append_left (bitsLeft word) (bitsRight word) i).symm
  · exact (Fin.append_right (bitsLeft word) (bitsRight word) i).symm

theorem selectorBits_cast {a b : ℕ} (h : a = b) (word : def_bits b) :
    List.ofFn (fun i => word (Fin.cast h i)) = List.ofFn word := by
  cases h
  rfl

def rawSelectorJoin (two one₀ one₁ : Option (List Bool)) : Option RawSelectorTriple := do
  return (← two, ← one₀, ← one₁)

theorem rawSelectorJoin_polyTime {α : Type} {enc : α ↪ List Bool}
    {two one₀ one₁ : α → Option (List Bool)}
    (hTwo : ComputableInPolyTime two enc (encSilentOption encBits))
    (hOne₀ : ComputableInPolyTime one₀ enc (encSilentOption encBits))
    (hOne₁ : ComputableInPolyTime one₁ enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => rawSelectorJoin (two a) (one₀ a) (one₁ a)) enc
      (encSilentOption RawSelectorTripleEncoding) := by
  let any := bool_and' (optionIsSome hTwo) (bool_and' (optionIsSome hOne₀) (optionIsSome hOne₁))
  let h := (optionGetDWithInput hTwo (const [])).prod
    ((optionGetDWithInput hOne₀ (const [])).prod (optionGetDWithInput hOne₁ (const [])))
  apply (any.ite ((optionSome RawSelectorTripleEncoding).comp h) (const none)).of_enc_eq
  intro a
  simp only [Function.comp_apply]
  cases two a <;> cases one₀ a <;> cases one₁ a <;> rfl

abbrev RawSelectorShareInput := (ℕ × ℕ) × List Bool
abbrev RawSelectorShareInputEncoding := encProd (encProd encUnary encUnary) encBits

def rawSelectorShare (p : RawSelectorShareInput) : Option RawSelectorTriple :=
  let two := p.1.1 + 1
  let one := p.1.2 + 1
  rawSelectorJoin
    (rawSelectorElement (p.1.1, p.2.take two))
    (rawSelectorElement (p.1.2, (p.2.drop two).take one))
    (rawSelectorElement (p.1.2, (p.2.drop two).drop one))

theorem rawSelectorShare_polyTime :
    ComputableInPolyTime rawSelectorShare RawSelectorShareInputEncoding
      (encSilentOption RawSelectorTripleEncoding) := by
  let p := id' (encIn := RawSelectorShareInputEncoding)
  let two := unary_add' p.fst'.fst' (const 1)
  let one := unary_add' p.fst'.snd' (const 1)
  let rest := bitsDropWithInput p.snd' two
  exact rawSelectorJoin_polyTime
    (rawSelectorElement_polyTime.comp (p.fst'.fst'.prod (bitsTakeWithInput p.snd' two)))
    (rawSelectorElement_polyTime.comp (p.fst'.snd'.prod (bitsTakeWithInput rest one)))
    (rawSelectorElement_polyTime.comp (p.fst'.snd'.prod (bitsDropWithInput rest one)))

theorem rawSelectorShare_eq (F : def_pairing) (κ : ℕ) (word : SelectorWrittenTriple F κ) :
    rawSelectorShare ((F.elementLength .two κ, F.elementLength .one κ), List.ofFn word) =
      (selectorReadShare F κ word).map rawSelectorTriple := by
  have width : (F.elementLength .two κ + 1) +
      ((F.elementLength .one κ + 1) + (F.elementLength .one κ + 1)) = SelectorPayWidth F κ := by
    simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
    omega
  let joined : def_bits _ := fun i => word (Fin.cast width i)
  let oneFields := bitsRight joined
  have hSplit :
      List.ofFn word = List.ofFn (bitsLeft joined) ++ List.ofFn oneFields := by
    rw [← selectorBits_cast width word]
    exact selectorBits_split joined
  have left : (List.ofFn word).take (F.elementLength .two κ + 1) = List.ofFn (bitsLeft joined) := by
    rw [hSplit]
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn (bitsLeft joined)) (l₂ := List.ofFn oneFields)
  have right : (List.ofFn word).drop (F.elementLength .two κ + 1) = List.ofFn oneFields := by
    rw [hSplit]
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn (bitsLeft joined)) (l₂ := List.ofFn oneFields)
  have first : (List.ofFn oneFields).take (F.elementLength .one κ + 1) = List.ofFn (bitsLeft oneFields) := by
    rw [selectorBits_split oneFields]
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn (bitsLeft oneFields)) (l₂ := List.ofFn (bitsRight oneFields))
  have second : (List.ofFn oneFields).drop (F.elementLength .one κ + 1) = List.ofFn (bitsRight oneFields) := by
    rw [selectorBits_split oneFields]
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn (bitsLeft oneFields)) (l₂ := List.ofFn (bitsRight oneFields))
  unfold rawSelectorShare
  dsimp only
  rw [left, right, first, second, rawSelectorElement_eq, rawSelectorElement_eq, rawSelectorElement_eq]
  unfold selectorReadShare
  change rawSelectorJoin
      ((selectorReadElement F κ .two (bitsLeft joined)).map List.ofFn)
      ((selectorReadElement F κ .one (bitsLeft oneFields)).map List.ofFn)
      ((selectorReadElement F κ .one (bitsRight oneFields)).map List.ofFn) =
    (do
      let two ← selectorReadElement F κ .two (bitsLeft joined)
      let one₀ ← selectorReadElement F κ .one (bitsLeft oneFields)
      let one₁ ← selectorReadElement F κ .one (bitsRight oneFields)
      pure (two, fun i => if i = 0 then one₀ else one₁) : Option (SelectorEncodedTriple F κ)).map
       rawSelectorTriple
  cases selectorReadElement F κ .two (bitsLeft joined) <;>
    cases selectorReadElement F κ .one (bitsLeft oneFields) <;>
    cases selectorReadElement F κ .one (bitsRight oneFields) <;> rfl

end Obfuscation.FE1

end
