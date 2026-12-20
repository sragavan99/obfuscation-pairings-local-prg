module

public import Obfuscation.Lib.FE1.PaddedDecryptGroup
public import Obfuscation.Defs.FE1.WordParser
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Outside Lean: cslib-frontier's `foldlWith_inv`, `evalOutputs`,
`length_encProd`, `bitsTakeWithInput`, `bitsDropWithInput`, `bitsReplicate`,
and the Boolean equality and signed cast machine laws.
Checks uniform word slicing, group sums, generator multiples and encoded
bit tests, including their exact native decryption semantics.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedDecryptSliceInput := ℕ × ℕ × List Bool
abbrev PaddedDecryptSliceInputEncoding := encProd encUnary (encProd encUnary encBits)

@[expose] def paddedDecryptSlice (p : PaddedDecryptSliceInput) : List Bool :=
  ((p.2.2.drop p.2.1) ++ List.replicate p.1 false).take p.1

theorem paddedDecryptSlice_polyTime :
    ComputableInPolyTime paddedDecryptSlice PaddedDecryptSliceInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptSliceInputEncoding)
  exact bitsTakeWithInput (ComputableInPolyTime.bitsAppend (bitsDropWithInput h.snd'.snd' h.snd'.fst')
    ((bitsReplicate false).comp h.fst')) h.fst'

theorem paddedDecryptSlice_eq (width start : ℕ) (word : List Bool) :
    paddedDecryptSlice (width, start, word) = List.ofFn (tapeWord width start word) := by
  apply List.ext_getElem
  · simp [paddedDecryptSlice]
  · intro i hi hj
    simp only [paddedDecryptSlice, List.getElem_take, List.getElem_ofFn, tapeWord, BitString.ofList]
    by_cases h : i < (word.drop start).length
    · rw [List.getElem_append_left h]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      simp only [List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none]

abbrev PaddedDecryptSumInput := PaddedDecryptGroup × List (List Bool)
abbrev PaddedDecryptSumInputEncoding := encProd PaddedDecryptGroupEncoding (encList encBits)

@[expose] def paddedDecryptSum (F : def_pairing) (side : PairingSide) (p : PaddedDecryptSumInput) : List Bool :=
  p.2.foldl (fun acc word => paddedDecryptAdd F side (p.1, acc, word)) (paddedDecryptZero F side p.1)

private theorem code_output_length {u v : ℕ} (c : def_circuit u v) (word : List Bool) :
    (Complexity.evalCircuitOutputs c.code word).length = v := by
  simp only [Complexity.evalCircuitOutputs, Circuits.evalOutputs, List.length_map, Circuit.code, List.length_ofFn]

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

theorem paddedDecryptSum_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptSum F s) PaddedDecryptSumInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptSumInputEncoding)
  let arg := encProd PaddedDecryptGroupEncoding encBits
  let width := (computable_pairingWidths valid).2.2 s |>.comp h.fst'.fst'
  let init := (paddedDecryptZero_polyTime valid s).comp h.fst'
  let p := fst arg encBits
  let next := (paddedDecryptAdd_polyTime valid s).comp (p.fst'.prod (p.snd'.prod (snd arg encBits)))
  refine foldlWith_inv (step := fun g acc a => paddedDecryptAdd F s (g, acc, a)) h.fst' h.snd' init next
    (fun p acc => acc.length = F.elementLength s p.1.1) ?_ ?_ width.polyBounded ?_
  · intro p
    exact code_output_length _ _
  · intro p acc a _ _
    exact code_output_length _ _
  · intro p acc h
    simpa only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply] using h.le

theorem paddedDecryptSum_eq {κ : ℕ} (G : EncodedGroup F κ) (s : PairingSide) (words : List (G.Word s)) :
    paddedDecryptSum F s (G.paddedDecryptGroup, words.map List.ofFn) = List.ofFn (G.sum s words) := by
  have fold (words : List (G.Word s)) (acc : G.Word s) :
      (words.map List.ofFn).foldl (fun x y => paddedDecryptAdd F s (G.paddedDecryptGroup, x, y)) (List.ofFn acc) =
        List.ofFn (words.foldl (G.add s) acc) := by
    induction words generalizing acc with
    | nil => rfl
    | cons a words ih => simpa only [List.map_cons, List.foldl_cons, paddedDecryptAdd_eq] using ih (G.add s acc a)
  simp only [paddedDecryptSum, EncodedGroup.sum, paddedDecryptZero_eq, fold]

abbrev PaddedDecryptBracketInput := PaddedDecryptGroup × ℤ
abbrev PaddedDecryptBracketInputEncoding := encProd PaddedDecryptGroupEncoding encIntBin

@[expose] def paddedDecryptBracket (F : def_pairing) (s : PairingSide) (p : PaddedDecryptBracketInput) : List Bool :=
  paddedDecryptSmul F s (p.1, p.2, paddedDecryptGenerator F s p.1)

theorem paddedDecryptBracket_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptBracket F s) PaddedDecryptBracketInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptBracketInputEncoding)
  exact (paddedDecryptSmul_polyTime valid s).comp
    (h.fst'.prod (h.snd'.prod ((paddedDecryptGenerator_polyTime valid s).comp h.fst')))

theorem paddedDecryptBracket_eq {κ : ℕ} (G : EncodedGroup F κ) (s : PairingSide) (z : ℤ) :
    paddedDecryptBracket F s (G.paddedDecryptGroup, z) = List.ofFn (G.bracket s (z : G.Scalar)) := by
  simp only [paddedDecryptBracket, paddedDecryptGenerator_eq, paddedDecryptSmul_eq, EncodedGroup.bracket]

@[expose] def paddedDecryptReadBit (F : def_pairing) (p : PaddedDecryptUnary) : Bool :=
  if p.2 = paddedDecryptZero F .target p.1 then false
  else decide (p.2 = paddedDecryptGenerator F .target p.1)

theorem paddedDecryptReadBit_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptReadBit F) PaddedDecryptUnaryEncoding encBool := by
  let h := id' (encIn := PaddedDecryptUnaryEncoding)
  let zero := (paddedDecryptZero_polyTime valid .target).comp h.fst'
  let gen := (paddedDecryptGenerator_polyTime valid .target).comp h.fst'
  exact ite_decide (decide_eq' h.snd' zero) (const false) (decide_eq' h.snd' gen)

theorem paddedDecryptReadBit_eq {κ : ℕ} (G : EncodedGroup F κ) (word : G.Word .target) :
    paddedDecryptReadBit F (G.paddedDecryptGroup, List.ofFn word) = G.readBit word := by
  simp only [paddedDecryptReadBit, paddedDecryptZero_eq, paddedDecryptGenerator_eq, EncodedGroup.readBit,
    List.ofFn_inj]

end Obfuscation.FE1

end
