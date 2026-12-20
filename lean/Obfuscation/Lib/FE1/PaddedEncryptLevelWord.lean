module

public import Obfuscation.Lib.FE1.PaddedEncryptQuadratic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.OfFn

/-!
Outside Lean: cslib-frontier's polynomial-time list maps and bit-string
concatenation, and Mathlib's list-of-function evaluation.
Checks the row-major quadratic ciphertext serialization on a supplied
first list, second list and increasing easy-position list.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def paddedQuadCipherWord (C : Configuration) (p : PaddedQuadInput)
    (first second : ℕ → ℤ) (easy : List ℕ) : List Bool :=
  let u := p.1.2.1
  (List.range 3).flatMap (fun j => List.ofFn (paddedQuadC0 C p j)) ++
  (List.range u).flatMap (fun j => List.ofFn (paddedQuadY1 C p j (first j))) ++
  (List.range 2).flatMap (fun i => easy.flatMap fun j => List.ofFn (paddedQuadY0Left C p i j (second j))) ++
  (List.range u).flatMap (fun j => (List.range 2).flatMap fun i => List.ofFn (paddedQuadY0Right C p j i (first j))) ++
  easy.flatMap (fun j => List.ofFn (paddedQuadY2 C p j (second j)))

private theorem computable_flatWords {α : Type} {enc : α ↪ List Bool}
    {xs : α → List ℕ} {read : α → ℕ → List Bool}
    (hx : ComputableInPolyTime xs enc (encList encUnary))
    (hr : ComputableInPolyTime (fun p : α × ℕ => read p.1 p.2) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun a => (xs a).flatMap (read a)) enc encBits := by
  have h := bitsFlatten (mapWithInput hx hr)
  exact h.of_enc_eq (fun a => by rw [List.flatMap_def])

private theorem computable_flatFixedWords {α : Type} {enc : α ↪ List Bool}
    (xs : List ℕ) {read : α → ℕ → List Bool}
    (hr : ∀ j ∈ xs, ComputableInPolyTime (fun p => read p j) enc encBits) :
    ComputableInPolyTime (fun a => xs.flatMap (read a)) enc encBits := by
  have h := bitsFlatten (mapConst xs hr)
  exact h.of_enc_eq (fun a => by rw [List.flatMap_def])

theorem computable_paddedQuadCipherWord {α : Type} {enc : α ↪ List Bool}
    {p : α → PaddedQuadInput} {first second : α → ℕ → ℤ} {easy : α → List ℕ}
    (C : Configuration) (valid : C.Valid)
    (hp : ComputableInPolyTime p enc paddedQuadEncoding)
    (hFirst : ComputableInPolyTime (fun a : α × ℕ => first a.1 a.2) (encProd enc encUnary) encIntBin)
    (hSecond : ComputableInPolyTime (fun a : α × ℕ => second a.1 a.2) (encProd enc encUnary) encIntBin)
    (hEasy : ComputableInPolyTime easy enc (encList encUnary)) :
    ComputableInPolyTime (fun a => paddedQuadCipherWord C (p a) (first a) (second a) (easy a)) enc encBits := by
  let pj := fst enc encUnary
  let j := snd enc encUnary
  have hU := range.comp hp.fst'.snd'.fst'
  have c0 := computable_flatFixedWords (List.range 3) (fun j _ => computable_paddedQuadC0 C valid hp (const j))
  have y1 := computable_flatWords (read := fun a j => List.ofFn (paddedQuadY1 C (p a) j (first a j)))
    hU (computable_paddedQuadY1 C valid (hp.comp pj) j hFirst)
  have y0Left := computable_flatFixedWords (List.range 2) (fun i _ =>
    computable_flatWords (read := fun a j => List.ofFn (paddedQuadY0Left C (p a) i j (second a j)))
      hEasy (computable_paddedQuadY0Left C valid (hp.comp pj) (const i) j hSecond))
  have y0Right := computable_flatWords (read := fun a j =>
    (List.range 2).flatMap fun i => List.ofFn (paddedQuadY0Right C (p a) j i (first a j)))
    hU (computable_flatFixedWords (List.range 2) (fun i _ =>
      computable_paddedQuadY0Right C valid (hp.comp pj) j (const i) hFirst))
  have y2 := computable_flatWords (read := fun a j => List.ofFn (paddedQuadY2 C (p a) j (second a j)))
    hEasy (computable_paddedQuadY2 C valid (hp.comp pj) j hSecond)
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend c0 y1) y0Left) y0Right) y2

private theorem paddedRange_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · simp

theorem paddedQuadCipherWord_eq (C : Configuration) (p : PaddedQuadInput)
    (first second : ℕ → ℤ) (omissions : Finset (Fin p.1.2.2)) :
    paddedQuadCipherWord C p first second ((PartialQuadWords.easyOrder omissions).map (fun j => j.val.val)) =
      (quadEncryptWords (quadKeyFromWord C p.1) (paddedQuadRows C p)
        (fun j => (first j.val : (paddedQuadGroup C p).Scalar)) omissions
        (fun j => (second j.val.val : (paddedQuadGroup C p).Scalar))).word := by
  simp only [paddedQuadCipherWord, PartialQuadWords.word, quadEncryptWords, paddedRange_eq_finRange,
    List.flatMap_map, Function.comp_def, paddedQuadC0_eq, paddedQuadY1_eq,
    paddedQuadY2_eq, paddedQuadY0Left_eq, paddedQuadY0Right_eq]

end Obfuscation.FE1.PublicWorkNetwork

end
