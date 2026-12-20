module

public import Obfuscation.Defs.FE1.EncodedQuad
import Obfuscation.Lib.FE1.PublicWorkQuadFields
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks the plan-independent extraction of the surviving ciphertext fields
from each complete quadratic ciphertext word.
Outside Lean: Lean's list slicing and finite enumeration laws, Mathlib's
finite product indexing, and cslib-frontier's bit slicing and list
concatenation composition rules.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Cslib.BitString

def terminalSlice (word : List Bool) (start width : ℕ) : List Bool :=
  (word.drop start).take width

theorem terminalSlice_ofFn {n width : ℕ} (word : def_bits n) (start : ℕ)
    (pos : Fin width → Fin n) (address : ∀ i, (pos i).val = start + i.val) :
    terminalSlice (List.ofFn word) start width = List.ofFn (word ∘ pos) := by
  have fits : width ≤ n - start := by
    by_cases h : width = 0
    · simp only [h, Nat.zero_le]
    · have last : width - 1 < width := Nat.sub_lt (Nat.zero_lt_of_ne_zero h) (by decide)
      have bound := (pos ⟨width - 1, last⟩).isLt
      rw [address] at bound
      change start + (width - 1) < n at bound
      omega
  unfold terminalSlice
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left fits]
  · intro i hi hj
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
    congr 1
    apply Fin.ext
    exact (address ⟨i, by simpa only [List.length_ofFn] using hj⟩).symm

theorem terminalSlice_polyTime {A : Type} {enc : A ↪ List Bool} {word : A → List Bool} {start width : A → ℕ}
    (hWord : ComputableInPolyTime word enc encBits)
    (hStart : ComputableInPolyTime start enc encUnary) (hWidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun a => terminalSlice (word a) (start a) (width a)) enc encBits :=
  bitsTakeWithInput (bitsDropWithInput hWord hStart) hWidth

def terminalSentWord (one two u v : ℕ) (easy : List ℕ) (word : List Bool) : List Bool :=
  let start := 3 * one + u * one
  (List.range 3).flatMap (fun i => terminalSlice word (i * one) one) ++
    (List.range u).flatMap (fun i => terminalSlice word (3 * one + i * one) one) ++
    (List.range 2).flatMap (fun i => easy.flatMap fun j => terminalSlice word (start + (i * v + j) * one) one) ++
    (List.range u).flatMap (fun i => (List.range 2).flatMap fun j =>
      terminalSlice word (start + (2 * v + (i * 2 + j)) * one) one) ++
    easy.flatMap (fun j => terminalSlice word (start + (2 * v + 2 * u) * one + j * two) two)

/-- Compose the live slice addresses over countable, unary-encoded ranges. -/
theorem terminalSentWord_polyTime {A : Type} {enc : A ↪ List Bool}
    {one two u v : A → ℕ} {easy : A → List ℕ} {word : A → List Bool}
    (hOne : ComputableInPolyTime one enc encUnary) (hTwo : ComputableInPolyTime two enc encUnary)
    (hU : ComputableInPolyTime u enc encUnary) (hV : ComputableInPolyTime v enc encUnary)
    (hEasy : ComputableInPolyTime easy enc (encList encUnary))
    (hWord : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => terminalSentWord (one a) (two a) (u a) (v a) (easy a) (word a)) enc encBits := by
  let source := fst enc encUnary
  let outer := snd enc encUnary
  let source₂ := fst (encProd enc encUnary) encUnary
  let inner := snd (encProd enc encUnary) encUnary
  have first := unary_mul' (const 3) hOne
  have start := unary_add' first (unary_mul' hU hOne)
  have right := unary_mul' (const 2) hV
  have finish := unary_add' start (unary_mul' (unary_add' right (unary_mul' (const 2) hU)) hOne)
  have c₀ := flatMapToBitsWithInput
    (f := fun a i => terminalSlice (word a) (i * one a) (one a)) (const (List.range 3))
    (terminalSlice_polyTime (hWord.comp source) (unary_mul' outer (hOne.comp source)) (hOne.comp source))
  have y₁ := flatMapToBitsWithInput
    (f := fun a i => terminalSlice (word a) (3 * one a + i * one a) (one a))
    (range.comp hU)
    (terminalSlice_polyTime (hWord.comp source)
      (unary_add' (first.comp source) (unary_mul' outer (hOne.comp source))) (hOne.comp source))
  have leftAt := unary_add' (start.comp (source.comp source₂)) (unary_mul'
    (unary_add' (unary_mul' (outer.comp source₂) (hV.comp (source.comp source₂))) inner)
    (hOne.comp (source.comp source₂)))
  have leftColumn := flatMapToBitsWithInput
    (f := fun (a : A × ℕ) j => terminalSlice (word a.1)
      (3 * one a.1 + u a.1 * one a.1 + (a.2 * v a.1 + j) * one a.1) (one a.1))
    (hEasy.comp source) (terminalSlice_polyTime (hWord.comp (source.comp source₂)) leftAt
      (hOne.comp (source.comp source₂)))
  have y₀Left := flatMapToBitsWithInput
    (f := fun a i => (easy a).flatMap fun j =>
      terminalSlice (word a) (3 * one a + u a * one a + (i * v a + j) * one a) (one a))
    (const (List.range 2)) leftColumn
  have rightAt := unary_add' (start.comp (source.comp source₂)) (unary_mul'
    (unary_add' (right.comp (source.comp source₂)) (unary_add' (unary_mul' (outer.comp source₂) (const 2)) inner))
    (hOne.comp (source.comp source₂)))
  have rightColumn := flatMapToBitsWithInput
    (f := fun (a : A × ℕ) j => terminalSlice (word a.1)
      (3 * one a.1 + u a.1 * one a.1 + (2 * v a.1 + (a.2 * 2 + j)) * one a.1) (one a.1))
    (const (List.range 2)) (terminalSlice_polyTime (hWord.comp (source.comp source₂)) rightAt
      (hOne.comp (source.comp source₂)))
  have y₀Right := flatMapToBitsWithInput
    (f := fun a i => (List.range 2).flatMap fun j =>
      terminalSlice (word a) (3 * one a + u a * one a + (2 * v a + (i * 2 + j)) * one a) (one a))
    (range.comp hU) rightColumn
  have y₂ := flatMapToBitsWithInput
    (f := fun a j => terminalSlice (word a)
      (3 * one a + u a * one a + (2 * v a + 2 * u a) * one a + j * two a) (two a))
    hEasy (terminalSlice_polyTime (hWord.comp source)
      (unary_add' (finish.comp source) (unary_mul' outer (hTwo.comp source))) (hTwo.comp source))
  exact (((c₀.bitsAppend y₁).bitsAppend y₀Left).bitsAppend y₀Right).bitsAppend y₂

private theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  simp

set_option maxHeartbeats 600000 in
theorem terminalSentWord_eq {F : def_pairing} {κ u v : ℕ} (omissions : Finset (Fin v))
    (word : def_bits (quadCiphertextLength F κ u v)) :
    terminalSentWord (F.elementLength .one κ) (F.elementLength .two κ) u v
      ((PartialQuadWords.easyOrder omissions).map fun j => j.val.val) (List.ofFn word) =
      (PartialQuadWords.erase (quadSplitCiphertext word) omissions).word := by
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let tail := Fin.natAdd (m := u * one + ((2 * v + 2 * u) * one + v * two)) (3 * one)
  let tail₂ := tail ∘ Fin.natAdd (u * one)
  let c₀ (i : Fin 3) (j : Fin one) :=
    Fin.castAdd (u * one + ((2 * v + 2 * u) * one + v * two)) (finProdFinEquiv (i, j))
  let y₁ (i : Fin u) (j : Fin one) :=
    tail (Fin.castAdd ((2 * v + 2 * u) * one + v * two) (finProdFinEquiv (i, j)))
  let y₀ (i : QuadStackIndex u v) (j : Fin one) :=
    tail₂ (Fin.castAdd (v * two) (finProdFinEquiv (quadStackIndexEquiv u v i, j)))
  let y₂ (i : Fin v) (j : Fin two) :=
    tail₂ (Fin.natAdd ((2 * v + 2 * u) * one) (finProdFinEquiv (i, j)))
  have hc (i : Fin 3) :
      terminalSlice (List.ofFn word) (i.val * one) one = List.ofFn (word ∘ c₀ i) :=
    terminalSlice_ofFn word _ _ fun j => by
      simp only [c₀, Fin.val_castAdd, finProdFinEquiv_apply_val]
      ring
  have h₁ (i : Fin u) :
      terminalSlice (List.ofFn word) (3 * one + i.val * one) one = List.ofFn (word ∘ y₁ i) := by
    apply terminalSlice_ofFn
    intro j
    simp only [y₁, tail, Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val]
    ring
  have hl (i : Fin 2) (j : Fin v) :
      terminalSlice (List.ofFn word) (3 * one + u * one + (i.val * v + j.val) * one) one =
        List.ofFn (word ∘ y₀ (.inl (i, j))) := by
    apply terminalSlice_ofFn
    intro h
    simp only [y₀, tail₂, tail, Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd,
      finProdFinEquiv_apply_val, quadStackIndexEquiv_left_val]
    ring
  have hr (i : Fin u) (j : Fin 2) :
      terminalSlice (List.ofFn word) (3 * one + u * one + (2 * v + (i.val * 2 + j.val)) * one) one =
        List.ofFn (word ∘ y₀ (.inr (i, j))) := by
    apply terminalSlice_ofFn
    intro h
    simp only [y₀, tail₂, tail, Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd,
      finProdFinEquiv_apply_val, quadStackIndexEquiv_right_val]
    ring
  have h₂ (j : Fin v) :
      terminalSlice (List.ofFn word) (3 * one + u * one + (2 * v + 2 * u) * one + j.val * two) two =
        List.ofFn (word ∘ y₂ j) := by
    apply terminalSlice_ofFn
    intro i
    simp only [y₂, tail₂, tail, Function.comp_apply, Fin.val_natAdd, finProdFinEquiv_apply_val]
    ring
  change terminalSentWord one two u v _ _ = _
  simp only [terminalSentWord, range_eq_finRange, List.flatMap_map, Function.comp_def, hc, h₁, hl, hr, h₂]
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
