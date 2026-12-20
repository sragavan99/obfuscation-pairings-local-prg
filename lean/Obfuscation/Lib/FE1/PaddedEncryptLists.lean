module

public import Obfuscation.Lib.FE1.PaddedEncryptPointers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time list lookup, bounded maps,
arithmetic and option elimination.
Checks the first and second native encryption lists, including the root
share selector, omitted entries and the exact out-of-range defaults.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

def paddedScalarBit (b : Bool) : ℤ := if b then 1 else 0

theorem computable_paddedScalarBit : ComputableInPolyTime paddedScalarBit encBool encIntBin :=
  of_finite paddedScalarBit

theorem paddedScalarBit_cast {R : Type} [Ring R] (b : Bool) :
    (paddedScalarBit b : R) = selectorBitValue b := by
  cases b <;> simp [paddedScalarBit, selectorBitValue]

def paddedFirstRead (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) (extra : List ℤ) (j : ℕ) : ℤ :=
  let base := (paddedCipherLevel p t).2.1
  (base[j]?).elim (extra.getD (j - base.length) 0)
    (fun product => paddedScalarBit (paddedBitProduct C p product))

def paddedSecondValue (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) (extra : List ℤ) (j : ℕ) : ℤ :=
  let base := (paddedCipherLevel p t).2.2.1
  (base[j]?).elim (extra.getD (j - base.length) 0)
    (fun entry => entry.elim 0 (fun product => paddedScalarBit (paddedBitProduct C p product)))

def paddedRootInput (C : Configuration) (p : PaddedEncryptInput) (block : ℕ) : Bool :=
  let I := paddedCipherInstance p
  let share := (block - 1) / C.extendedWidth I
  let bit := (block - 1) % C.extendedWidth I
  if share < C.shares I ∧ bit < C.extendedWidth I then
    paddedInputShare C I (paddedCipherMessage p) (paddedCipherTape p) share bit
  else false

def paddedFirstValue (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) (extra : List ℤ) (j : ℕ) : ℤ :=
  if t = 0 then
    let n := max 3 (paddedCipherLevel p t).2.1.length
    let pos := j % n
    let block := j / n
    if block = 0 ∨ paddedRootInput C p block = true then paddedFirstRead C p t extra pos else 0
  else paddedFirstRead C p t extra j

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedEncryptInput}
    {extra : α → List ℤ} {j : α → ℕ}
    (hp : ComputableInPolyTime p enc paddedEncryptInputEncoding) (C : Configuration) (valid : C.Valid)
    (t : ℕ) (he : ComputableInPolyTime extra enc (encList encIntBin)) (hj : ComputableInPolyTime j enc encUnary)

include hp valid he hj

theorem computable_paddedFirstRead :
    ComputableInPolyTime (fun a => paddedFirstRead C (p a) t (extra a) (j a)) enc encIntBin := by
  have base := ((computable_paddedCipherLevel t).comp hp).snd'.fst'
  have entry := ComputableInPolyTime.getElem? (encA := rawProductEncoding) base hj
  have len := (length_list rawProductEncoding).comp base
  have read := listGetDWithInput he (unary_sub' hj len) 0
  have value := computable_paddedBitProduct (hp.comp (fst enc rawProductEncoding)) C valid (snd enc rawProductEncoding)
  exact optionElimWithInput entry read (computable_paddedScalarBit.comp value)

theorem computable_paddedSecondValue :
    ComputableInPolyTime (fun a => paddedSecondValue C (p a) t (extra a) (j a)) enc encIntBin := by
  let option := encSilentOption rawProductEncoding
  have base := ((computable_paddedCipherLevel t).comp hp).snd'.snd'.fst'
  have entry := ComputableInPolyTime.getElem? (encA := option) base hj
  have len := (length_list option).comp base
  have read := listGetDWithInput he (unary_sub' hj len) 0
  have value := computable_paddedBitProduct
    (hp.comp ((fst enc option).comp (fst (encProd enc option) rawProductEncoding)))
    C valid (snd (encProd enc option) rawProductEncoding)
  have some := optionElimWithInput (body := fun (a : α × Option RawProduct) r =>
    paddedScalarBit (paddedBitProduct C (p a.1) r))
    (snd enc option) (const 0) (computable_paddedScalarBit.comp value)
  exact optionElimWithInput entry read some

omit valid t he in
theorem computable_paddedRootInput :
    ComputableInPolyTime (fun a => paddedRootInput C (p a) (j a)) enc encBool := by
  have width := (computable_extendedWidth C).comp hp.fst'
  have shares := (computable_shares C).comp hp.fst'
  have prior := unary_sub' hj (const 1)
  have u := unary_div' prior width
  have i := unary_mod' prior width
  have guard := (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 && p.2)).comp
    ((unary_lt' u shares).prod (unary_lt' i width))
  have v := computable_paddedInputShare C hp.fst' hp.snd'.snd'.fst' hp.snd'.snd'.snd' u i
  refine (guard.ite v (const false)).of_enc_eq ?_
  intro a
  simp only [paddedRootInput, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

theorem computable_paddedFirstValue :
    ComputableInPolyTime (fun a => paddedFirstValue C (p a) t (extra a) (j a)) enc encIntBin := by
  by_cases root : t = 0
  · have base := ((computable_paddedCipherLevel t).comp hp).snd'.fst'
    have width := unary_max.comp ((const 3).prod ((length_list rawProductEncoding).comp base))
    have block := unary_div' hj width
    have pos := unary_mod' hj width
    have guard := (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 || p.2)).comp
      ((unary_beq block (const 0)).prod (computable_paddedRootInput hp C block))
    refine (guard.ite (computable_paddedFirstRead hp C valid t he pos) (const 0)).of_enc_eq ?_
    intro a
    simp only [paddedFirstValue, root, ite_true, Function.comp_apply, Bool.or_eq_true, beq_iff_eq]
  · simpa only [paddedFirstValue, root, ite_false] using computable_paddedFirstRead hp C valid t he hj

end Uniform

section NativeLaw

variable (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E)

include fit hE

omit fit hE in
private theorem paddedGetD_cast {R : Type} [Ring R] (extra : List ℤ) (j : ℕ) :
    (extra.getD j 0 : R) = (extra.map (Int.cast : ℤ → R)).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases extra[j]? <;> simp

private theorem paddedFirstRead_eq (t : Fin C.levels) (extra : List ℤ) (j : ℕ) :
    (paddedFirstRead C (paddedCipherInputOf C I pk x tape) t.val extra j : (E.pk.quad t).group.Scalar) =
      match (E.pk.instructions.levels t).first[j]? with
      | some product => if product.value E.readPointer then 1 else 0
      | none => (extra.map (Int.cast : ℤ → (E.pk.quad t).group.Scalar)).toArray[
          j - (E.pk.instructions.levels t).first.size]?.getD 0 := by
  have key := paddedEncryptionState_pk hE
  subst pk
  simp only [paddedFirstRead, paddedCipherInput_level, LevelInstructions.raw, Array.length_toList,
    List.length_map, List.getElem?_map, Array.getElem?_toList, List.getElem?_toArray]
  cases (E.pk.instructions.levels t).first[j]? with
  | none => simpa only [Option.map_none, Option.elim, List.getD_eq_getElem?_getD, List.getElem?_map] using
      paddedGetD_cast (R := (E.pk.quad t).group.Scalar) extra (j - (E.pk.instructions.levels t).first.size)
  | some product =>
    simp only [Option.map_some, Option.elim, paddedBitProduct_eq E.pk x tape fit hE, paddedScalarBit_cast, selectorBitValue]

theorem paddedSecondValue_eq (t : Fin C.levels) (extra : List ℤ)
    (j : Fin (E.pk.instructions.secondWidth (C := C) (I := I) t)) :
    (paddedSecondValue C (paddedCipherInputOf C I pk x tape) t.val extra j.val : (E.pk.quad t).group.Scalar) =
      (E.secondList t (extra.map (Int.cast : ℤ → (E.pk.quad t).group.Scalar)).toArray j).getD 0 := by
  have key := paddedEncryptionState_pk hE
  subst pk
  simp only [paddedSecondValue, paddedCipherInput_level, LevelInstructions.raw, Array.length_toList,
    List.length_map, List.getElem?_map, Array.getElem?_toList, List.getElem?_toArray, EncryptionState.secondList]
  cases (E.pk.instructions.levels t).second[j.val]? with
  | none => simpa only [Option.map_none, Option.elim, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map] using
      paddedGetD_cast (R := (E.pk.quad t).group.Scalar) extra (j.val - (E.pk.instructions.levels t).second.size)
  | some entry =>
    cases entry <;> simp only [Option.map_some, Option.map_none, Option.elim, Option.getD_some,
      Option.getD_none, Int.cast_zero, paddedBitProduct_eq E.pk x tape fit hE, paddedScalarBit_cast, selectorBitValue]

private theorem paddedRootInput_eq (block : ℕ) (nonzero : block ≠ 0) :
    paddedRootInput C (paddedCipherInputOf C I pk x tape) block =
      (rootInputPointer (C.shares I) (C.extendedWidth I) block).elim false
        (fun addr => decide (E.inputShares addr.1 addr.2 = 1)) := by
  let share := (block - 1) / C.extendedWidth I
  let bit := (block - 1) % C.extendedWidth I
  have input : paddedRootInput C (paddedCipherInputOf C I pk x tape) block =
      if share < C.shares I ∧ bit < C.extendedWidth I then
        paddedInputShare C I (List.ofFn x) tape share bit else false := by
    cases I
    rfl
  rw [input, rootInputPointer, ite_eq_right nonzero]
  by_cases h : share < C.shares I ∧ bit < C.extendedWidth I
  · rw [ite_eq_left h, dite_eq_left h]
    exact paddedInputShare_eq pk x tape fit hE ⟨share, h.1⟩ ⟨bit, h.2⟩
  · rw [ite_eq_right h, dite_eq_right h]
    rfl

theorem paddedFirstValue_eq (t : Fin C.levels) (extra : List ℤ)
    (j : Fin (E.pk.instructions.firstWidth (C := C) (I := I) t)) :
    (paddedFirstValue C (paddedCipherInputOf C I pk x tape) t.val extra j.val : (E.pk.quad t).group.Scalar) =
      E.firstList t (extra.map (Int.cast : ℤ → (E.pk.quad t).group.Scalar)).toArray j := by
  have key := paddedEncryptionState_pk hE
  subst pk
  have read := paddedFirstRead_eq E.pk x tape fit hE t extra
  unfold paddedFirstValue EncryptionState.firstList
  dsimp only
  rw [paddedCipherInput_level]
  simp only [LevelInstructions.raw, List.length_map, Array.length_toList]
  by_cases ht : t.val = 0
  · rw [ite_eq_left ht, ite_eq_left ht]
    let n := max 3 (E.pk.instructions.levels t).first.size
    let b := j.val / n
    let k := j.val % n
    by_cases hb : b = 0
    · rw [show j.val / max 3 (E.pk.instructions.levels t).first.size = 0 from hb]
      simp only [true_or, ite_true]
      exact read k
    · have hn : j.val / max 3 (E.pk.instructions.levels t).first.size ≠ 0 := hb
      simp only [hn, false_or, ite_false]
      rw [paddedRootInput_eq E.pk x tape fit hE b hb]
      cases h : rootInputPointer (C.shares I) (C.extendedWidth I) b with
      | none =>
        simp only [Option.elim, Bool.false_eq_true, ite_false, Int.cast_zero]
      | some which =>
        simp only [Option.elim, decide_eq_true_eq]
        split
        · exact read k
        · exact Int.cast_zero
  · rw [ite_eq_right ht, ite_eq_right ht]
    exact read j.val

end NativeLaw

end Obfuscation.FE1.PublicWorkNetwork

end
