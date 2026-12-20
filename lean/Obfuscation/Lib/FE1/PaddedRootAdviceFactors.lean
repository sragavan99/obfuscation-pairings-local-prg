module

public import Obfuscation.Lib.FE1.PaddedRootAdviceEdges

/-!
Outside Lean: cslib-frontier's unary comparisons, Boolean composition and
finite list lookup, and Lean's `Fin.lastCases` equations.
Checks the left mask and right shift factors of an emitted term's numerical root template.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Routing Turing.MultiTapeTM ComputableInPolyTime

abbrev RawRootFactorInput := (RootAdviceDimensions × ℕ × ℕ × ℕ × ℕ) × RawRootReadout
abbrev rawRootFactorInputEncoding : RawRootFactorInput ↪ List Bool :=
  encProd (encProd rootAdviceDimensionsEncoding (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
    rawRootReadoutEncoding

def rawRootLeftFactor (p : RawRootFactorInput) : Bool :=
  let (d, f, share, row, inner) := p.1
  if decide (row < inner) then rawRootReadout p.2 (share, rawRootMaskType d f row inner, 0)
  else (row == inner && share == 0)

theorem computable_rawRootLeftFactor :
    ComputableInPolyTime rawRootLeftFactor rawRootFactorInputEncoding encBool := by
  let p := id' (encIn := rawRootFactorInputEncoding)
  let a := p.fst'
  let share := a.snd'.snd'.fst'
  let row := a.snd'.snd'.snd'.fst'
  let inner := a.snd'.snd'.snd'.snd'
  have typ := computable_rawRootMaskType a.fst' a.snd'.fst' row inner
  have read := computable_rawRootBitsRead.comp (p.snd'.prod (share.prod (typ.prod (const 0))))
  exact (unary_lt' row inner).ite' read (bool_and.comp ((unary_beq row inner).prod (unary_beq share (const 0))))

def rawRootRightFactor (p : RawRootFactorInput) : Bool :=
  let (d, f, share, inner, col) := p.1
  let last := d.padding + 1
  if col == last && !(inner == last) then
    if inner == 0 then false else rawRootReadout p.2 (share, rawRootMaskType d f inner last, 0)
  else (inner == col && share == 0)

theorem computable_rawRootRightFactor :
    ComputableInPolyTime rawRootRightFactor rawRootFactorInputEncoding encBool := by
  let p := id' (encIn := rawRootFactorInputEncoding)
  let a := p.fst'
  let share := a.snd'.snd'.fst'
  let inner := a.snd'.snd'.snd'.fst'
  let col := a.snd'.snd'.snd'.snd'
  let last := unary_add' (computable_rootAdvicePadding.comp a.fst') (const 1)
  have typ := computable_rawRootMaskType a.fst' a.snd'.fst' inner last
  have read := computable_rawRootBitsRead.comp (p.snd'.prod (share.prod (typ.prod (const 0))))
  have guard := bool_and.comp ((unary_beq col last).prod (bool_not.comp (unary_beq inner last)))
  exact guard.ite' ((unary_beq inner (const 0)).ite' (const false) read)
    (bool_and.comp ((unary_beq inner col).prod (unary_beq share (const 0))))

theorem rawRootMaskBit_eq {q ell W h S X : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) (f : Fin (encodedBitCount q ell W (h + 1)))
    (share : Fin (h + 1)) (p : SharingPosition (formulaPaddingIndex S)) :
    bitValue (rawRootReadout (rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q)
      (templateOrdinal _ _ _ _ _ template).val, List.ofFn bits)
      (share.val, rawRootMaskType (q, ell, W, h, S, X, Routing.M q) f.val p.1.val p.2.val, 0)) =
      maskAt (nativeRootBitOutput cell template bits) cell f share p := by
  unfold rawRootReadout
  rw [rawRootTemplateSlots_eq, rawRootMaskType_eq]
  change bitValue (rawRootBitsRead _ _ (rawRootSlot ((share, formulaMaskSlot f p, none) : TemplateSlot q ell W h S))) = _
  rw [rawRootBitsRead_eq, nativeRootBitOutput_at_cell]
  rfl

theorem rawRootLeftFactor_eq {q ell W h S X : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) (f : Fin (encodedBitCount q ell W (h + 1)))
    (share : Fin (h + 1)) (row inner : Fin (formulaPaddingIndex S + 1)) :
    bitValue (rawRootLeftFactor (((q, ell, W, h, S, X, Routing.M q), f.val, share.val, row.val, inner.val),
      rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q)
      (templateOrdinal _ _ _ _ _ template).val, List.ofFn bits)) =
      sharingLeft (maskAt (nativeRootBitOutput cell template bits) cell f) share row inner := by
  unfold rawRootLeftFactor sharingLeft
  by_cases hlt : row < inner
  · have yes : decide (row.val < inner.val) = true := decide_eq_true hlt
    simp only [yes, ite_true, ite_eq_left hlt]
    exact rawRootMaskBit_eq (X := X) cell template bits f share (row, inner.castSucc)
  · have no : decide (row.val < inner.val) = false := decide_eq_false hlt
    simp only [no, Bool.false_eq_true, ite_false, ite_eq_right hlt]
    by_cases heq : row = inner <;> by_cases hu : share = 0 <;>
      simp [heq, hu, bitValue, sharingConstant, beq_iff_eq]
    exact fun eq => heq (Fin.ext eq)

theorem rawRootRightFactor_eq {q ell W h S X : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) (f : Fin (encodedBitCount q ell W (h + 1)))
    (share : Fin (h + 1)) (inner col : Fin (formulaPaddingIndex S + 2)) :
    bitValue (rawRootRightFactor (((q, ell, W, h, S, X, Routing.M q), f.val, share.val, inner.val, col.val),
      rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q)
      (templateOrdinal _ _ _ _ _ template).val, List.ofFn bits)) =
      sharingRight (maskAt (nativeRootBitOutput cell template bits) cell f) share inner col := by
  let n := formulaPaddingIndex S + 1
  refine Fin.lastCases ?_ (fun i => ?_) inner
  · refine Fin.lastCases ?_ (fun k => ?_) col
    · simp only [rawRootRightFactor, sharingRight, Fin.lastCases_last, Fin.val_last]
      by_cases hs : share = 0 <;> simp [hs, sharingConstant, bitValue, beq_iff_eq]
    · have neq : n ≠ k.val := Nat.ne_of_gt k.isLt
      simp [rawRootRightFactor, sharingRight, Fin.lastCases_last, Fin.lastCases_castSucc, bitValue,
        RootAdviceDimensions.padding, RootAdviceDimensions.formulaBound, neq, n]
  · refine Fin.lastCases ?_ (fun k => ?_) col
    · have neq : i.val ≠ n := Nat.ne_of_lt i.isLt
      simp only [rawRootRightFactor, sharingRight, Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.val_castSucc, Fin.val_last, RootAdviceDimensions.padding, RootAdviceDimensions.formulaBound]
      change bitValue (if n == n && !(i.val == n) then
        (if i.val == 0 then false else _) else _) = _
      have yes : (n == n && !(i.val == n)) = true := by simp [neq]
      rw [ite_eq_left yes]
      refine Fin.cases ?_ (fun i' => ?_) i
      · rfl
      · have nz : i'.succ.val ≠ 0 := Nat.succ_ne_zero _
        simp only [beq_iff_eq, nz, ite_false, sharingShift, Fin.cons_succ]
        exact rawRootMaskBit_eq (X := X) cell template bits f share (i'.succ, Fin.last n)
    · have neq : k.val ≠ n := Nat.ne_of_lt k.isLt
      simp only [rawRootRightFactor, sharingRight, Fin.lastCases_castSucc, Fin.val_castSucc,
        RootAdviceDimensions.padding, RootAdviceDimensions.formulaBound]
      change bitValue (if (k.val == n) && !(i.val == n) then _ else (i.val == k.val && share.val == 0)) = _
      by_cases hik : i = k <;> by_cases hs : share = 0 <;>
        simp [neq, hik, hs, bitValue, sharingConstant, beq_iff_eq]
      exact fun eq => hik (Fin.ext eq)

end Obfuscation.FE1.PublicWorkNetwork

end
