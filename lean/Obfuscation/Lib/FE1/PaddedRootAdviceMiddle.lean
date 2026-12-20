module

public import Obfuscation.Lib.FE1.PaddedRootAdviceRead
public import Obfuscation.Lib.FE1.PaddedRootAdviceFormulaGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
Outside Lean: cslib-frontier's `bitsToNat`, `binary_min_unary'`, unary arithmetic
and option composition, and mathlib's finite product and sum ordinal laws.
Checks the constant, global input and output-matrix cases of a numerical template's middle factor.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Routing Turing.MultiTapeTM ComputableInPolyTime

/-- A positive input block, a fixed bit, or a local output-matrix read. -/
abbrev RawRootMiddleAction := ℕ × Bool × Option RawRootSlot
abbrev rawRootMiddleActionEncoding : RawRootMiddleAction ↪ List Bool :=
  encProd encUnary (encProd encBool (encOption rawRootSlotEncoding))

def rootAdviceMaskTypes (d : RootAdviceDimensions) : ℕ := maskTypeCount d.q d.draw d.group

theorem computable_rootAdviceMaskTypes : ComputableInPolyTime rootAdviceMaskTypes rootAdviceDimensionsEncoding encUnary :=
  unary_mul' computable_rootAdviceScalars computable_rootAdviceMaskWidth

def rootAdviceVariableBound (d : RootAdviceDimensions) : ℕ := variableCount d.q d.draw d.group d.shares d.inputWidth

theorem computable_rootAdviceVariableBound :
    ComputableInPolyTime rootAdviceVariableBound rootAdviceDimensionsEncoding encUnary :=
  unary_add' computable_rootAdviceInputWidth
    (unary_add' computable_rootAdviceWireLocals (unary_mul' computable_rootAdviceShares computable_rootAdviceMaskTypes))

def rawRootAtomIndex (d : RootAdviceDimensions) (atom : RawRootFormulaAtom) : ℕ :=
  min (rootAdviceVariableBound d) (ofBits atom.2)

theorem computable_rawRootAtomIndex {α : Type} {enc : α ↪ List Bool} {d : α → RootAdviceDimensions}
    {atom : α → RawRootFormulaAtom} (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (ha : ComputableInPolyTime atom enc rawRootFormulaAtomEncoding) :
    ComputableInPolyTime (fun p => rawRootAtomIndex (d p) (atom p)) enc encUnary :=
  binary_min_unary' (computable_rootAdviceVariableBound.comp hd) (bitsToNat.comp ha.snd')

def rawRootVariableAction (d : RootAdviceDimensions) (share middle index : ℕ) : RawRootMiddleAction :=
  if decide (index < d.inputWidth) then
    (if middle == 0 then share * d.inputWidth + index + 1 else 0, false, none)
  else
    let loc := index - d.inputWidth
    if decide (loc < rootAdviceWireLocals d) then
      if middle == loc + 1 then (0, false, some (rawRootLocalSlot d share loc)) else (0, false, none)
    else
      let pair := rootOrdinalPair (rootAdviceMaskTypes d) (loc - rootAdviceWireLocals d)
      let formal := rootAdviceWireLocals d + pair.2
      if middle == formal + 1 && share == pair.1 then (0, false, some (rawRootLocalSlot d share formal))
      else (0, false, none)

abbrev RawRootVariableInput := RootAdviceDimensions × ℕ × ℕ × ℕ
abbrev rawRootVariableInputEncoding : RawRootVariableInput ↪ List Bool :=
  encProd rootAdviceDimensionsEncoding (encProd encUnary (encProd encUnary encUnary))

theorem computable_rawRootVariableAction :
    ComputableInPolyTime (fun p : RawRootVariableInput => rawRootVariableAction p.1 p.2.1 p.2.2.1 p.2.2.2)
      rawRootVariableInputEncoding rawRootMiddleActionEncoding := by
  let p := id' (encIn := rawRootVariableInputEncoding)
  let d := p.fst'
  let share := p.snd'.fst'
  let middle := p.snd'.snd'.fst'
  let index := p.snd'.snd'.snd'
  let input := computable_rootAdviceInputWidth.comp d
  let wires := computable_rootAdviceWireLocals.comp d
  let loc := unary_sub' index input
  let pair := computable_rootOrdinalPair (computable_rootAdviceMaskTypes.comp d) (unary_sub' loc wires)
  let formal := unary_add' wires pair.snd'
  let withRead {f : RawRootVariableInput → ℕ} (hf : ComputableInPolyTime f rawRootVariableInputEncoding encUnary) :=
    (const (encOut := encUnary) 0).prod ((const (encOut := encBool) false).prod
      ((optionSome rawRootSlotEncoding).comp (computable_rawRootLocalSlot d share hf)))
  let none := const (encIn := rawRootVariableInputEncoding) (encOut := rawRootMiddleActionEncoding)
    (0, false, Option.none)
  have globalBlock := (unary_beq middle (const 0)).ite' (unary_add' (unary_add' (unary_mul' share input) index) (const 1)) (const 0)
  have global := globalBlock.prod (const (encOut := encProd encBool (encOption rawRootSlotEncoding)) (false, Option.none))
  have rawGuard := bool_and.comp ((unary_beq middle (unary_add' formal (const 1))).prod (unary_beq share pair.fst'))
  exact (unary_lt' index input).ite' global ((unary_lt' loc wires).ite'
    ((unary_beq middle (unary_add' loc (const 1))).ite' (withRead loc) none) (rawGuard.ite' (withRead formal) none))

def rawRootMiddleAction (d : RootAdviceDimensions) (share middle : ℕ) (atom : RawRootFormulaAtom) : RawRootMiddleAction :=
  if atom.1 then rawRootVariableAction d share middle (rawRootAtomIndex d atom)
  else (0, (share == 0 && middle == 0) && atom.2.getD 0 false, none)

abbrev RawRootMiddleInput := RootAdviceDimensions × ℕ × ℕ × RawRootFormulaAtom
abbrev rawRootMiddleInputEncoding : RawRootMiddleInput ↪ List Bool :=
  encProd rootAdviceDimensionsEncoding (encProd encUnary (encProd encUnary rawRootFormulaAtomEncoding))

theorem computable_rawRootMiddleAction :
    ComputableInPolyTime (fun p : RawRootMiddleInput => rawRootMiddleAction p.1 p.2.1 p.2.2.1 p.2.2.2)
      rawRootMiddleInputEncoding rawRootMiddleActionEncoding := by
  let p := id' (encIn := rawRootMiddleInputEncoding)
  let share := p.snd'.fst'
  let middle := p.snd'.snd'.fst'
  let atom := p.snd'.snd'.snd'
  have varAction := computable_rawRootVariableAction.comp (p.fst'.prod
    (share.prod (middle.prod (computable_rawRootAtomIndex p.fst' atom))))
  have check := bool_and.comp ((unary_beq share (const 0)).prod (unary_beq middle (const 0)))
  have constant := bool_and.comp (check.prod (bitsGetDWithInput atom.snd' (const 0) false))
  exact atom.fst'.ite' varAction ((const 0).prod (constant.prod (const Option.none)))

def nativeRootVariableAction {q ell W h S X : ℕ} (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (entry : Variable q ell W (h + 1) X) : RawRootMiddleAction :=
  if t = middlePosition entry then
    match entry with
    | .inl i => ((finProdFinEquiv (u, i)).val + 1, false, none)
    | .inr loc => (0, false, (shareRead (slotPrefixFits q ell W h S) u loc).map fun (typ, off) => rawRootSlot (u, typ, off))
  else (0, false, none)

theorem rawRootVariableAction_eq {q ell W h S X : ℕ} (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (entry : Variable q ell W (h + 1) (X + NB ell)) :
    rawRootVariableAction (q, ell, W, h, S, X, Routing.M q) u.val t.val
      ((variableEquiv q ell W (h + 1) (X + NB ell)).symm entry).val = nativeRootVariableAction (S := S) u t entry := by
  let d : RootAdviceDimensions := (q, ell, W, h, S, X, Routing.M q)
  let limit := X + NB ell
  let wires := wireVariableCount q ell
  have hv : rootAdviceWireLocals d = wires := rfl
  have hi : d.inputWidth = limit := rfl
  cases entry with
  | inl i =>
    change rawRootVariableAction d u.val t.val i.val = _
    have small : i.val < limit := i.isLt
    by_cases test : t = 0
    · subst t
      have zero : ((0 : Fin (JLoc q ell W + 1)).val == 0) = true := rfl
      simp only [rawRootVariableAction, hi, small, decide_true, ite_true, zero,
        nativeRootVariableAction, middlePosition, finProdFinEquiv_apply_val]
      change (u.val * limit + i.val + 1, false, none) = (i.val + limit * u.val + 1, false, none)
      ac_rfl
    · have nz : t.val ≠ 0 := fun eq => test (Fin.ext eq)
      simp [rawRootVariableAction, hi, small, nativeRootVariableAction, middlePosition, nz, test]
  | inr loc =>
    have notSmall (j : ℕ) : ¬limit + j < limit := Nat.not_lt_of_ge (Nat.le_add_right ..)
    cases loc with
    | inl wire =>
      let w := wireVariableEquiv q ell wire
      change rawRootVariableAction d u.val t.val (limit + w.val) = _
      have wFit : w.val < wires := w.isLt
      have formal : (middlePosition (.inr (.inl wire) : Variable q ell W (h + 1) limit)).val = w.val + 1 := rfl
      have same : (t.val == w.val + 1) = decide (t = middlePosition (.inr (.inl wire) : Variable q ell W (h + 1) limit)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, ← Fin.val_inj, formal]
      simp only [rawRootVariableAction, hi, notSmall, decide_false, Bool.false_eq_true, ite_false,
        Nat.add_sub_cancel_left, hv, wFit, decide_true, ite_true, same, decide_eq_true_eq, nativeRootVariableAction]
      by_cases test : t = middlePosition (.inr (.inl wire) : Variable q ell W (h + 1) limit)
      · rw [ite_eq_left test, ite_eq_left test]
        have pair : rootOrdinalPair (wireCoinCount q ell) w.val = ((offsetEquiv q wire.1).val, wire.2.val) :=
          rootOrdinalPair_prod ((offsetEquiv q) wire.1, wire.2)
        have fit : w.val < rootAdviceWireLocals d := w.isLt
        unfold rawRootLocalSlot
        rw [ite_eq_left fit]
        change (0, false, some (u.val, (rootOrdinalPair (wireCoinCount q ell) w.val).2,
          (rootOrdinalPair (wireCoinCount q ell) w.val).1)) = _
        rw [pair]
        rfl
      · rw [ite_eq_right test, ite_eq_right test]
    | inr raw =>
      obtain ⟨owner, typ⟩ := raw
      let w := finProdFinEquiv (owner, typ)
      change rawRootVariableAction d u.val t.val (limit + (wires + w.val)) = _
      have notWire : ¬ wires + w.val < wires := Nat.not_lt_of_ge (Nat.le_add_right ..)
      have decode : rootOrdinalPair (rootAdviceMaskTypes d) w.val = (owner.val, typ.val) := rootOrdinalPair_prod _
      have formal : (middlePosition (.inr (.inr (owner, typ)) : Variable q ell W (h + 1) limit)).val =
          wires + typ.val + 1 := rfl
      have same : (t.val == wires + typ.val + 1) =
          decide (t = middlePosition (.inr (.inr (owner, typ)) : Variable q ell W (h + 1) limit)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, ← Fin.val_inj, formal]
      simp only [rawRootVariableAction, hi, notSmall, decide_false, Bool.false_eq_true, ite_false,
        Nat.add_sub_cancel_left, hv, notWire, decode, same, beq_iff_eq,
        Fin.val_inj, Bool.and_eq_true, decide_eq_true_eq, nativeRootVariableAction, shareRead]
      by_cases test : t = middlePosition (.inr (.inr (owner, typ)) : Variable q ell W (h + 1) limit)
      · by_cases hs : u = owner
        · have np : ¬ wires + typ.val < wires := Nat.not_lt_of_ge (Nat.le_add_right wires typ.val)
          simp only [test, hs, true_and, ite_true, Option.map_some, rawRootLocalSlot, hv, np, ite_false,
            Nat.add_sub_cancel_left]
          rfl
        · simp [test, hs]
      · simp [test]

def nativeRootMiddleAction {q ell W h S X : ℕ} (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (atom : FormulaAtom (variableCount q ell W (h + 1) X)) : RawRootMiddleAction :=
  match atom with
  | .constant b => (0, (u.val == 0 && t.val == 0) && (b == 1), none)
  | .variable i => nativeRootVariableAction (S := S) u t (variableEquiv q ell W (h + 1) X i)

theorem rawRootMiddleAction_eq {q ell W h S X : ℕ} (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (atom : FormulaAtom (variableCount q ell W (h + 1) (X + NB ell))) :
    rawRootMiddleAction (q, ell, W, h, S, X, Routing.M q) u.val t.val (rawRootFormulaAtom atom) =
      nativeRootMiddleAction (S := S) u t atom := by
  cases atom with
  | constant b => rfl
  | «variable» i =>
    have size : i.val ≤ rootAdviceVariableBound (q, ell, W, h, S, X, Routing.M q) := i.isLt.le
    simp only [rawRootMiddleAction, rawRootFormulaAtom, ite_true, rawRootAtomIndex, ofBits_encNat,
      Nat.min_eq_right size, nativeRootMiddleAction]
    simpa only [Equiv.symm_apply_apply] using
      (rawRootVariableAction_eq (S := S) u t (variableEquiv q ell W (h + 1) (X + NB ell) i))

end Obfuscation.FE1.PublicWorkNetwork

end
