module

public import Obfuscation.Lib.FE1.PaddedRootAdviceEmission
public import Obfuscation.Lib.FE1.TerminalRootPattern
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's Boolean composition and signed integer casts,
and mathlib's finite product and binary-field arithmetic.
Checks the full six-read truth table for emitted templates and raw mask templates.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib ExpGarbling LocalVariables OpenPower Sharing Routing Turing.MultiTapeTM ComputableInPolyTime

abbrev RawRootEmissionValueInput := RawRootEmissionInput × RawRootActionInput
abbrev rawRootEmissionValueInputEncoding : RawRootEmissionValueInput ↪ List Bool :=
  encProd rawRootEmissionInputEncoding rawRootActionInputEncoding

def rawRootEmissionBit (p : RawRootEmissionValueInput) : Bool :=
  let (d, f, pos, v) := p.1
  let term := rawRootTermVertexAt d v
  let reads := p.2.2.2
  let initial := if decide (v < rootAdviceTermCount d) then
    rawRootLeftFactor ((d, f, term.2.1, pos.1, term.1.1.1), reads) &&
    rawRootActionBit p.2.1 p.2.2.1 reads &&
    rawRootRightFactor ((d, f, term.2.2.2, term.1.1.2, pos.2), reads)
    else false
  initial ^^ rawRootEdgeParity (p.1, reads)

theorem computable_rawRootEmissionBit :
    ComputableInPolyTime rawRootEmissionBit rawRootEmissionValueInputEncoding encBool := by
  let p := id' (encIn := rawRootEmissionValueInputEncoding)
  let d := p.fst'.fst'
  let f := p.fst'.snd'.fst'
  let position := p.fst'.snd'.snd'.fst'
  let vertex := p.fst'.snd'.snd'.snd'
  let reads := p.snd'.snd'.snd'
  have term := computable_rawRootTermVertexAt.comp (d.prod vertex)
  have left := computable_rawRootLeftFactor.comp ((d.prod (f.prod (term.snd'.fst'.prod
    (position.fst'.prod term.fst'.fst'.fst')))).prod reads)
  have middle := computable_rawRootActionBit.comp p.snd'
  have right := computable_rawRootRightFactor.comp ((d.prod (f.prod (term.snd'.snd'.snd'.prod
    (term.fst'.fst'.snd'.prod position.snd')))).prod reads)
  have init := (unary_lt' vertex (computable_rootAdviceTermCount.comp d)).ite'
    (bool_and.comp ((bool_and.comp (left.prod middle)).prod right)) (const false)
  have parity := computable_rawRootEdgeParity.comp (p.fst'.prod reads)
  exact bool_xor.comp (init.prod parity)

theorem rootAdvice_bitValue_val (b : Bool) : (bitValue b).val = b.toNat := by
  cases b <;> rfl

theorem rawRootEmissionBit_eq {q ell W h S X : ℕ}
    (sharing : SharingPublic q ell W h S (X + NB ell)) (cell : SharingCell (Routing.M q))
    (emission : Emission q ell W h S) (beta : Bool) (bits : def_bits 6) :
    ((rawRootEmissionBit (((q, ell, W, h, S, X, Routing.M q), emission.1.val,
      (emission.2.1.1.val, emission.2.1.2.val), (scalarVertexOrdinal _ _ _ emission.2.2).val),
      nativeRootEmissionMiddle sharing cell emission, beta,
      rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q) (templateOrdinal _ _ _ _ _ (.inl emission)).val,
      List.ofFn bits)).toNat : ℤ) = terminalPatternValueOnBits sharing cell (.inl emission) beta bits := by
  let d : RootAdviceDimensions := (q, ell, W, h, S, X, Routing.M q)
  let T : Template q ell W h S := .inl emission
  let reads : RawRootReadout := (rawRootTemplateSlots d (templateOrdinal _ _ _ _ _ T).val, List.ofFn bits)
  let output := nativeRootBitOutput cell T bits
  let xs : SharingInputShares (X + NB ell) (h + 1) := fun u x =>
    if templateInputRead sharing cell T = some (u, x) then bitValue beta else 0
  unfold terminalPatternValueOnBits
  change _ = ((templateValue sharing xs output cell T).val : ℤ)
  rw [← rootAdvice_bitValue_val]
  apply congrArg (fun b : ZMod 2 => (b.val : ℤ))
  have parity := rawRootEdgeParity_eq (X := X) cell bits emission
  let H := sharingDescriptor sharing cell emission.1
  let mask := maskAt output cell emission.1
  let mid : Fin (h + 1) → Fin (JLoc q ell W + 1) → FormulaSystem (formulaPaddingIndex S) :=
    fun u t i k => sharingMiddleAtom xs output (gridSite cell.1 cell.2) u t (H i k)
  change bitValue (rawRootEmissionBit _) = sharingInitial (sharingLeft mask) mid (sharingRight mask)
    emission.2.1 emission.2.2 + _
  unfold rawRootEmissionBit
  dsimp only [Prod.fst, Prod.snd]
  rw [rootAdvice_bitValue_xor, parity]
  congr 1
  have termFlag := rootAdviceVertex_lt_iff (q := q) (ell := ell) (W := W) (h := h) (S := S) (X := X) emission.2.2
  obtain ⟨f, pos, v⟩ := emission
  cases v with
  | inr conn =>
    have no : ¬(scalarVertexOrdinal _ _ _ (.inr conn)).val < rootAdviceTermCount d :=
      fun yes => Bool.false_ne_true (termFlag.1 yes)
    have reject : decide ((scalarVertexOrdinal _ _ _ (.inr conn)).val <
        rootAdviceTermCount (q, ell, W, h, S, X, Routing.M q)) ≠ true := by
      exact Bool.false_ne_true ∘ (decide_eq_false no ▸ id)
    rw [ite_eq_right reject]
    rfl
  | inl term =>
    obtain ⟨⟨inner, t⟩, a, b, c⟩ := term
    have accept := decide_eq_true (termFlag.2 rfl)
    rw [ite_eq_left accept, rawRootTermVertexAt_eq]
    simp only [rootAdvice_bitValue_and]
    change bitValue (rawRootLeftFactor ((d, f.val, a.val, pos.1.val, inner.1.val), reads)) *
      bitValue (rawRootActionBit (nativeRootMiddleAction (S := S) b t (H inner.1 inner.2)) beta reads) *
      bitValue (rawRootRightFactor ((d, f.val, c.val, inner.2.val, pos.2.val), reads)) = _
    rw [rawRootLeftFactor_eq, rawRootRightFactor_eq]
    have midEq : bitValue (rawRootActionBit (nativeRootMiddleAction (S := S) b t (H inner.1 inner.2)) beta reads) =
        mid b t inner.1 inner.2 := by
      unfold reads mid
      rw [rawRootTemplateSlots_eq, rawRootActionBit_eq]
      unfold xs H T output
      rw [nativeRootMiddleInput_template sharing cell f pos inner t a b c]
    rw [midEq]
    rfl

def rawRootMaskTemplateBit (d : RootAdviceDimensions) (ordinal : ℕ) (reads : RawRootReadout) : Bool :=
  let pair := rootOrdinalPair (rootAdviceMaskTypes d) (ordinal - d.emitted)
  rawRootReadout reads (pair.1, wireCoinCount d.q d.draw + pair.2, 0)

theorem computable_rawRootMaskTemplateBit :
    ComputableInPolyTime (fun p : RawRootSlotInput × RawRootReadout => rawRootMaskTemplateBit p.1.1 p.1.2 p.2)
      (encProd rawRootSlotInputEncoding rawRootReadoutEncoding) encBool := by
  let p := id' (encIn := encProd rawRootSlotInputEncoding rawRootReadoutEncoding)
  let d := p.fst'.fst'
  let ordinal := p.fst'.snd'
  have pair := computable_rootOrdinalPair (computable_rootAdviceMaskTypes.comp d)
    (unary_sub' ordinal (computable_rootAdviceEmitted.comp d))
  have typ := unary_add' (computable_rootAdviceWireCoins.comp d) pair.snd'
  exact computable_rawRootBitsRead.comp (p.snd'.prod (pair.fst'.prod (typ.prod (const 0))))

theorem rawRootMaskTemplateBit_eq {q ell W h S X XInput : ℕ}
    (sharing : SharingPublic q ell W h S XInput) (cell : SharingCell (Routing.M q)) (raw : RawTemplate q ell W h)
    (beta : Bool) (bits : def_bits 6) :
    ((rawRootMaskTemplateBit (q, ell, W, h, S, X, Routing.M q) (templateOrdinal q ell W h S (.inr raw)).val
      (rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q) (templateOrdinal q ell W h S (.inr raw)).val,
        List.ofFn bits)).toNat : ℤ) = terminalPatternValueOnBits sharing cell (.inr raw) beta bits := by
  let d : RootAdviceDimensions := (q, ell, W, h, S, X, Routing.M q)
  let T : Template q ell W h S := .inr raw
  let output := nativeRootBitOutput cell T bits
  let ordinal := (templateOrdinal q ell W h S T).val
  unfold terminalPatternValueOnBits
  change _ = ((readRawTemplate output cell raw).val : ℤ)
  rw [← rootAdvice_bitValue_val]
  apply congrArg (fun b : ZMod 2 => (b.val : ℤ))
  unfold rawRootMaskTemplateBit
  have hoff : ordinal - d.emitted = (finProdFinEquiv raw).val := by
    change d.emitted + (finProdFinEquiv raw).val - d.emitted = _
    exact Nat.add_sub_cancel_left ..
  change bitValue (rawRootReadout (rawRootTemplateSlots d ordinal, List.ofFn bits)
    ((rootOrdinalPair (rootAdviceMaskTypes d) (ordinal - d.emitted)).1,
      wireCoinCount q ell + (rootOrdinalPair (rootAdviceMaskTypes d) (ordinal - d.emitted)).2, 0)) = _
  rw [hoff, show rootOrdinalPair (rootAdviceMaskTypes d) (finProdFinEquiv raw).val = (raw.1.val, raw.2.val)
    from rootOrdinalPair_prod raw]
  unfold rawRootReadout
  rw [rawRootTemplateSlots_eq]
  change bitValue (rawRootBitsRead _ _ (rawRootSlot ((raw.1, maskSlot (slotPrefixFits q ell W h S) raw.2,
    none) : TemplateSlot q ell W h S))) = _
  rw [rawRootBitsRead_eq, nativeRootBitOutput_at_cell]
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
