module

public import Obfuscation.Lib.FE1.PaddedRootAdviceTerms
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's `flatMapWithInput`, `range`, `listAppend'` and
`intBin_pow'`, and Mathlib's `finProdFinEquiv_apply_val` and `finSumFinEquiv`.
Checks the uniform enumeration of the exact native root advice terms for
emitted columns and for raw mask scalars.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open OpenPower Sharing Turing.MultiTapeTM ComputableInPolyTime

abbrev ColumnContext := Shape × RawDecryptLayout × (ℕ × ℕ)
abbrev ColumnContextEncoding : ColumnContext ↪ List Bool :=
  encProd shapeEncoding (encProd RawDecryptLayoutEncoding (encProd encUnary encUnary))

abbrev RootColumnTermsInput := Shape × RawDecryptLayout × ℕ
abbrev rootColumnTermsInputEncoding : RootColumnTermsInput ↪ List Bool :=
  encProd shapeEncoding (encProd RawDecryptLayoutEncoding encUnary)

def maskTemplateAddress (d : RootAdviceDimensions) (scalar share bit : ℕ) : ℕ :=
  d.emitted + (share * maskTypeCount d.q d.draw d.group + (scalar * maskWidth d.draw d.group + bit))

private theorem computable_maskTemplateAddress {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {scalar share bit : α → ℕ}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (hs : ComputableInPolyTime scalar enc encUnary) (hu : ComputableInPolyTime share enc encUnary)
    (hb : ComputableInPolyTime bit enc encUnary) :
    ComputableInPolyTime (fun a => maskTemplateAddress (d a) (scalar a) (share a) (bit a)) enc encUnary :=
  let width := computable_rootAdviceMaskWidth.comp hd
  let count := unary_mul' (computable_rootAdviceScalars.comp hd) width
  unary_add' (computable_rootAdviceEmitted.comp hd)
    (unary_add' (unary_mul' hu count) (unary_add' (unary_mul' hs width) hb))

private theorem maskTemplateAddress_eq {q ell W h S X : ℕ}
    (s : ExpGarbling.Scalar q ell) (u : Fin (h + 1)) (b : Fin (maskWidth ell W)) :
    maskTemplateAddress (q, ell, W, h, S, X, Routing.M q) s.val u.val b.val =
      (templateOrdinal q ell W h S (.inr (u, maskType s b))).val := by
  change emittedTemplates q ell W h S + (u.val * maskTypeCount q ell W + (s.val * maskWidth ell W + b.val)) =
    (finSumFinEquiv (Sum.inr (finProdFinEquiv (u, maskType s b)) :
      Fin (emittedTemplates q ell W h S) ⊕ Fin ((h + 1) * maskTypeCount q ell W))).val
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finProdFinEquiv_apply_val, maskType, finProdFinEquiv_apply_val]
  ac_rfl

private theorem emittedTemplateAddress_eq {q ell W h S : ℕ} (e : Emission q ell W h S) :
    (templateOrdinal q ell W h S (.inl e)).val = (emissionOrdinal q ell W h S e).val := by
  change (finSumFinEquiv (Sum.inl (emissionOrdinal q ell W h S e) :
    Fin (emittedTemplates q ell W h S) ⊕ Fin (rawTemplates q ell W h))).val = _
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd]

def rawColumnMaskBitTerms (C : Configuration) (p : ((ColumnContext × ℕ) × ℕ) × ℕ) : List TerminalRootTerm :=
  let (entry, share) := p.1
  let d := rootAdviceDimensions C entry.1.1
  let bit := p.2
  rawRootTermsForTemplate C (entry.1, maskTemplateAddress d (entry.2 - d.emitted) share bit,
    0, false, (2 : ℤ) ^ bit)

def rawColumnMaskShareTerms (C : Configuration) (p : (ColumnContext × ℕ) × ℕ) : List TerminalRootTerm :=
  let d := rootAdviceDimensions C p.1.1.1
  (List.range (maskWidth d.draw d.group)).flatMap fun bit => rawColumnMaskBitTerms C (p, bit)

def rawColumnEntryTerms (C : Configuration)
    (p : ColumnContext × ℕ) : List TerminalRootTerm :=
  let d := rootAdviceDimensions C p.1.1
  let entry := p.2
  if entry < d.emitted then
    let block := rawRootTemplateInputBlock ((d, p.1.2.1, p.1.2.2), entry)
    rawRootTermsForTemplate C (p.1, entry, 0, false, 1) ++
      (if 0 < block then rawRootTermsForTemplate C (p.1, entry, block, true, 1) ++
        rawRootTermsForTemplate C (p.1, entry, block, false, -1) else [])
  else (List.range d.shares).flatMap fun share => rawColumnMaskShareTerms C (p, share)

private theorem computable_rawColumnMaskBitTerms (C : Configuration) :
    ComputableInPolyTime (rawColumnMaskBitTerms C)
      (encProd (encProd (encProd ColumnContextEncoding encUnary) encUnary) encUnary)
      (encList TerminalRootTermEncoding) := by
  let p := id' (encIn := encProd (encProd (encProd ColumnContextEncoding encUnary) encUnary) encUnary)
  let context := p.fst'.fst'.fst'
  let d := (computable_rootAdviceDimensions C).comp context.fst'
  let scalar := unary_sub' p.fst'.fst'.snd' (computable_rootAdviceEmitted.comp d)
  let address := computable_maskTemplateAddress d scalar p.fst'.snd' p.snd'
  let weight := intBin_pow' (const 2) p.snd'
  exact (computable_rawRootTermsForTemplate C).comp
    (context.prod (address.prod ((const 0).prod ((const false).prod weight))))

private theorem computable_rawColumnMaskShareTerms (C : Configuration) :
    ComputableInPolyTime (rawColumnMaskShareTerms C) (encProd (encProd ColumnContextEncoding encUnary) encUnary)
      (encList TerminalRootTermEncoding) := by
  let enc := encProd (encProd ColumnContextEncoding encUnary) encUnary
  let p := id' (encIn := enc)
  let d := (computable_rootAdviceDimensions C).comp p.fst'.fst'.fst'
  have indices := range.comp (computable_rootAdviceMaskWidth.comp d)
  have body : ComputableInPolyTime (fun p : ((ColumnContext × ℕ) × ℕ) × ℕ =>
      rawColumnMaskBitTerms C (p.1, p.2)) (encProd enc encUnary) (encList TerminalRootTermEncoding) :=
    computable_rawColumnMaskBitTerms C
  have machine := flatMapWithInput (encIn := enc) (encA := encUnary) (encB := TerminalRootTermEncoding)
    (f := fun entry bit => rawColumnMaskBitTerms C (entry, bit)) indices body
  refine machine.of_enc_eq ?_
  intro input
  refine congrArg (encList TerminalRootTermEncoding) ?_
  simp only [rawColumnMaskShareTerms, Function.comp_apply]

private theorem computable_rawColumnEntryTerms (C : Configuration) :
    ComputableInPolyTime (rawColumnEntryTerms C) (encProd ColumnContextEncoding encUnary)
      (encList TerminalRootTermEncoding) := by
  let p := id' (encIn := encProd ColumnContextEncoding encUnary)
  let d := (computable_rootAdviceDimensions C).comp p.fst'.fst'
  let entry := p.snd'
  let emitted := computable_rootAdviceEmitted.comp d
  let block := computable_rawRootTemplateInputBlock.comp ((d.prod p.fst'.snd').prod entry)
  let ht := computable_rawRootTermsForTemplate C
  let base := ht.comp (p.fst'.prod (entry.prod ((const 0).prod ((const false).prod (const 1)))))
  let added := ht.comp (p.fst'.prod (entry.prod (block.prod ((const true).prod (const 1)))))
  let removed := ht.comp (p.fst'.prod (entry.prod (block.prod ((const false).prod (const (-1))))))
  let fromEmission := listAppend' base (ite_decide (unary_lt' (const 0) block) (listAppend' added removed) (const []))
  let fromMask := flatMapWithInput (f := fun entry share => rawColumnMaskShareTerms C (entry, share))
    (range.comp (computable_rootAdviceShares.comp d)) (computable_rawColumnMaskShareTerms C)
  exact ite_decide (unary_lt' entry emitted) fromEmission fromMask

def rawRootColumnTerms (C : Configuration)
    (p : RootColumnTermsInput) : List TerminalRootTerm :=
  let column := rawRootColumnAt (rootAdviceDimensions C p.1) p.2.2
  rawColumnEntryTerms C ((p.1, p.2.1, column.1), column.2)

set_option maxHeartbeats 750000 in
theorem computable_rawRootColumnTerms (C : Configuration) :
    ComputableInPolyTime (rawRootColumnTerms C) rootColumnTermsInputEncoding
      (encList TerminalRootTermEncoding) := by
  let p := id' (encIn := rootColumnTermsInputEncoding)
  let d := (computable_rootAdviceDimensions C).comp p.fst'
  let column := computable_rawRootColumnAt.comp (d.prod p.snd'.snd')
  exact (computable_rawColumnEntryTerms C).comp ((p.fst'.prod (p.snd'.fst'.prod column.fst')).prod column.snd')

private theorem range_flatMap_eq {α : Type} {n : ℕ} {f : ℕ → List α} {g : Fin n → List α}
    (same : ∀ i : Fin n, f i.val = g i) :
    (List.range n).flatMap f = (List.finRange n).flatMap g := by
  rw [← Routing.ofFn_val_eq_range, List.ofFn_eq_map, List.flatMap_map]
  exact List.flatMap_congr fun i _ => same i

theorem rawRootColumnTerms_eq (C : Configuration) (I : Instance) {o : ℕ}
    (layout : Routing.Layout (C.gridLog I) I.messageWidth o)
    (sharing : PublicPlan.SharingData (C := C) (I := I))
    (hs : sharingForLayout (C.formulaBound I) layout = some sharing) (col : TerminalRootColumn C I) :
    rawRootColumnTerms C
      ((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
        (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
          (C.formulaBound I) col).val) = terminalRootColumnTerms sharing col := by
  let d := rootAdviceDimensions C (I.security, I.messageWidth, I.functionCap)
  have d_eq : d = (C.gridLog I, C.scalarTapeWidth I, C.groupW I, C.sharingIndex I, C.formulaBound I,
      I.messageWidth, Routing.M (C.gridLog I)) := by cases I; rfl
  unfold rawRootColumnTerms
  change rawColumnEntryTerms C
    (((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
      (rawRootColumnAt d (rootColumnOrdinal _ _ _ _ _ col).val).1),
      (rawRootColumnAt d (rootColumnOrdinal _ _ _ _ _ col).val).2) = _
  rw [d_eq, rawRootColumnAt_eq]
  obtain ⟨cell, emission | scalar⟩ := col
  · let entry := (emissionOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I) emission).val
    have hEntry : entry < (rootAdviceDimensions C (I.security, I.messageWidth, I.functionCap)).emitted := by
      change entry < d.emitted
      rw [d_eq]
      exact (emissionOrdinal _ _ _ _ _ emission).isLt
    have ht (block : ℕ) (beta : Bool) (weight : ℤ) :
        rawRootTermsForTemplate C (((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
          (cell.1.val, cell.2.val)), entry, block, beta, weight) =
          terminalTermsForTemplate sharing cell (.inl emission) block beta weight := by
      rw [show entry = (templateOrdinal _ _ _ _ _ (.inl emission)).val from (emittedTemplateAddress_eq emission).symm]
      exact rawRootTermsForTemplate_eq C I layout sharing hs cell (.inl emission) block beta weight
    have hb : rawRootTemplateInputBlock ((rootAdviceDimensions C (I.security, I.messageWidth, I.functionCap),
        rawDecryptLayout layout, (cell.1.val, cell.2.val)), entry) =
          (templateInputRead sharing cell (.inl emission)).elim 0 (fun i => (finProdFinEquiv i).val + 1) := by
      change rawRootTemplateInputBlock ((d, rawDecryptLayout layout, (cell.1.val, cell.2.val)), entry) = _
      rw [d_eq, show entry = (templateOrdinal _ _ _ _ _ (.inl emission)).val from
        (emittedTemplateAddress_eq emission).symm]
      exact rawRootTemplateInputBlock_eq layout sharing hs cell emission
    simp only [Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd, terminalRootColumnTerms]
    change rawColumnEntryTerms C (((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
      (cell.1.val, cell.2.val)), entry) = _
    simp only [rawColumnEntryTerms, hEntry, ite_true, hb, ht]
    cases templateInputRead sharing cell (.inl emission) with
    | none => simp
    | some input =>
      simp only [Option.elim_some, Nat.zero_lt_succ, ite_true, Option.map_some, Fin.val_succ]
  · simp only [Sum.map_inr, id_eq, finSumFinEquiv_apply_right, Fin.val_natAdd, terminalRootColumnTerms]
    let entry := d.emitted + scalar.val
    change rawColumnEntryTerms C (((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
      (cell.1.val, cell.2.val)), entry) = _
    have hEntry : ¬ entry < d.emitted := Nat.not_lt_of_ge (Nat.le_add_right _ _)
    simp only [rawColumnEntryTerms, show ¬ entry < (rootAdviceDimensions C (I.security, I.messageWidth,
      I.functionCap)).emitted from hEntry, ite_false]
    apply range_flatMap_eq
    intro u
    change Fin (C.shares I) at u
    unfold rawColumnMaskShareTerms
    apply range_flatMap_eq
    intro bit
    change Fin (maskWidth (C.scalarTapeWidth I) (C.groupW I)) at bit
    unfold rawColumnMaskBitTerms
    have hScalar : entry - d.emitted = scalar.val := Nat.add_sub_cancel_left ..
    change rawRootTermsForTemplate C (((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
      (cell.1.val, cell.2.val)), maskTemplateAddress d (entry - d.emitted) u.val bit.val, 0, false, (2 : ℤ) ^ bit.val) = _
    rw [hScalar, d_eq, maskTemplateAddress_eq (S := C.formulaBound I) (X := I.messageWidth) scalar u bit]
    exact rawRootTermsForTemplate_eq C I layout sharing hs cell (.inr (u, maskType scalar bit)) 0 false _

end Obfuscation.FE1.PublicWorkNetwork

end
