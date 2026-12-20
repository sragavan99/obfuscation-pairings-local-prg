module

public import Obfuscation.Lib.FE1.PaddedRootAdviceConnectors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's arithmetic, product and comparison composition rules, and
mathlib's `finProdFinEquiv_apply_val` and finite sum numbering equations.
Checks the numeric term coordinates and physical slot offsets of the public root templates.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Turing.MultiTapeTM ComputableInPolyTime

abbrev RawRootTermVertex := ((ℕ × ℕ) × ℕ) × ℕ × ℕ × ℕ
abbrev rawRootTermVertexEncoding : RawRootTermVertex ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encUnary) (encProd encUnary (encProd encUnary encUnary))

def rawRootTermVertexAt (d : RootAdviceDimensions) (ordinal : ℕ) : RawRootTermVertex :=
  let outer := rootOrdinalPair (d.shares ^ 3) ordinal
  let inward := rootOrdinalPair (d.locals + 1) outer.1
  ((rootOrdinalPair (d.padding + 2) inward.1, inward.2), rootTripleAt d.shares outer.2)

theorem computable_rawRootTermVertexAt :
    ComputableInPolyTime (fun p : RootAdviceDimensions × ℕ => rawRootTermVertexAt p.1 p.2)
      (encProd rootAdviceDimensionsEncoding encUnary) rawRootTermVertexEncoding := by
  let p := id' (encIn := encProd rootAdviceDimensionsEncoding encUnary)
  have shares := computable_rootAdviceShares.comp p.fst'
  have outer := computable_rootOrdinalPair ((unary_pow 3).comp shares) p.snd'
  have inward := computable_rootOrdinalPair (unary_add' (computable_rootAdviceLocals.comp p.fst') (const 1)) outer.fst'
  have inner := computable_rootOrdinalPair (unary_add' (computable_rootAdvicePadding.comp p.fst') (const 2)) inward.fst'
  exact (inner.prod inward.snd').prod (computable_rootTripleAt shares outer.snd')

theorem rootAdviceTermVertexOrdinal_eq {n h j : ℕ} (term : TermVertex n h j) :
    (scalarVertexOrdinal n h j (.inl term)).val = (termIndex n h j term).val := by
  change (finSumFinEquiv (Sum.inl (termIndex n h j term) : _ ⊕ Fin ((h + 1) * connectorLeafCount n h j))).val = _
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd]

theorem rawRootTermVertexAt_eq {q ell W h S X : ℕ}
    (term : TermVertex (formulaPaddingIndex S) h (JLoc q ell W)) :
    rawRootTermVertexAt (q, ell, W, h, S, X, Routing.M q)
      (scalarVertexOrdinal _ _ _ (.inl term)).val =
      (((term.1.1.1.val, term.1.1.2.val), term.1.2.val), (term.2.1.val, term.2.2.1.val, term.2.2.2.val)) := by
  rw [rootAdviceTermVertexOrdinal_eq]
  let n := formulaPaddingIndex S
  let j := JLoc q ell W
  let value := (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv term.1.1, term.1.2), tripleIndex h term.2)).val
  let outer := rootOrdinalPair ((h + 1) ^ 3) value
  let inward := rootOrdinalPair (j + 1) outer.1
  change ((rootOrdinalPair (n + 2) inward.1, inward.2), rootTripleAt (h + 1) outer.2) = _
  dsimp only [value, outer, inward]
  rw [rootOrdinalPair_prod, rootOrdinalPair_prod, rootOrdinalPair_prod, rootTripleAt_eq]

theorem rootAdviceVertex_lt_iff {q ell W h S X : ℕ}
    (v : ScalarVertex (formulaPaddingIndex S) h (JLoc q ell W)) :
    (scalarVertexOrdinal _ _ _ v).val < rootAdviceTermCount (q, ell, W, h, S, X, Routing.M q) ↔ v.isLeft = true := by
  cases v with
  | inl t =>
    rw [rootAdviceTermVertexOrdinal_eq]
    exact ⟨fun _ => rfl, fun _ => (termIndex _ _ _ t).isLt⟩
  | inr v =>
    simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false]
    change (finSumFinEquiv (Sum.inr (finProdFinEquiv v) :
      Fin (innerCount (formulaPaddingIndex S) (JLoc q ell W) * (h + 1) ^ 3) ⊕ _)).val < _ → False
    rw [finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact Nat.not_lt_of_ge (Nat.le_add_right _ _)

abbrev RawRootSlot := ℕ × ℕ × ℕ
abbrev rawRootSlotEncoding : RawRootSlot ↪ List Bool := encProd encUnary (encProd encUnary encUnary)

def rawRootSlot {q ell W h S : ℕ} (slot : TemplateSlot q ell W h S) : RawRootSlot :=
  (slot.1.val, slot.2.1.val, (offsetEquiv q slot.2.2).val)

theorem rawRootSlot_injective {q ell W h S : ℕ} :
    Function.Injective (rawRootSlot (q := q) (ell := ell) (W := W) (h := h) (S := S)) := by
  intro a b eq
  exact Prod.ext (Fin.ext (congrArg Prod.fst eq))
    (Prod.ext (Fin.ext (congrArg (fun p => p.2.1) eq))
      ((offsetEquiv q).injective (Fin.ext (congrArg (fun p => p.2.2) eq))))

def rawRootFormulaType (d : RootAdviceDimensions) (f slot : ℕ) : ℕ :=
  wireCoinCount d.q d.draw + maskTypeCount d.q d.draw d.group + f * formulaSlotCount d.padding d.shareIndex d.locals + slot

theorem computable_rootAdviceFormulaSlotCount :
    ComputableInPolyTime (fun d : RootAdviceDimensions => formulaSlotCount d.padding d.shareIndex d.locals)
      rootAdviceDimensionsEncoding encUnary :=
  unary_add' ((unary_pow 2).comp (unary_add' computable_rootAdvicePadding (const 2)))
    (unary_mul' computable_rootAdviceScalarCount computable_rootAdviceEdgeCount)

theorem computable_rawRootFormulaType {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {f slot : α → ℕ}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (hf : ComputableInPolyTime f enc encUnary) (hs : ComputableInPolyTime slot enc encUnary) :
    ComputableInPolyTime (fun p => rawRootFormulaType (d p) (f p) (slot p)) enc encUnary :=
  unary_add' (unary_add' (unary_add' (computable_rootAdviceWireCoins.comp hd)
    (unary_mul' (computable_rootAdviceScalars.comp hd) (computable_rootAdviceMaskWidth.comp hd)))
    (unary_mul' hf (computable_rootAdviceFormulaSlotCount.comp hd))) hs

theorem rawRootFormulaType_eq {q ell W h S X : ℕ}
    (f : Fin (encodedBitCount q ell W (h + 1)))
    (slot : FormulaSlot (formulaPaddingIndex S) h (JLoc q ell W)) :
    rawRootFormulaType (q, ell, W, h, S, X, Routing.M q) f.val (formulaSlotIndex _ _ _ slot).val =
      (formulaSlot (S₀ := S) f slot).val := by
  unfold rawRootFormulaType formulaSlot
  rw [Fin.val_natAdd, finProdFinEquiv_apply_val]
  ac_rfl

def rawRootMaskType (d : RootAdviceDimensions) (f row col : ℕ) : ℕ :=
  rawRootFormulaType d f (row * (d.padding + 2) + col)

theorem computable_rawRootMaskType {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {f row col : α → ℕ}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (hf : ComputableInPolyTime f enc encUnary) (hr : ComputableInPolyTime row enc encUnary)
    (hc : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun p => rawRootMaskType (d p) (f p) (row p) (col p)) enc encUnary :=
  computable_rawRootFormulaType hd hf
    (unary_add' (unary_mul' hr (unary_add' (computable_rootAdvicePadding.comp hd) (const 2))) hc)

theorem rawRootMaskType_eq {q ell W h S X : ℕ}
    (f : Fin (encodedBitCount q ell W (h + 1))) (p : SharingPosition (formulaPaddingIndex S)) :
    rawRootMaskType (q, ell, W, h, S, X, Routing.M q) f.val p.1.val p.2.val =
      (formulaMaskSlot (S₀ := S) f p).val := by
  rw [← rawRootFormulaType_eq (X := X)]
  unfold rawRootMaskType
  congr 1
  change _ = (finSumFinEquiv (Sum.inl _ : Fin (sharingMaskBlock (formulaPaddingIndex S)) ⊕ _)).val
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd, Equiv.refl_apply, Fin.val_castLE, finProdFinEquiv_apply_val]
  ac_rfl

def rawRootEdgeType (d : RootAdviceDimensions) (f row col edge : ℕ) : ℕ :=
  rawRootFormulaType d f (sharingMaskBlock d.padding + (row * (d.padding + 2) + col) * rootAdviceEdgeCount d + edge)

theorem computable_rawRootEdgeType {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {f row col edge : α → ℕ}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (hf : ComputableInPolyTime f enc encUnary) (hr : ComputableInPolyTime row enc encUnary)
    (hc : ComputableInPolyTime col enc encUnary) (he : ComputableInPolyTime edge enc encUnary) :
    ComputableInPolyTime (fun p => rawRootEdgeType (d p) (f p) (row p) (col p) (edge p)) enc encUnary := by
  have size := unary_add' (computable_rootAdvicePadding.comp hd) (const 2)
  have position := unary_add' (unary_mul' hr size) hc
  exact computable_rawRootFormulaType hd hf
    (unary_add' (unary_add' ((unary_pow 2).comp size)
      (unary_mul' position (computable_rootAdviceEdgeCount.comp hd))) he)

theorem rawRootEdgeType_eq {q ell W h S X : ℕ}
    (f : Fin (encodedBitCount q ell W (h + 1))) (p : SharingPosition (formulaPaddingIndex S))
    (e : TreeEdge (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))) :
    rawRootEdgeType (q, ell, W, h, S, X, Routing.M q) f.val p.1.val p.2.val (treeEdgeIndex _ e).val =
      (formulaSlot (S₀ := S) f (.inr (p, e))).val := by
  rw [← rawRootFormulaType_eq (X := X)]
  unfold rawRootEdgeType
  congr 1
  change _ = (finSumFinEquiv (Sum.inr (finProdFinEquiv (finProdFinEquiv p, treeEdgeIndex _ e)) :
    Fin (sharingMaskBlock (formulaPaddingIndex S)) ⊕ _)).val
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  change _ = sharingMaskBlock (formulaPaddingIndex S) +
    ((treeEdgeIndex _ e).val + rootAdviceEdgeCount (q, ell, W, h, S, X, Routing.M q) *
      (p.2.val + (formulaPaddingIndex S + 2) * p.1.val))
  ac_rfl

end Obfuscation.FE1.PublicWorkNetwork

end
