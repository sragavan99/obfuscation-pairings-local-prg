module

public import Obfuscation.Lib.FE1.PaddedRootAdviceMiddle
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Algebra.CharP.Two

/-!
Outside Lean: cslib-frontier's `mapToBitsWithInput` and `bitsFoldlWithInput`,
and mathlib's `Equiv.sum_comp`, `Fintype.sum_prod_type` and binary-field addition.
Checks the parity of all connector incidences in the public root truth table.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Routing Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

abbrev RawRootReadout := List RawRootSlot × List Bool
abbrev rawRootReadoutEncoding : RawRootReadout ↪ List Bool := encProd rawRootSlotsEncoding encBits
abbrev RawRootEdgeInput := RawRootEmissionInput × RawRootReadout
abbrev rawRootEdgeInputEncoding : RawRootEdgeInput ↪ List Bool :=
  encProd rawRootEmissionInputEncoding rawRootReadoutEncoding

def rawRootReadout (columns : RawRootReadout) (slot : RawRootSlot) : Bool :=
  rawRootBitsRead columns.1 columns.2 slot

def rawRootEdgeBit (p : RawRootEdgeInput) (ordinal : ℕ) : Bool :=
  let (d, f, pos, v) := p.1
  let (share, edge) := rootOrdinalPair (rootAdviceEdgeCount d) ordinal
  let ends := rawRootConnectorEnds d share edge
  let bit := rawRootReadout p.2 (share, rawRootEdgeType d f pos.1 pos.2 edge, 0)
  ((ends.1 == v) && bit) ^^ ((ends.2 == v) && bit)

theorem computable_rawRootEdgeBit :
    ComputableInPolyTime (fun p : RawRootEdgeInput × ℕ => rawRootEdgeBit p.1 p.2)
      (encProd rawRootEdgeInputEncoding encUnary) encBool := by
  let p := id' (encIn := encProd rawRootEdgeInputEncoding encUnary)
  let em := p.fst'.fst'
  let dim := em.fst'
  let vertex := em.snd'.snd'.snd'
  let position := em.snd'.snd'.fst'
  have pair := computable_rootOrdinalPair (computable_rootAdviceEdgeCount.comp dim) p.snd'
  have ends := computable_rawRootConnectorEnds.comp (dim.prod pair)
  have typ := computable_rawRootEdgeType dim em.snd'.fst' position.fst' position.snd' pair.snd'
  have slot := pair.fst'.prod (typ.prod (const (encOut := encUnary) 0))
  have value := computable_rawRootBitsRead.comp (p.fst'.snd'.prod slot)
  have first := bool_and.comp ((unary_beq ends.fst' vertex).prod value)
  have second := bool_and.comp ((unary_beq ends.snd' vertex).prod value)
  exact bool_xor.comp (first.prod second)

def rawRootEdgeParity (p : RawRootEdgeInput) : Bool :=
  (((List.range (p.1.1.shares * rootAdviceEdgeCount p.1.1)).map (rawRootEdgeBit p)).foldl Bool.xor false)

theorem computable_rawRootEdgeParity :
    ComputableInPolyTime rawRootEdgeParity rawRootEdgeInputEncoding encBool := by
  let d := (id' (encIn := rawRootEdgeInputEncoding)).fst'.fst'
  have count := unary_mul' (computable_rootAdviceShares.comp d) (computable_rootAdviceEdgeCount.comp d)
  exact bitsFoldlWithInput Bool.xor (mapToBitsWithInput (f := rawRootEdgeBit) (range.comp count)
    computable_rawRootEdgeBit) (const false)

theorem rootAdvice_bitValue_xor (a b : Bool) : bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> rfl

theorem rootAdvice_bitValue_and (a b : Bool) : bitValue (a && b) = bitValue a * bitValue b := by
  cases a <;> cases b <;> simp [bitValue]

private theorem bitValue_foldl_rootAdvice (bits : List Bool) (acc : Bool) :
    bitValue (bits.foldl Bool.xor acc) = bitValue acc + (bits.map bitValue).sum := by
  induction bits generalizing acc with
  | nil => simp
  | cons bit tail ih => simp only [List.foldl_cons, ih, rootAdvice_bitValue_xor, List.map_cons, List.sum_cons, add_assoc]

theorem rawRootEdgeParity_eq {q ell W h S X : ℕ} (cell : SharingCell (Routing.M q))
    (bits : def_bits 6) (emission : Emission q ell W h S) :
    bitValue (rawRootEdgeParity (((q, ell, W, h, S, X, Routing.M q), emission.1.val,
      (emission.2.1.1.val, emission.2.1.2.val), (scalarVertexOrdinal _ _ _ emission.2.2).val),
      rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q) (templateOrdinal _ _ _ _ _ (.inl emission)).val,
      List.ofFn bits)) =
      ∑ u, connectorIncidence u (fun edge => edgeAt (nativeRootBitOutput cell (.inl emission) bits) cell
        emission.1 u emission.2.1 edge) emission.2.2 := by
  let template : Template q ell W h S := .inl emission
  let d : RootAdviceDimensions := (q, ell, W, h, S, X, Routing.M q)
  let n := formulaPaddingIndex S
  let j := JLoc q ell W
  let E := TreeEdge (connectorLeafCount n h j)
  let O := treeEdgeCount (connectorLeafCount n h j)
  let b := treeEdgeIndex (connectorLeafCount n h j)
  let e : Fin (h + 1) × E ≃ Fin ((h + 1) * O) := (Equiv.prodCongr (Equiv.refl _) b).trans finProdFinEquiv
  let init : RawRootEdgeInput := ((d, emission.1.val, (emission.2.1.1.val, emission.2.1.2.val),
    (scalarVertexOrdinal n h j emission.2.2).val), rawRootTemplateSlots d (templateOrdinal _ _ _ _ _ template).val,
      List.ofFn bits)
  let pad (u : Fin (h + 1)) (edge : E) := edgeAt (nativeRootBitOutput cell template bits) cell emission.1 u emission.2.1 edge
  change bitValue (rawRootEdgeParity init) = ∑ u, connectorIncidence u (pad u) emission.2.2
  unfold rawRootEdgeParity
  rw [bitValue_foldl_rootAdvice, List.map_map]
  simp only [bitValue, Bool.false_eq_true, ite_false, zero_add] at ⊢
  change ((List.range ((h + 1) * O)).map (bitValue ∘ rawRootEdgeBit init)).sum = _
  rw [← ofFn_val_eq_range, List.map_ofFn, List.sum_ofFn, ← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro share _
  unfold connectorIncidence incidence
  apply Finset.sum_congr rfl
  intro edge _
  let v := emission.2.2
  have he : (e (share, edge)).val = (finProdFinEquiv (share, b edge)).val := rfl
  have ends := rawRootConnectorEnds_eq (q := q) (ell := ell) (W := W) (h := h) (S := S) (X := X) share edge
  have code : rootOrdinalPair (rootAdviceEdgeCount d) (e (share, edge)).val = (share.val, (b edge).val) :=
    he ▸ rootOrdinalPair_prod (share, b edge)
  let typ := formulaSlot (S₀ := S) emission.1 (.inr (emission.2.1, edge))
  have hBit : rawRootReadout (rawRootTemplateSlots d (templateOrdinal _ _ _ _ _ template).val, List.ofFn bits)
      (share.val, rawRootEdgeType d emission.1.val emission.2.1.1.val emission.2.1.2.val (b edge).val, 0) =
        nativeRootBitOutput cell template bits share typ cell.2 cell.1 := by
    unfold rawRootReadout
    rw [rawRootEdgeType_eq, rawRootTemplateSlots_eq]
    change rawRootBitsRead _ _ (rawRootSlot ((share, typ, none) : TemplateSlot q ell W h S)) = _
    rw [rawRootBitsRead_eq, nativeRootBitOutput_at_cell]
  change bitValue (rawRootEdgeBit init (e (share, edge)).val) = _
  let pair := rootOrdinalPair (rootAdviceEdgeCount d) (e (share, edge)).val
  change bitValue (let ends := rawRootConnectorEnds d pair.1 pair.2
    let vertex := (scalarVertexOrdinal n h j v).val
    let bit := rawRootReadout
      (rawRootTemplateSlots d (templateOrdinal _ _ _ _ _ template).val, List.ofFn bits)
      (pair.1, rawRootEdgeType d emission.1.val emission.2.1.1.val emission.2.1.2.val pair.2, 0)
    ((ends.1 == vertex) && bit) ^^ ((ends.2 == vertex) && bit)) = _
  rw [show pair = _ from code]
  dsimp only [Prod.fst, Prod.snd]
  rw [ends, hBit, rootAdvice_bitValue_xor]
  dsimp only [n, j, v, typ]
  simp only [beq_eq_decide, Fin.val_inj, Equiv.apply_eq_iff_eq, rootAdvice_bitValue_and]
  unfold pad edgeAt slotBit
  by_cases ha : (connectorEdgeEnds share edge).1 = emission.2.2 <;>
    by_cases hb : (connectorEdgeEnds share edge).2 = emission.2.2 <;>
    simp [ha, hb, bitValue]

end Obfuscation.FE1.PublicWorkNetwork

end
