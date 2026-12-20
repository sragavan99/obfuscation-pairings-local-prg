module

public import Obfuscation.Lib.FE1.OrderFairTapeRead
import Obfuscation.Lib.FE1.OrderQuadCodec
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's finite-index arithmetic and `RingEquiv.injective`,
with Lean's function and product extensionality.
Checks that canonicalizing a selector's field words preserves its shifts,
encoded masks, matrix and column entries.
-/

public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ width r : ℕ} {G M : Type}

theorem draw_canonical_residue (d : F.Desc κ) (fit : F.order κ d ≤ 2 ^ width) (word : def_bits width) :
    let group := EncodedGroup.ofDescription F κ d
    group.draw word = group.draw (pairingNatWord width ((modPDraw word : F.Scalar κ d).val)) := by
  dsimp only
  apply (EncodedGroup.scalarEquiv F κ d).injective
  rw [EncodedGroup.ofDescription_draw, EncodedGroup.ofDescription_draw, modPDraw_pairingNatWord fit]

structure SelectorDrawAgreement (old next : EncodedGroup F κ)
    (left right : SelectorDrawWords F κ r width G M) : Prop where
  shifts : left.decodedShifts = right.decodedShifts
  matrices : left.encodedMatrix next = right.encodedMatrix next
  columns : left.encodedColumn next = right.encodedColumn next
  masks : left.encodedMasks old = right.encodedMasks old

namespace SelectionInstructions

variable (node : SelectionInstructions)

private theorem readMaskWord (words : FairSelectorDraws F κ width node) (i : Fin (3 * node.triples)) :
    tapeWord width (node.shiftWidth + i.val * width) (packFairSelector words) = words.2.1 i := by
  have fits : i.val * width + width ≤ (packFairBlock words.2.1).length := by
    rw [packFairBlock_length, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right width i.isLt
  have address : node.shiftWidth + i.val * width = (List.ofFn words.1).length + i.val * width := by
    rw [List.length_ofFn]
  rw [address]
  unfold packFairSelector
  rw [List.append_assoc, tapeWord_after_prefix, tapeWord_before_suffix _ _ fits, tapeWord_packFairBlock]

theorem readWeightWord (words : FairSelectorDraws F κ width node) (i : Fin (node.weightCount F κ)) :
    tapeWord width (node.shiftWidth + 3 * width * node.triples + i.val * width)
      (packFairSelector words) = words.2.2 i := by
  have address : node.shiftWidth + 3 * width * node.triples + i.val * width =
      (List.ofFn words.1 ++ packFairBlock words.2.1).length + i.val * width := by
    simp only [List.length_append, List.length_ofFn]
    ring
  rw [address]
  unfold packFairSelector
  rw [tapeWord_after_prefix, tapeWord_packFairBlock]

set_option maxHeartbeats 800000 in
theorem selectorDrawWords_canonical {old next : F.Desc κ} (words : FairSelectorDraws F κ width node)
    (oldFit : F.order κ old ≤ 2 ^ width) (nextFit : F.order κ next ≤ 2 ^ width) :
    let localNode : SelectionInstructions := { node with tapeStart := 0 }
    SelectorDrawAgreement (EncodedGroup.ofDescription F κ old) (EncodedGroup.ofDescription F κ next)
      (localNode.selectorDrawWords F κ width (packFairSelector words))
      (localNode.selectorDrawWords F κ width (packSelectorTape width (reduceSelectorDraws (old := old) (next := next) words))) := by
  intro localNode
  let canon := encodeSelectorDraws (width := width) (reduceSelectorDraws (old := old) (next := next) words)
  change SelectorDrawAgreement (EncodedGroup.ofDescription F κ old) (EncodedGroup.ofDescription F κ next)
    (localNode.selectorDrawWords F κ width (packFairSelector words))
    (localNode.selectorDrawWords F κ width (packFairSelector canon))
  let oldGroup := EncodedGroup.ofDescription F κ old
  let nextGroup := EncodedGroup.ofDescription F κ next
  have shiftAgree (pair : node.Omission) (side : Fin 2) :
      tapeWord node.digitWidth (localNode.shiftStart pair side) (packFairSelector words) =
      tapeWord node.digitWidth (localNode.shiftStart pair side) (packFairSelector canon) := by
    let j := (pair.1.val * node.matchings + pair.2.val) * 2 + side.val
    have fits : localNode.shiftStart pair side + node.digitWidth ≤ (List.ofFn words.1).length := by
      change 0 + j * node.digitWidth + node.digitWidth ≤ _
      rw [Nat.zero_add, ← Nat.succ_mul, List.length_ofFn]
      have h := Nat.mul_le_mul_right node.digitWidth (Nat.succ_le_of_lt (node.shiftOrdinal_lt pair side))
      have eq : (2 * node.triples) * node.digitWidth = node.shiftWidth := by unfold SelectionInstructions.shiftWidth; ring
      rw [eq] at h
      exact h
    change tapeWord _ _ ((List.ofFn words.1 ++ packFairBlock words.2.1) ++ packFairBlock words.2.2) =
      tapeWord _ _ ((List.ofFn words.1 ++ packFairBlock canon.2.1) ++ packFairBlock canon.2.2)
    rw [List.append_assoc, List.append_assoc, tapeWord_before_suffix _ _ fits, tapeWord_before_suffix _ _ fits]
  have maskAgree (pair : node.Omission) (side : Fin 3) :
      oldGroup.draw (tapeWord width (localNode.maskStart width pair side) (packFairSelector words)) =
      oldGroup.draw (tapeWord width (localNode.maskStart width pair side) (packFairSelector canon)) := by
    let j : Fin (3 * node.triples) := ⟨(pair.1.val * node.matchings + pair.2.val) * 3 + side.val,
      node.maskOrdinal_lt pair side⟩
    change oldGroup.draw (tapeWord width (0 + node.shiftWidth + j.val * width) (packFairSelector words)) =
      oldGroup.draw (tapeWord width (0 + node.shiftWidth + j.val * width) (packFairSelector canon))
    rw [Nat.zero_add, node.readMaskWord words j, node.readMaskWord canon j]
    exact draw_canonical_residue old oldFit (words.2.1 j)
  have weightAgree (j : Fin (node.weightCount F κ)) :
      nextGroup.draw (tapeWord width (node.shiftWidth + 3 * width * node.triples + j.val * width) (packFairSelector words)) =
      nextGroup.draw (tapeWord width (node.shiftWidth + 3 * width * node.triples + j.val * width) (packFairSelector canon)) := by
    rw [node.readWeightWord words j, node.readWeightWord canon j]
    exact draw_canonical_residue next nextFit (words.2.2 j)
  let A := SelectorPayloadLength F κ * node.digitBase * (4 * node.grids)
  let B := SelectorPayloadLength F κ * node.digitBase * (2 * node.matchings)
  have count : node.weightCount F κ = A + B := by
    unfold SelectionInstructions.weightCount selectorWeightDrawCount Bilinear.selectorFieldDrawCount A B
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext pair
    apply Prod.ext
    · exact congrArg (Cslib.BitString.equivFin _) (shiftAgree pair 0)
    · exact congrArg (Cslib.BitString.equivFin _) (shiftAgree pair 1)
  · funext bit grid digit
    unfold SelectorDrawWords.encodedMatrix
    apply congrArg repairSelectorMatrix
    funext i j
    let index := (((bit.val * node.grids + grid.val) * node.digitBase + digit.val) * 2 + i.val) * 2 + j.val
    let k : Fin (node.weightCount F κ) := ⟨index, (node.matrixOrdinal_lt bit grid digit i j).trans_le (by rw [count]; exact Nat.le_add_right _ _)⟩
    have address : localNode.matrixStart width bit grid digit i j = node.shiftWidth + 3 * width * node.triples + k.val * width := by
      change 0 + node.shiftWidth + 3 * width * node.triples + index * width = _
      rw [Nat.zero_add]
    change nextGroup.draw (tapeWord width (localNode.matrixStart width bit grid digit i j) (packFairSelector words)) =
      nextGroup.draw (tapeWord width (localNode.matrixStart width bit grid digit i j) (packFairSelector canon))
    rw [address]
    exact weightAgree k
  · funext bit matching digit
    unfold SelectorDrawWords.encodedColumn
    apply congrArg repairSelectorColumn
    funext i
    let index := ((bit.val * node.matchings + matching.val) * node.digitBase + digit.val) * 2 + i.val
    let k : Fin (node.weightCount F κ) := ⟨A + index, by rw [count]; exact Nat.add_lt_add_left (node.columnOrdinal_lt bit matching digit i) _⟩
    have address : localNode.columnStartAt width bit matching digit i = node.shiftWidth + 3 * width * node.triples + k.val * width := by
      change 0 + node.shiftWidth + 3 * width * node.triples + width * SelectorPayloadLength F κ * node.digitBase * (4 * node.grids) + index * width =
        node.shiftWidth + 3 * width * node.triples + (A + index) * width
      unfold A
      ring
    change nextGroup.draw (tapeWord width (localNode.columnStartAt width bit matching digit i) (packFairSelector words)) =
      nextGroup.draw (tapeWord width (localNode.columnStartAt width bit matching digit i) (packFairSelector canon))
    rw [address]
    exact weightAgree k
  · funext pair
    apply Prod.ext
    · exact maskAgree pair 0
    · exact funext fun i => maskAgree pair i.succ

end SelectionInstructions

end Obfuscation.FE1

end
