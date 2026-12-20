module

public import Obfuscation.Lib.FE1.OrderEncryptionTapeLaw
import Obfuscation.Lib.FE1.OrderTapePacking
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's `finProdFinEquiv_apply_val`, finite indices and
natural multiplication monotonicity, `Equiv.piCongrRight`, `Equiv.curry`,
and uniformity under `PMF.uniformOfFintype_map_equiv`.
Checks that the native selector reads precisely its own independently packed
shift, mask, matrix, and column words in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {F : def_pairing} {κ : ℕ} {C : Configuration} {I : Instance} {o : ℕ}

namespace SelectionInstructions

variable (node : SelectionInstructions)

theorem shiftOrdinal_lt (pair : node.Omission) (side : Fin 2) :
    (pair.1.val * node.matchings + pair.2.val) * 2 + side.val < 2 * node.triples := by
  let ix := finProdFinEquiv (finProdFinEquiv pair, side)
  have hi := ix.isLt
  simp only [ix, finProdFinEquiv_apply_val] at hi
  unfold triples
  simpa only [Nat.mul_comm, Nat.add_comm, Nat.mul_left_comm] using hi

theorem maskOrdinal_lt (pair : node.Omission) (side : Fin 3) :
    (pair.1.val * node.matchings + pair.2.val) * 3 + side.val < 3 * node.triples := by
  let ix := finProdFinEquiv (finProdFinEquiv pair, side)
  have hi := ix.isLt
  simp only [ix, finProdFinEquiv_apply_val] at hi
  unfold triples
  simpa only [Nat.mul_comm, Nat.add_comm, Nat.mul_left_comm] using hi

theorem matrixOrdinal_lt (bit : SelectorPayloadBit F κ) (g : Fin node.grids)
    (digit : SelectorDigit node.matchingCap) (i j : Fin 2) :
    (((bit.val * node.grids + g.val) * node.digitBase + digit.val) * 2 + i.val) * 2 + j.val <
      SelectorPayloadLength F κ * node.digitBase * (4 * node.grids) := by
  let ix := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (bit, g), digit), i), j)
  have hi : ix.val < SelectorPayloadLength F κ * node.grids * node.digitBase * 2 * 2 := ix.isLt
  have index : (((bit.val * node.grids + g.val) * node.digitBase + digit.val) * 2 + i.val) * 2 + j.val = ix.val := by
    simp only [ix, finProdFinEquiv_apply_val]
    ring
  rw [index]
  exact hi.trans_le (by ring_nf; exact le_rfl)

theorem columnOrdinal_lt (bit : SelectorPayloadBit F κ) (m : Fin node.matchings)
    (digit : SelectorDigit node.matchingCap) (i : Fin 2) :
    ((bit.val * node.matchings + m.val) * node.digitBase + digit.val) * 2 + i.val <
      SelectorPayloadLength F κ * node.digitBase * (2 * node.matchings) := by
  let ix := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (bit, m), digit), i)
  have hi : ix.val < SelectorPayloadLength F κ * node.matchings * node.digitBase * 2 := ix.isLt
  have index : ((bit.val * node.matchings + m.val) * node.digitBase + digit.val) * 2 + i.val = ix.val := by
    simp only [ix, finProdFinEquiv_apply_val]
    ring
  rw [index]
  exact hi.trans_le (by ring_nf; exact le_rfl)

theorem selectorDrawWords_eq_local (F : def_pairing) (κ ellP : ℕ) (large small : List Bool)
    (read : ∀ (width start : ℕ), start + width ≤ node.drawWidth F κ ellP →
      tapeWord width (node.tapeStart + start) large = tapeWord width start small) :
    node.selectorDrawWords F κ ellP large = ({node with tapeStart := 0} : SelectionInstructions).selectorDrawWords F κ ellP small := by
  let L := SelectorPayloadLength F κ
  let D := node.digitBase
  let shift := node.shiftWidth
  let mask := 3 * ellP * node.triples
  let mat := L * D * (4 * node.grids)
  let col := L * D * (2 * node.matchings)
  have length : node.drawWidth F κ ellP = shift + mask + mat * ellP + col * ellP := by
    unfold SelectionInstructions.drawWidth LengthChoice.selectionTapeBits shift mask mat col
    change shift + ellP * Bilinear.selectorFieldDrawCount L D node.grids node.matchings + mask = _
    unfold Bilinear.selectorFieldDrawCount
    ring
  have shifts (pair : node.Omission) (side : Fin 2) :
      tapeWord node.digitWidth (node.shiftStart pair side) large =
        tapeWord node.digitWidth (({node with tapeStart := 0} : SelectionInstructions).shiftStart pair side) small := by
    let j := (pair.1.val * node.matchings + pair.2.val) * 2 + side.val
    change tapeWord node.digitWidth (node.tapeStart + j * node.digitWidth) large =
      tapeWord node.digitWidth (0 + j * node.digitWidth) small
    rw [Nat.zero_add]
    apply read
    rw [length, ← Nat.succ_mul]
    have h := Nat.mul_le_mul_right node.digitWidth (Nat.succ_le_of_lt (node.shiftOrdinal_lt pair side))
    have eq : (2 * node.triples) * node.digitWidth = shift := by unfold shift; ring
    change j.succ * node.digitWidth ≤ _ at h
    rw [eq] at h
    omega
  have masks (pair : node.Omission) (side : Fin 3) :
      tapeWord ellP (node.maskStart ellP pair side) large =
        tapeWord ellP (({node with tapeStart := 0} : SelectionInstructions).maskStart ellP pair side) small := by
    let j := (pair.1.val * node.matchings + pair.2.val) * 3 + side.val
    change tapeWord ellP (node.tapeStart + shift + j * ellP) large =
      tapeWord ellP (0 + shift + j * ellP) small
    rw [Nat.zero_add, Nat.add_assoc (node.tapeStart)]
    apply read
    rw [length, Nat.add_assoc shift, ← Nat.succ_mul]
    have h := Nat.mul_le_mul_right ellP (Nat.succ_le_of_lt (node.maskOrdinal_lt pair side))
    have eq : (3 * node.triples) * ellP = mask := by unfold mask; ring
    change j.succ * ellP ≤ _ at h
    rw [eq] at h
    omega
  unfold selectorDrawWords
  apply (SelectorDrawWords.mk.injEq ..).mpr
  refine ⟨funext fun pair => Prod.ext (shifts pair 0) (shifts pair 1), ?_, ?_,
    funext fun pair => Prod.ext (masks pair 0) (funext fun i => masks pair i.succ)⟩
  · funext bit grid digit i j
    let index := (((bit.val * node.grids + grid.val) * D + digit.val) * 2 + i.val) * 2 + j.val
    change tapeWord ellP (node.tapeStart + shift + mask + index * ellP) large =
      tapeWord ellP (0 + shift + mask + index * ellP) small
    rw [Nat.zero_add, Nat.add_assoc (node.tapeStart), Nat.add_assoc (node.tapeStart)]
    apply read
    have h := Nat.mul_le_mul_right ellP (Nat.succ_le_of_lt (node.matrixOrdinal_lt bit grid digit i j))
    change index.succ * ellP ≤ mat * ellP at h
    rw [Nat.succ_mul] at h
    rw [length]
    omega
  · funext bit matching digit i
    let index := ((bit.val * node.matchings + matching.val) * D + digit.val) * 2 + i.val
    have startEq (a : ℕ) : a + shift + mask + ellP * L * D * (4 * node.grids) + index * ellP =
        a + (shift + mask + mat * ellP + index * ellP) := by unfold mat; ring
    change tapeWord ellP (node.tapeStart + shift + mask + ellP * L * D * (4 * node.grids) + index * ellP) large =
      tapeWord ellP (0 + shift + mask + ellP * L * D * (4 * node.grids) + index * ellP) small
    rw [startEq, startEq, Nat.zero_add]
    apply read
    have h := Nat.mul_le_mul_right ellP (Nat.succ_le_of_lt (node.columnOrdinal_lt bit matching digit i))
    change index.succ * ellP ≤ col * ellP at h
    rw [Nat.succ_mul] at h
    rw [length]
    omega


/-- The three mask draws at a single public omission. -/
def maskDraws {R : Type} (words : Fin (3 * node.triples) → R) (pair : node.Omission) :
    R × (Fin 2 → R) :=
  let index := fun side : Fin 3 =>
    (⟨(pair.1.val * node.matchings + pair.2.val) * 3 + side.val, node.maskOrdinal_lt pair side⟩ :
      Fin (3 * node.triples))
  (words (index 0), fun i => words (index i.succ))


private def maskIndexEquiv : node.Omission × Fin 3 ≃ Fin (3 * node.triples) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin 3))).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm node.triples 3)))

private theorem maskIndexEquiv_val (pair : node.Omission) (side : Fin 3) :
    (node.maskIndexEquiv (pair, side)).val = (pair.1.val * node.matchings + pair.2.val) * 3 + side.val := by
  change (finProdFinEquiv (finProdFinEquiv pair, side)).val = _
  simp only [finProdFinEquiv_apply_val]
  ring

private def maskDrawEquiv (R : Type) :
    (Fin (3 * node.triples) → R) ≃ (node.Omission → R × (Fin 2 → R)) :=
  let unpack := (Fin.appendEquiv (α := R) 1 2).symm.trans
    ((Equiv.funUnique (Fin 1) R).prodCongr (Equiv.refl (Fin 2 → R)))
  (Equiv.arrowCongr node.maskIndexEquiv.symm (Equiv.refl R)).trans
    ((Equiv.curry node.Omission (Fin 3) R).trans (Equiv.piCongrRight fun _ => unpack))

private theorem maskDrawEquiv_apply {R : Type} (raw : Fin (3 * node.triples) → R) :
    node.maskDrawEquiv R raw = node.maskDraws raw := by
  funext pair
  apply Prod.ext
  · change raw (node.maskIndexEquiv (pair, 0)) = _
    exact congrArg raw (Fin.ext (node.maskIndexEquiv_val pair 0))
  · funext i
    change raw (node.maskIndexEquiv (pair, Fin.natAdd 1 i)) = _
    have hi : Fin.natAdd 1 i = i.succ := Fin.ext (by simp only [Fin.val_natAdd, Fin.val_succ]; omega)
    rw [hi]
    exact congrArg raw (Fin.ext (node.maskIndexEquiv_val pair i.succ))

theorem uniformMaskDraws {R : Type} [Fintype R] [Nonempty R] :
    (PMF.uniformOfFintype (Fin (3 * node.triples) → R)).map node.maskDraws =
      PMF.uniformOfFintype (node.Omission → R × (Fin 2 → R)) := by
  rw [← show (node.maskDrawEquiv R : (Fin (3 * node.triples) → R) → _) = node.maskDraws from
    funext node.maskDrawEquiv_apply, PMF.uniformOfFintype_map_equiv]

theorem selectorMasksOfPacked {old next : F.Desc κ} (width : ℕ) (coins : SelectorTapeDraws F κ old next node)
    (oldFit : F.order κ old ≤ 2 ^ width) :
    ((({node with tapeStart := 0} : SelectionInstructions).selectorDrawWords F κ width
      (packSelectorTape width coins)).toCoins old next).masks = node.maskDraws coins.2.1 := by
  let shifts := List.ofFn coins.1
  let masks := packedScalarWords width coins.2.1
  let weights := packedScalarWords width coins.2.2
  have read (pair : node.Omission) (side : Fin 3) :
      let j := (⟨(pair.1.val * node.matchings + pair.2.val) * 3 + side.val,
        node.maskOrdinal_lt pair side⟩ : Fin (3 * node.triples))
      (modPDraw (tapeWord width (node.shiftWidth + j.val * width)
        (packSelectorTape width coins)) : F.Scalar κ old) = coins.2.1 j := by
    intro j
    have hfits : j.val * width + width ≤ masks.length := by
      rw [packedScalarWords_length, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ j.isLt
    have offset : node.shiftWidth + j.val * width = shifts.length + j.val * width := by
      rw [List.length_ofFn]
    change (modPDraw (tapeWord width (node.shiftWidth + j.val * width)
      ((shifts ++ masks) ++ weights)) : F.Scalar κ old) = coins.2.1 j
    rw [offset, List.append_assoc, tapeWord_after_prefix, tapeWord_before_suffix _ _ hfits,
      tapeWord_packedScalarWords, modPDraw_pairingNatWord oldFit]
  funext pair
  apply Prod.ext
  · simpa only [SelectorDrawWords.toCoins, selectorDrawWords, maskStart, maskDraws, shiftWidth, digitWidth, triples, Nat.zero_add] using read pair 0
  · funext i
    simpa only [SelectorDrawWords.toCoins, selectorDrawWords, maskStart, maskDraws, shiftWidth, digitWidth, triples, Nat.zero_add] using read pair i.succ

end SelectionInstructions


theorem selectorDrawWords_fromPacked (S : SetupPlan C I o) (coins : EncryptionTapeDraws S)
    (t : Fin C.levels) (i : Fin (S.plan.instructions.levels t).selectors.length)
    (atLevel : (S.plan.instructions.levels t).rowStart =
      S.plan.instructions.prefixWidth + ∑ prior : Fin C.levels, if prior < t then
        6 * C.scalarTapeWidth I + ((S.plan.instructions.levels prior).selectors.map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum else 0)
    (atNode : ((S.plan.instructions.levels t).selectors.get i).tapeStart =
      (S.plan.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I +
      (((S.plan.instructions.levels t).selectors.take i.val).map fun node =>
        node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum) :
    let node := (S.plan.instructions.levels t).selectors.get i
    node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (packEncryptionTape S coins) =
      ({node with tapeStart := 0} : SelectionInstructions).selectorDrawWords C.pairing (C.groupIndex I)
        (C.scalarTapeWidth I) (packSelectorTape (C.scalarTapeWidth I) ((coins.2 t).2 i)) := by
  dsimp only
  apply SelectionInstructions.selectorDrawWords_eq_local
  intro width start fits
  apply packEncryptionTape_readSelector S coins t i width start _ atLevel atNode
  rwa [packSelectorTape_length]

end Obfuscation.FE1

end
