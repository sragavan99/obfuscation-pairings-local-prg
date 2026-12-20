module

public import Obfuscation.Lib.FE1.OrderDrawDistance
public import Obfuscation.Lib.FE1.OrderSelectorTapeLaw
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib and Lean's `Fin.castAdd`, `Fin.natAdd`, `finProdFinEquiv`,
`List.sum_take_ofFn`, `List.ofFn_getElem_eq_map`, and natural index arithmetic.
Checks that each bounded field block is read at its native address before reduction.
-/

public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem readFairSetup (S : SetupPlan C I o) (words : FairSetupDraws S) (t : Fin C.levels)
    (j : Fin (S.quadScalarCount t)) :
    tapeWord (C.scalarTapeWidth I) (S.levelTapeStart t + j.val * C.scalarTapeWidth I)
      (packFairSetup S words) = words t j := by
  unfold SetupPlan.levelTapeStart SetupPlan.levelTapeWidth packFairSetup
  simp_rw [← packFairBlock_length (words _)]
  rw [tapeWord_flatten_at (fun s => packFairBlock (words s)) t (by
    rw [packFairBlock_length, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)), tapeWord_packFairBlock]

theorem setupTape_canonical (S : SetupPlan C I o) (words : FairSetupDraws S) (t : Fin C.levels)
    (fit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    S.setupTape t (packFairSetup S words) =
      S.setupTape t (SetupDrawTail S (reduceSetupDraws S words)) := by
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let w := C.scalarTapeWidth I
  have agree (j : Fin (S.quadScalarCount t)) :
      (modPDraw (tapeWord w (S.levelTapeStart t + j.val * w) (packFairSetup S words)) :
        C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      modPDraw (tapeWord w (S.levelTapeStart t + j.val * w)
        (packFairSetup S (encodeSetupDraws S (reduceSetupDraws S words)))) := by
    rw [readFairSetup, readFairSetup]
    exact (modPDraw_pairingNatWord fit _).symm
  change S.setupTape t (packFairSetup S words) =
    S.setupTape t (packFairSetup S (encodeSetupDraws S (reduceSetupDraws S words)))
  dsimp only [SetupPlan.setupTape]
  apply (QuadSetupTape.mk.injEq ..).mpr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j
  · let index := Fin.castAdd (3 * (2 * v + 2 * u))
      (Fin.castAdd (2 * v) (Fin.castAdd (2 * u) (finProdFinEquiv (i, j))))
    simpa only [index, Fin.val_castAdd, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using agree index
  · let index := Fin.castAdd (3 * (2 * v + 2 * u))
      (Fin.castAdd (2 * v) (Fin.natAdd 6 (finProdFinEquiv (i, j))))
    simpa only [index, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using agree index
  · let index := Fin.castAdd (3 * (2 * v + 2 * u))
      (Fin.natAdd (6 + 2 * u) (finProdFinEquiv (i, j)))
    simpa only [index, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using agree index
  · let index := Fin.natAdd (6 + 2 * u + 2 * v) (finProdFinEquiv (i, quadStackIndexEquiv u v j))
    have address : index.val = 6 + 2 * u + 2 * v + i.val * (2 * v + 2 * u) + (quadStackIndexEquiv u v j).val := by
      simp only [index, Fin.val_natAdd, finProdFinEquiv_apply_val, Nat.mul_comm]
      ac_rfl
    have h := agree index
    rw [address] at h
    exact h

abbrev levelTapeWidth (S : SetupPlan C I o) (t : Fin C.levels) : ℕ :=
  6 * C.scalarTapeWidth I + ((S.plan.instructions.levels t).selectors.map fun node =>
    node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum

abbrev HasOrderRowOffsets (S : SetupPlan C I o) : Prop :=
  ∀ t : Fin C.levels, (S.plan.instructions.levels t).rowStart =
    S.plan.instructions.prefixWidth + ∑ s : Fin C.levels, if s < t then levelTapeWidth S s else 0

abbrev HasOrderSelectorOffsets (S : SetupPlan C I o) : Prop :=
  ∀ (t : Fin C.levels) (i : Fin (S.plan.instructions.levels t).selectors.length),
    ((S.plan.instructions.levels t).selectors.get i).tapeStart =
      (S.plan.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I +
      (((S.plan.instructions.levels t).selectors.take i.val).map fun node =>
        node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum

private theorem readFairLevel (S : SetupPlan C I o) (words : FairEncryptionDraws S)
    (offsets : HasOrderRowOffsets S) (t : Fin C.levels) (width start : ℕ)
    (fits : start + width ≤ levelTapeWidth S t) :
    tapeWord width ((S.plan.instructions.levels t).rowStart + start) (packFairEncryption S words) =
      tapeWord width start (packFairLevel S t (words.2 t)) := by
  let chunks := fun s : Fin C.levels => packFairLevel S s (words.2 s)
  have len (s : Fin C.levels) : (chunks s).length = levelTapeWidth S s := packFairLevel_length S s (words.2 s)
  have address : (S.plan.instructions.levels t).rowStart + start =
      (List.ofFn words.1).length + ((∑ s : Fin C.levels, if s < t then (chunks s).length else 0) + start) := by
    simp only [offsets t, List.length_ofFn, len, Nat.add_assoc]
  rw [address, show packFairEncryption S words = List.ofFn words.1 ++ (List.ofFn chunks).flatten from rfl,
    tapeWord_after_prefix]
  exact tapeWord_flatten_at chunks t (by simpa only [len] using fits)

theorem readFairRow (S : SetupPlan C I o) (words : FairEncryptionDraws S)
    (offsets : HasOrderRowOffsets S) (t : Fin C.levels) (j : Fin 6) :
    tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels t).rowStart + j.val * C.scalarTapeWidth I)
      (packFairEncryption S words) = (words.2 t).1 j := by
  let w := C.scalarTapeWidth I
  have fits : j.val * w + w ≤ 6 * w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  rw [readFairLevel S words offsets t w _ (fits.trans (Nat.le_add_right _ _))]
  unfold packFairLevel
  rw [tapeWord_before_suffix _ _ (by simpa only [packFairBlock_length] using fits), tapeWord_packFairBlock]

set_option maxHeartbeats 800000 in
private theorem readFairSelector (S : SetupPlan C I o) (words : FairEncryptionDraws S)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (t : Fin C.levels) (i : Fin (S.plan.instructions.levels t).selectors.length) (width start : ℕ)
    (fits : start + width ≤ ((S.plan.instructions.levels t).selectors.get i).drawWidth
      C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) :
    tapeWord width (((S.plan.instructions.levels t).selectors.get i).tapeStart + start)
      (packFairEncryption S words) = tapeWord width start (packFairSelector ((words.2 t).2 i)) := by
  let nodes := (S.plan.instructions.levels t).selectors
  let drawWidth := fun node : SelectionInstructions => node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  let chunks := fun j : Fin nodes.length => packFairSelector ((words.2 t).2 j)
  let passed := ((nodes.take i.val).map drawWidth).sum
  let rows := packFairBlock (words.2 t).1
  have hRows : rows.length = 6 * C.scalarTapeWidth I := packFairBlock_length _
  have hChunks (j : Fin nodes.length) : (chunks j).length = drawWidth (nodes.get j) := packFairSelector_length _
  have passedSum : passed = ∑ j : Fin nodes.length, if j < i then (chunks j).length else 0 := by
    have hs : nodes.map drawWidth = List.ofFn fun j => drawWidth (nodes.get j) :=
      (List.ofFn_getElem_eq_map nodes drawWidth).symm
    unfold passed
    rw [List.map_take, hs, List.sum_take_ofFn, Finset.sum_filter]
    simp_rw [hChunks]
    rfl
  have hBound : passed + drawWidth (nodes.get i) ≤ (nodes.map drawWidth).sum := by
    have h := congrArg (fun xs : List SelectionInstructions => (xs.map drawWidth).sum)
      (List.take_append_drop (i.val + 1) nodes)
    rw [List.take_succ_eq_append_getElem i.isLt] at h
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      Nat.add_zero] at h
    change passed + drawWidth (nodes.get i) + _ = _ at h
    omega
  have hLength : rows.length + (passed + start) + width ≤ levelTapeWidth S t := by
    change start + width ≤ drawWidth (nodes.get i) at fits
    change _ ≤ 6 * C.scalarTapeWidth I + (nodes.map drawWidth).sum
    omega
  have address : ((S.plan.instructions.levels t).selectors.get i).tapeStart + start =
      (S.plan.instructions.levels t).rowStart + (rows.length + (passed + start)) := by
    rw [selectorOffsets t i, hRows]
    change _ + _ + passed + start = _ + (_ + (passed + start))
    ac_rfl
  rw [address, readFairLevel S words rowOffsets t width _ hLength]
  change tapeWord width (rows.length + (passed + start)) (rows ++ (List.ofFn chunks).flatten) = _
  rw [tapeWord_after_prefix, passedSum, tapeWord_flatten_at chunks i (by rwa [hChunks])]

theorem fairSelectorWords_eq_local (S : SetupPlan C I o) (words : FairEncryptionDraws S)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (t : Fin C.levels) (i : Fin (S.plan.instructions.levels t).selectors.length) :
    let node := (S.plan.instructions.levels t).selectors.get i
    node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (packFairEncryption S words) =
      ({node with tapeStart := 0} : SelectionInstructions).selectorDrawWords C.pairing (C.groupIndex I)
        (C.scalarTapeWidth I) (packFairSelector ((words.2 t).2 i)) := by
  dsimp only
  apply SelectionInstructions.selectorDrawWords_eq_local
  exact readFairSelector S words rowOffsets selectorOffsets t i

end Obfuscation.FE1

end
