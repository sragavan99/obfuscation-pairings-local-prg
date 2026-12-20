module

public import Obfuscation.Statements.def_instruction_list
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fintype.Card

/-!
Outside Lean: Lean's `Array.getElem?_eq_none`, `List.length_flatMap`, `List.any_eq_true`,
`List.sum_map_add`, and Mathlib's `List.toFinset_card_of_nodup`, `Finset.card_map`,
`List.sum_map_mul_left`, `Finset.sum_add_distrib` and `Finset.mul_sum`.
Checks the native key-column counts and the encryption tape's selector and omission charges.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Sharing ExpGarbling

variable {C : Configuration} {I : Instance}

theorem PublicPlan.columns_eq_keyColumnsAt (P : PublicPlan C I) (t : Fin C.levels) :
    let counts := P.instructions.lengthChoice C.pairing (C.groupIndex I) (C.rootBlocks I) (C.rootColumns I)
    P.columns t = counts.keyColumnsAt (C.matrixSide I)
      (emittedTemplates (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I)) (AM (C.gridLog I) (C.scalarTapeWidth I)) t := by
  by_cases h : t.val = 0
  · simp only [PublicPlan.columns, InstructionList.columns, InstructionList.keyColumnCount,
      LengthChoice.keyColumnsAt, h, ite_true, rootColumnCount, Configuration.matrixSide]
    ring
  · have ht : 0 < t.val := Nat.pos_of_ne_zero h
    simp only [PublicPlan.columns, InstructionList.columns, InstructionList.keyColumnCount,
      LengthChoice.keyColumnsAt, h, ite_false, InstructionList.incoming, InstructionList.previousLevel,
      ht, dite_true, Option.elim, InstructionList.lengthChoice, List.map_map]
    rfl

private theorem InstructionList.isOmitted_pos {k : ℕ} (ins : InstructionList k) (t : Fin k) {j : ℕ}
    (hj : ins.isOmitted t j = true) : j < (ins.levels t).second.size := by
  by_contra! h
  simp [InstructionList.isOmitted, Array.getElem?_eq_none h] at hj

private theorem PublicPlan.InstructionsCorrect.card_omitted_eq_sum {P : PublicPlan C I}
    (valid : P.InstructionsCorrect) (t : Fin C.levels) :
    (P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t).card =
      (((P.instructions.levels t).selectors).map SelectionInstructions.triples).sum := by
  let ins := P.instructions
  let selections := (ins.levels t).selectors
  let positions := selections.flatMap fun s => s.omissions.toList
  let jWidth := ins.secondCount C.pairing (C.groupIndex I) t
  let omitted := ins.omitted (F := C.pairing) (κ := C.groupIndex I) t
  obtain ⟨_, _, _, _, _, hAny, hSizes, _, _, hDistinct, _⟩ := valid.2.1 t
  have hMem (j : ℕ) : j ∈ positions ↔ ins.isOmitted t j = true := by
    rw [hAny j]
    simp only [positions, selections, ins, List.mem_flatMap, List.any_eq_true, Array.contains_iff_mem,
      Array.mem_toList_iff]
  have hMap : omitted.map Fin.valEmbedding = positions.toFinset := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact List.mem_toFinset.mpr ((hMem i.val).mpr ((Finset.mem_filter.mp hi).2))
    · intro hj
      have hj' := (hMem j).mp (List.mem_toFinset.mp hj)
      have hjWidth : j < jWidth :=
        (ins.isOmitted_pos t hj').trans_le
          ((Nat.le_add_right ..).trans (Nat.le_max_right ..))
      exact Finset.mem_map.mpr ⟨⟨j, hjWidth⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  have hLen : positions.length = (selections.map SelectionInstructions.triples).sum := by
    rw [List.length_flatMap]
    have hWidths :
        (selections.map fun s => s.omissions.toList.length) =
          selections.map SelectionInstructions.triples :=
      List.map_congr_left fun s hs => by simpa only [Array.length_toList] using (hSizes s hs).1
    rw [hWidths]
  rw [← hLen, ← List.toFinset_card_of_nodup hDistinct, ← hMap, Finset.card_map]

theorem PublicPlan.InstructionsCorrect.tapeWidth_eq_bound {P : PublicPlan C I}
    (valid : P.InstructionsCorrect) :
    let ellP := C.scalarTapeWidth I
    let counts := P.instructions.lengthChoice C.pairing (C.groupIndex I) (C.rootBlocks I) (C.rootColumns I)
    P.instructions.tapeWidth C.pairing (C.groupIndex I) ellP =
      counts.encryptTapeBound I.messageWidth (C.padBits I) (C.shares I)
        (C.matrixTypes I) (C.matrixSide I) (C.seedTapeWidth I) ellP := by
  let ellP := C.scalarTapeWidth I
  let F := C.pairing
  let κ := C.groupIndex I
  let ins := P.instructions
  let counts := ins.lengthChoice F κ (C.rootBlocks I) (C.rootColumns I)
  change ins.tapeWidth F κ ellP = counts.encryptTapeBound _ _ _ _ _ _ ellP
  have hPrefix : ins.prefixWidth = C.padBits I +
      (C.shares I - 1) * (I.messageWidth + C.padBits I) +
      C.shares I * C.matrixTypes I * C.matrixSide I * C.seedTapeWidth I := by
    rw [valid.1]
    simp [Configuration.encryptionPrefixWidth, Configuration.inputSplitWidth,
      Configuration.seedBlockCount, Configuration.extendedWidth, Configuration.padBits, Configuration.shares]
  have hLevel (t : Fin C.levels) :
      (((ins.levels t).selectors.map fun s => s.drawWidth F κ ellP)).sum =
        ((counts.selectionCounts t).map (LengthChoice.selectionTapeBits ellP)).sum +
          3 * ellP * counts.omissions t := by
    simp only [SelectionInstructions.drawWidth, List.sum_map_add, List.sum_map_mul_left, counts,
      InstructionList.lengthChoice, List.map_map, Function.comp_def]
    rw [valid.card_omitted_eq_sum t]
  unfold InstructionList.tapeWidth LengthChoice.encryptTapeBound
  simp only [hPrefix, hLevel, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

end Obfuscation.FE1

end
