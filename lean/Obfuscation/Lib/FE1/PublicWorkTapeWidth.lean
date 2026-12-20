module

public import Obfuscation.Lib.FE1.PublicWorkKeyCounts
import Obfuscation.Lib.Bilinear.Floors
import Obfuscation.Lib.FE1.PublicWorkSizes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
Checks the tape width recovered from the raw instruction records. The
selector dimensions are bounded by the matrix side and the supplied
omission list before they contribute to a unary width.
Outside Lean: cslib-frontier's `binary_min_unary'`, `unary_pow_clog_const`,
`unary_clog_const`, `mapWith`, and `unary_sum`, and Mathlib's `Fin.sum_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Bilinear

/-- The prefix occupied by B, the input shares, and the sampler tapes. -/
theorem computable_encryptionPrefixWidth (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.encryptionPrefixWidth (instanceOfShape p)) shapeEncoding encUnary :=
  unary_add' (unary_add' (computable_padBits C) (computable_inputSplitWidth C))
    (unary_mul' (computable_seedBlockCount C) (computable_seedTapeWidth C))

/-- Compute the draw width from bounded dimensions of a raw selector. -/
def rawSelectorTapeWidth (side payload draw : ℕ) (S : RawSelector) : ℕ :=
  let cap := min side (S.1.getD 1 0)
  let g := min S.2.length (S.1.getD 2 0)
  let m := min S.2.length (S.1.getD 3 0)
  let triples := g * m
  2 * digitExponent cap * triples +
    draw * selectorWeightDrawCount payload (digitBase cap) g m + 3 * draw * triples

theorem computable_rawSelectorTapeWidth :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × RawSelector => rawSelectorTapeWidth p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd encUnary encUnary)) rawSelectorEncoding) encUnary := by
  let parameters := encProd encUnary (encProd encUnary encUnary)
  have param := fst parameters rawSelectorEncoding
  have raw := snd parameters rawSelectorEncoding
  have count := (length_list encNat).comp raw.snd'
  have cap := binary_min_unary' param.fst' (listGetD_binary (encA := encNat) 0 raw.fst' (const 1))
  have g := binary_min_unary' count (listGetD_binary (encA := encNat) 0 raw.fst' (const 2))
  have m := binary_min_unary' count (listGetD_binary (encA := encNat) 0 raw.fst' (const 3))
  have triples := unary_mul' g m
  have capSucc := unary_add' cap (const 1)
  have exp := (unary_clog_const 4).comp capSucc
  have base := unary_pow_clog_const capSucc 2 4
  have draw := param.snd'.snd'
  have payload := param.snd'.fst'
  have fields := unary_mul' (unary_mul' payload base)
    (unary_add' (unary_mul' (const 4) g) (unary_mul' (const 2) m))
  exact unary_add' (unary_add' (unary_mul' (unary_mul' (const 2) exp) triples) (unary_mul' draw fields))
    (unary_mul' (unary_mul' (const 3) draw) triples)

/-- The configuration fixes the tape prefix, and raw records fix the level charges. -/
def rawEncryptionTapeWidth (C : Configuration) (p : InstructionInput) : ℕ :=
  let I := instanceOfShape p.1
  let κ := C.groupIndex I
  let draw := C.scalarTapeWidth I
  let charge := rawSelectorTapeWidth (C.matrixSide I) (SelectorPayloadLength C.pairing κ) draw
  C.encryptionPrefixWidth I + ((List.range C.levels).map fun t =>
    6 * draw + ((rawLevelAt p.2 t).2.2.2.map charge).sum).sum

private theorem computable_rawTapeLevelWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput =>
      let I := instanceOfShape p.1
      let draw := C.scalarTapeWidth I
      let charge := rawSelectorTapeWidth (C.matrixSide I) (SelectorPayloadLength C.pairing (C.groupIndex I)) draw
      6 * draw + ((rawLevelAt p.2 t).2.2.2.map charge).sum) instructionInputEncoding encUnary := by
  let shape := fst shapeEncoding rawInstructionsEncoding
  let group := (computable_keyGroupWidths C valid).comp shape
  have one := listGetDWithInput group (const 2) 0
  have two := listGetDWithInput group (const 3) 0
  have share := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  have payload := unary_add' (const 1) (unary_mul' (const 2) share)
  have draw := (computable_drawBits C).comp shape
  have side := (computable_matrixSide C).comp shape
  have selectors := ((computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)).snd'.snd'.snd'
  have mapped := mapWith (encIn := instructionInputEncoding) (encB := encUnary)
    computable_rawSelectorTapeWidth (side.prod (payload.prod draw)) selectors
  apply (unary_add' (unary_mul' (const 6) draw) (unary_sum.comp mapped)).of_enc_eq
  intro p
  rfl

theorem computable_rawEncryptionTapeWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawEncryptionTapeWidth C) instructionInputEncoding encUnary := by
  have hPrefix := (computable_encryptionPrefixWidth C).comp (fst shapeEncoding rawInstructionsEncoding)
  have charges := mapConst (List.range C.levels) (fun t _ => computable_rawTapeLevelWidth C valid t)
  exact unary_add' hPrefix (unary_sum.comp charges)

private theorem rawSelectorTapeWidth_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) (S : SelectionInstructions)
    (hS : S ∈ (P.instructions.levels t).selectors) :
    rawSelectorTapeWidth (C.matrixSide I) (SelectorPayloadLength C.pairing (C.groupIndex I))
      (C.scalarTapeWidth I) S.raw = S.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) := by
  have hSize := ((correct.2.1 t).2.2.2.2.2.2.1 S hS).1
  have positive := correct.selectors_triples_pos t S hS
  have gPos : 1 ≤ S.grids := Nat.pos_of_mul_pos_right positive
  have mPos : 1 ≤ S.matchings := Nat.pos_of_mul_pos_left positive
  have hGrid : S.grids ≤ S.triples := by
    simpa only [SelectionInstructions.triples, mul_one] using Nat.mul_le_mul_left S.grids mPos
  have hMatch : S.matchings ≤ S.triples := by
    simpa only [SelectionInstructions.triples, one_mul] using Nat.mul_le_mul_right S.matchings gPos
  obtain ⟨node, _, _, hCap, _, _, _⟩ := (correct.2.1 t).2.2.2.2.2.2.2.2.2.2 S hS
  have hSide := hCap.le.trans (P.descent.schedule.r_le P.descent.rowsPos P.descent.admissible node.2)
  simp only [rawSelectorTapeWidth, SelectionInstructions.raw, Array.length_toList, hSize,
    List.getD_cons_zero, List.getD_cons_succ, Nat.min_eq_right hSide, Nat.min_eq_right hGrid,
    Nat.min_eq_right hMatch]
  rfl

theorem rawEncryptionTapeWidth_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) :
    rawEncryptionTapeWidth C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) =
      P.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold rawEncryptionTapeWidth InstructionList.tapeWidth
  simp only [hI, correct.1]
  apply congrArg (C.encryptionPrefixWidth I + ·)
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, rawLevelAt_eq P.instructions ⟨i, hi⟩,
    LevelInstructions.raw, List.map_map]
  congr 2
  apply List.map_congr_left
  intro S hs
  exact rawSelectorTapeWidth_eq_native correct ⟨i, hi⟩ S hs

end Obfuscation.FE1.PublicWorkNetwork

end
