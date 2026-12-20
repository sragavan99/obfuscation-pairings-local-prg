module

public import Obfuscation.Lib.FE1.PublicWorkKeyCounts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
Checks uniform recovery of the written and omitted second-list positions
and agreement with the increasing order of `PartialQuadWords.easyOrder`.
Outside Lean: cslib-frontier's `ComputableInPolyTime.optionIsNone`,
`listGetDWithInput`, `range` and `filterWith`, and Lean's
`List.filterMap_eq_filter` and `List.map_filterMap`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime

/-- An explicit absent product denotes an omission. Padding and extras are written. -/
def rawIsOmitted (level : RawLevel) (j : ℕ) : Bool :=
  (level.2.2.1.getD j (some (false, []))).isNone

theorem computable_rawIsOmitted :
    ComputableInPolyTime (fun p : RawLevel × ℕ => rawIsOmitted p.1 p.2)
      (encProd rawLevelEncoding encUnary) encBool :=
  optionIsNone (listGetDWithInput (fst rawLevelEncoding encUnary).snd'.snd'.fst'
    (snd rawLevelEncoding encUnary) (some (false, [])))

theorem rawIsOmitted_eq {k : ℕ} (ins : InstructionList k) (t : Fin k) (j : ℕ) :
    rawIsOmitted (rawLevelAt ins.raw t.val) j = ins.isOmitted t j := by
  rw [rawLevelAt_eq, rawIsOmitted, InstructionList.isOmitted]
  simp only [LevelInstructions.raw, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases h : (ins.levels t).second[j]? with
  | none => rfl
  | some product => cases product <;> rfl

/-- Select the written or omitted second-list coordinates in increasing order. -/
def rawSecondIndices (C : Configuration) (p : InstructionInput) (t : ℕ) (omitted : Bool) : List ℕ :=
  (List.range (rawSecondWidth C p t)).filter (fun j => rawIsOmitted (rawLevelAt p.2 t) j == omitted)

theorem computable_rawSecondIndices (C : Configuration) (valid : C.Valid) (t : ℕ) (omitted : Bool) :
    ComputableInPolyTime (fun p : InstructionInput => rawSecondIndices C p t omitted)
      instructionInputEncoding (encList encUnary) := by
  have level := (computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)
  have test : ComputableInPolyTime (fun p : RawLevel × ℕ => rawIsOmitted p.1 p.2 == omitted)
      (encProd rawLevelEncoding encUnary) encBool := by
    apply (computable_rawIsOmitted.ite (const omitted) (const (!omitted))).of_enc_eq
    intro p
    cases rawIsOmitted p.1 p.2 <;> cases omitted <;> rfl
  exact filterWith test level (range.comp (computable_rawSecondWidth C valid t))

/-- Binary-coded addresses for composing raw circuit jobs. -/
theorem computable_rawSecondIndices_binary (C : Configuration) (valid : C.Valid) (t : ℕ) (omitted : Bool) :
    ComputableInPolyTime (fun p : InstructionInput => rawSecondIndices C p t omitted)
      instructionInputEncoding (encList encNat) := by
  apply ((ComputableInPolyTime.map unary_to_binary).comp (computable_rawSecondIndices C valid t omitted)).of_enc_eq
  intro p
  simp only [Function.comp_apply, List.map_id']

private theorem range_eq_finRange_val (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  simp

theorem rawSecondIndices_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) (omitted : Bool) :
    rawSecondIndices C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val omitted =
      ((List.finRange (P.instructions.secondWidth (C := C) (I := I) t)).filter
        (fun j => P.instructions.isOmitted t j.val == omitted)).map Fin.val := by
  simp only [rawSecondIndices, rawSecondWidth_eq_native correct t, rawIsOmitted_eq,
    range_eq_finRange_val, List.filter_map]
  rfl

theorem rawEasyIndices_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    rawSecondIndices C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val false =
      (PartialQuadWords.easyOrder (P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).map
        (fun j => j.val.val) := by
  rw [rawSecondIndices_eq_native correct t, ← List.filterMap_eq_filter, List.map_filterMap,
    PartialQuadWords.easyOrder, List.map_filterMap]
  apply congrArg (fun f => (List.finRange (P.instructions.secondWidth (C := C) (I := I) t)).filterMap f)
  funext i
  have membership : i ∈ P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t ↔
      P.instructions.isOmitted t i.val = true := by
    simp [InstructionList.omitted]
  by_cases h : P.instructions.isOmitted t i.val = true
  · rw [dite_eq_right (not_not_intro (membership.mpr h))]
    simp [Option.guard, h]
  · rw [dite_eq_left (fun hi => h (membership.mp hi))]
    have no : P.instructions.isOmitted t i.val = false := Bool.eq_false_iff.mpr h
    simp [Option.guard, no]

theorem rawOmittedIndices_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    rawSecondIndices C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val true =
      ((List.finRange (P.instructions.secondWidth (C := C) (I := I) t)).filter
        (fun j => decide (j ∈ P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t))).map Fin.val := by
  rw [rawSecondIndices_eq_native correct t]
  congr 1
  apply List.filter_congr
  intro j _
  have member : j ∈ P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t ↔
      P.instructions.isOmitted t j.val = true := by simp [InstructionList.omitted]
  have predicate : decide (j ∈ P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t) =
      P.instructions.isOmitted t j.val := by
    by_cases h : j ∈ P.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    · simp only [h, decide_true, member.mp h]
    · simp only [h, decide_false, Bool.eq_false_iff.mpr (fun yes => h (member.mpr yes))]
  simpa only [beq_true] using predicate.symm

end Obfuscation.FE1.PublicWorkNetwork

end
