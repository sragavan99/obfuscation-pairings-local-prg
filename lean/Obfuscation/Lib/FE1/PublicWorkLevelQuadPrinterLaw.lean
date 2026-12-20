module

public import Obfuscation.Lib.FE1.PublicWorkLevelPrinter

/-!
Outside Lean: Lean's finite index and list map laws.
Checks that the serialized level supplies the same quadratic group, omitted
coordinates, and row and scalar register words as the typed level.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

open Network

variable {α : Type} {C : Configuration} {I : Instance} (S : RawLevelSource α) (a : α)
  (pk : PublicKey C I) (t : Fin C.levels)

theorem group_eq
    (hInstructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw))
    (hWord : S.word a t.val = List.ofFn (pk.levels t)) :
    HEq (groupFromLevelWord C (S.key t.val a)) (pk.quad t).group := by
  have key : S.key t.val a = ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)) := by
    unfold RawLevelSource.key shape
    rw [hInstructions, hWord]
  rw [key]
  exact heq_of_eq (groupFromLevelWord_eq pk t)

theorem fetch_eq
    (hInstructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw)) :
    S.fetch t.val a = (pk.instructions.levels t).raw := by
  unfold fetch
  rw [hInstructions, rawLevelAt_eq]

private theorem ofShape_eq
    (hInstructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw)) :
    S.I a = I := by
  change instanceOfShape (S.instructions a).1 = I
  rw [hInstructions]
  cases I
  rfl

private theorem range_eq_ofFn (k : ℕ) : List.range k = List.ofFn (fun j : Fin k => j.val) := by
  apply List.ext_getElem <;> simp

private theorem rawRowRefs_eq {n : ℕ} (A : LevelInput C I n) (programs : LevelPrograms)
    (hInstructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw))
    (hWidth : S.width a = n) :
    S.rowRefs C a = (A.quadInput programs pk t).rawRegisters.2.1 := by
  change S.rowRefs C a = List.ofFn (fun r => List.ofFn (fun i =>
    List.ofFn fun b => ((A.quadInput programs pk t).rows r i b).val))
  unfold rowRefs
  rw [range_eq_ofFn 3, List.map_ofFn]
  apply congrArg List.ofFn
  funext r
  simp only [Function.comp_apply]
  rw [range_eq_ofFn 2, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, registerRun_eq_ofFn, rowOrigin, scalarWidth,
    hWidth, ofShape_eq S a pk hInstructions]
  apply congrArg List.ofFn
  funext b
  simp only [LevelInput.quadInput, val_batchInputWire, rowWire, val_batchOutputWire, rowOrdinal_val]

private theorem rawExtras_afterRow {n : ℕ} (xs : List (ScalarRefs C I n)) :
    rawScalarRefs (LevelInput.afterRowExtras xs) = rawScalarRefs xs := by
  unfold LevelInput.afterRowExtras rawScalarRefs
  rw [List.map_map]
  rfl

theorem quadRegisters_eq {n : ℕ} (A : LevelInput C I n) (programs : LevelPrograms)
    {P : PublicPlan C I} (correct : P.InstructionsCorrect) (hIns : pk.instructions = P.instructions)
    (hInstructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw))
    (hWidth : S.width a = n) (hOff : S.off a = A.product.off.val)
    (hFirst : S.first a = rawScalarRefs A.first) (hSecond : S.second a = rawScalarRefs A.second) :
    S.quadRegisters C t.val a = (A.quadInput programs pk t).rawRegisters := by
  have hRowWidth : S.rowWidth C a = LevelInput.rowWidth C I n := by
    rw [rowWidth, hWidth, LevelInput.rowWidth, batchWidth_eq, scalarWidth, ofShape_eq S a pk hInstructions]
  have hInp : S.instructions a = ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) := by
    rw [hInstructions, hIns]
  have hFirstWidth : rawFirstWidth C (S.instructions a) t.val =
      pk.instructions.firstWidth (C := C) (I := I) t := by
    rw [hInp, rawFirstWidth_eq_native correct t, hIns]
  have hSecondWidth : rawSecondWidth C (S.instructions a) t.val =
      pk.instructions.secondWidth (C := C) (I := I) t := by
    rw [hInp, rawSecondWidth_eq_native correct t, hIns]
  unfold quadRegisters
  dsimp only
  rw [hRowWidth, fetch_eq S a pk t hInstructions, ofShape_eq S a pk hInstructions,
    rawLevelProductsWidth_eq, rawRowRefs_eq S a pk t A programs hInstructions hWidth,
    hFirstWidth, hSecondWidth, hOff, hFirst, hSecond]
  rw [← rawExtras_afterRow A.first, ← rawExtras_afterRow A.second]
  have off : A.product.off.val = (A.afterRowProducts).off.val := rfl
  rw [off, rawFirstScalarRefs_eq, rawSecondScalarRefs_eq]
  rfl

theorem quad_eq {n : ℕ} (A : LevelInput C I n) (programs : LevelPrograms)
    {P : PublicPlan C I} (correct : P.InstructionsCorrect) (hIns : pk.instructions = P.instructions)
    (hInstructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw))
    (hWord : S.word a t.val = List.ofFn (pk.levels t))
    (hWidth : S.width a = n) (hOff : S.off a = A.product.off.val)
    (hFirst : S.first a = rawScalarRefs A.first) (hSecond : S.second a = rawScalarRefs A.second) :
    S.quad C t.val a = (A.quadInput programs pk t).rawJobInput (nativeQuadKeyInput pk t) := by
  rw [quad, quadRegisters_eq S a pk t A programs correct hIns hInstructions hWidth hOff hFirst hSecond,
    hInstructions, hWord, congrArg InstructionList.raw hIns]
  exact rawQuadLevelInput_eq_native correct pk hIns t _ rfl

end Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

end
