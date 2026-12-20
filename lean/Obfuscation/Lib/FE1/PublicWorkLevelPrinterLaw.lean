module

public import Obfuscation.Lib.FE1.PublicWorkLevelQuadPrinterLaw
public import Obfuscation.Lib.FE1.PublicWorkLevelSelectorLaw

/-!
Checks that the raw printer for a level emits the typed circuit's jobs
and agrees on the ciphertext and continuing scalar-register addresses.
Outside Lean: Lean's list append and map laws, finite casts, and
heterogeneous equality for dependent register widths.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

open Cslib Cslib.Circuits SelectorNetwork Network

variable {α : Type} {S : RawLevelSource α} {C : Configuration} {I : Instance}
  {n : ℕ} {a : α} {pk : PublicKey C I} {A : LevelInput C I n} {Q : PublicPlan C I} {t : Fin C.levels}

structure Matches (S : RawLevelSource α) (a : α) (pk : PublicKey C I) (A : LevelInput C I n) : Prop where
  instructions : S.instructions a = ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw)
  word : ∀ i : Fin C.levels, S.word a i.val = List.ofFn (pk.levels i)
  width : S.width a = n
  off : S.off a = A.product.off.val
  on : S.on a = A.product.on.val
  tape : ∀ j, S.tape (a, j) = (A.tape j).val
  shares : S.shares a = A.product.rawShareWires
  pointer : ∀ p : BitPointer, S.pointer a p.raw = ((A.product.pointer p).1.val, (A.product.pointer p).2)
  first : S.first a = rawScalarRefs A.first
  second : S.second a = rawScalarRefs A.second

namespace Matches

variable (h : Matches S a pk A) (correct : Q.InstructionsCorrect) (hIns : pk.instructions = Q.instructions)
  (P : LevelPrograms)

include h

theorem shape_eq : S.shape a = (I.security, I.messageWidth, I.functionCap) :=
  congrArg Prod.fst h.instructions

theorem instance_eq : S.I a = I := by
  rw [show S.I a = instanceOfShape (S.shape a) from rfl, h.shape_eq]
  cases I
  rfl

theorem key_eq (t : Fin C.levels) :
    S.key t.val a = ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)) :=
  Prod.ext h.shape_eq (h.word t)

include correct hIns

theorem quad_eq (t : Fin C.levels) :
    S.quad C t.val a = (A.quadInput P pk t).rawJobInput (nativeQuadKeyInput pk t) :=
  RawLevelSource.quad_eq S a pk t A P correct hIns h.instructions (h.word t) h.width h.off h.first h.second

theorem selectors_eq (t : Fin C.levels) :
    S.selectors C t.val a = LevelInput.outgoing pk t := by
  change selectorsFromRaw (C.matrixSide (S.I a)) (S.selectorList C t.val a) = _
  rw [h.instance_eq]
  unfold selectorList LevelInput.outgoing
  split
  · rw [RawLevelSource.fetch_eq S a pk t h.instructions]
    change selectorsFromRaw (C.matrixSide I) ((pk.instructions.levels t).selectors.map SelectionInstructions.raw) =
      (pk.instructions.levels t).selectors
    rw [hIns]
    exact selectorsFromRaw_eq_native correct t
  · rfl

theorem quadWidth_eq (t : Fin C.levels) : S.quadWidth C t.val a = A.quadWidth P pk t := by
  rw [quadWidth, h.quad_eq correct hIns P t]
  exact (A.quadInput P pk t).rawQuadRegisterCount_eq C (nativeQuadKeyInput pk t)

theorem endWidth_eq (t : Fin C.levels) : S.endWidth C t.val a = A.width P pk t := by
  unfold endWidth
  rw [h.selectors_eq correct hIns t, h.quadWidth_eq correct hIns P t, h.instance_eq]

theorem ciphertext_eq (t : Fin C.levels) :
    S.ciphertext C t.val a = (A.ciphertextWires P pk t).map Fin.val := by
  rw [ciphertext, h.quad_eq correct hIns P t]
  refine ((A.quadInput P pk t).rawQuadWordWires_eq C (nativeQuadKeyInput pk t)).trans ?_
  rw [LevelInput.ciphertextWires, List.map_map]
  exact List.map_congr_left (fun _ _ => rfl)

theorem outgoingFirst_eq (t : Fin C.levels) :
    S.outgoingFirst C t.val a = rawScalarRefs (A.outgoingFirst P pk t) := by
  unfold outgoingFirst
  rw [h.selectors_eq correct hIns t, h.quadWidth_eq correct hIns P t, h.instance_eq]
  exact rawLeftFoldWires_eq _ _

theorem outgoingSecond_eq (t : Fin C.levels) :
    S.outgoingSecond C t.val a = rawScalarRefs (A.outgoingSecond P pk t) := by
  unfold outgoingSecond
  rw [h.selectors_eq correct hIns t, h.quadWidth_eq correct hIns P t, h.instance_eq]
  exact rawRightFoldWires_eq _ _

set_option maxHeartbeats 1200000 in
theorem steps_eq (t : Fin C.levels) {input : ℕ} (N : Network input n) (positive : ∀ a, 0 < S.width a)
    (rowTape : ∀ i, i < 6 * C.scalarTapeWidth I →
      (A.tape ((pk.instructions.levels t).rowStart + i)).val =
        I.messageWidth + ((pk.instructions.levels t).rowStart + i)) :
    (A.network P pk t N).rawSteps = N.rawSteps ++ S.steps C t.val P positive a := by
  have hFetch := RawLevelSource.fetch_eq S a pk t h.instructions
  have hRow : (A.rowNetwork P pk t N).rawSteps =
      N.rawSteps ++ rowRawSteps P.reduce C (S.key t.val a, (S.fetch t.val a).1) := by
    rw [h.key_eq t, hFetch]
    exact rawSteps_rowBatch P.reduce pk t A.tape N rowTape
  have hProduct := rawSteps_levelProducts P.products P.reduce pk t A.afterRowProducts
    (A.rowNetwork P pk t N) (S.pointer a) (by exact h.pointer)
  have hProducts : (A.productNetwork P pk t N).rawSteps = (A.rowNetwork P pk t N).rawSteps ++
      rawLevelProducts P.products C (S.I a) (S.fetch t.val a) (decide (t.val = 0))
        (scalarBitCircuit P.reduce (groupFromLevelWord C (S.key t.val a))).code
        (S.off a) (S.on a) (S.shares a) (S.pointer a) := by
    rw [hFetch, h.key_eq t, groupFromLevelWord_eq, h.instance_eq, h.off, h.on, h.shares]
    exact hProduct
  let quad := A.quadInput P pk t
  have hKey : quad.key = quadKeyFromWord C (nativeQuadKeyInput pk t) := (quadKeyFromWord_eq pk t).symm
  have hMul : quad.mul = quadKeyMultiply C (nativeQuadKeyInput pk t) P.multiply := by
    unfold quadKeyMultiply quadGroup
    rw [← hKey]
    rfl
  have hQuad : (A.quadNetwork P pk t N).rawSteps =
      (A.productNetwork P pk t N).rawSteps ++ rawQuadJobs C (S.quad C t.val a) P.multiply := by
    rw [h.quad_eq correct hIns P t]
    exact quad.rawQuadJobs_eq C (nativeQuadKeyInput pk t) P.multiply hKey hMul (A.productNetwork P pk t N)
  have hSelector := selectorSteps_eq (S := S) (a := a) (A := A) (P := P) (pk := pk) (t := t) positive
    h.shape_eq h.word h.width h.off h.tape (h.quad_eq correct hIns P t) (h.selectors_eq correct hIns t)
  unfold LevelInput.network steps
  rw [selectorFold_rawSteps_append, ← hSelector, hQuad, hProducts, hRow]
  simp only [List.append_assoc]

end Matches

end Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

end
