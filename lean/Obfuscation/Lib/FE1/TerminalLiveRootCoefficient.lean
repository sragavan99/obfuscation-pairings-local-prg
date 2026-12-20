module

public import Obfuscation.Lib.FE1.TerminalLiveForest
public import Obfuscation.Lib.FE1.TerminalRootCoefficient
public import Obfuscation.Lib.FE1.TerminalIntegerCircuit
public import Obfuscation.Statements.def_instruction_list
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: cslib-frontier's polynomial-time product, list lookup, and
constant composition; Lean's finite ordinal casts.
Checks the root coefficient machine on compiled wiring and its agreement
with the frozen level-zero coefficient at every native row and column.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling Sharing Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalLiveRootAdvice := TerminalLiveLevelAdvice × (ℕ × ℕ) × (ℕ × ℕ) × List TerminalRootTerm
abbrev TerminalLiveRootAdviceEncoding := encProd TerminalLiveLevelAdviceEncoding
  (encProd (encProd encUnary encUnary) (encProd (encProd encUnary encUnary) (encList TerminalRootTermEncoding)))

abbrev TerminalLiveRootInput := TerminalLiveRootAdvice × List Bool
abbrev TerminalLiveRootInputEncoding := encProd TerminalLiveRootAdviceEncoding Turing.MultiTapeTM.encBits

/-- The first-round bucket width is the first entry of the schedule advice. -/
def terminalLiveRootBasisData (k : ℕ) (p : TerminalLiveLevelInput) : TerminalRootBasisData :=
  (terminalLiveLevelInput k 0 p, p.1.1.2.2, p.1.1.2.1.1.2.1, (p.1.2.getD 0 (0, 0)).1)

theorem terminalLiveRootBasisData_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLiveRootBasisData k) TerminalLiveLevelInputEncoding TerminalRootBasisDataEncoding := by
  let p := ComputableInPolyTime.id' (encIn := TerminalLiveLevelInputEncoding)
  let head := (ComputableInPolyTime.listGetDWithInput p.fst'.snd' (ComputableInPolyTime.const 0) (0, 0)).fst'
  exact (terminalLiveLevelInput_polyTime k 0).prod
    (p.fst'.fst'.snd'.snd'.prod (p.fst'.fst'.snd'.fst'.fst'.snd'.fst'.prod head))

variable {C : Configuration} {I : Instance}

theorem terminalLiveRootBasisData_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    let D := C.descentPlan I (C.rows I data.1) hk
    terminalLiveRootBasisData C.levels (terminalLiveLevelAdvice C I hk, List.ofFn (terminalWiringSource data)) =
      D.terminalRootBasisData := by
  let D := C.descentPlan I (C.rows I data.1) hk
  change (terminalLiveLevelInput C.levels 0 (terminalLiveLevelAdvice C I hk, List.ofFn (terminalWiringSource data)),
    D.direct, C.matrixSide I, ((terminalRecipeRoundTable (M := C.matrixSide I) D.schedule).getD 0 (0, 0)).1) = _
  rw [terminalLiveLevelInput_eq]
  have hRound := List.getD_ofFn (fun round : Fin C.levels =>
    (D.schedule.B (C.matrixSide I) round, if h : round.val + 1 < C.levels then
      D.schedule.r (C.matrixSide I) (RealisationLayout.asStep round h) else 0)) (firstRound hk) (0, 0)
  change (terminalRecipeRoundTable (M := C.matrixSide I) D.schedule).getD 0 (0, 0) = _ at hRound
  rw [hRound]
  rfl

def terminalLiveRootCoefficient (k : ℕ) (p : TerminalLiveRootInput) : ℤ :=
  terminalRootColumnCoefficient k ((terminalLiveRootBasisData k (p.1.1, p.2), p.1.2.1, p.1.2.2.1, p.2), p.1.2.2.2)

theorem terminalLiveRootCoefficient_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLiveRootCoefficient k) TerminalLiveRootInputEncoding encIntBin := by
  let p := ComputableInPolyTime.id' (encIn := TerminalLiveRootInputEncoding)
  let basis := (terminalLiveRootBasisData_polyTime k).comp (p.fst'.fst'.prod p.snd')
  exact (terminalRootColumnCoefficient_polyTime k).comp
    ((basis.prod (p.fst'.snd'.fst'.prod (p.fst'.snd'.snd'.fst'.prod p.snd'))).prod p.fst'.snd'.snd'.snd')

/-- Fix the cell and root template advice for one coefficient circuit. -/
def terminalRootCoefficientAdvice (hk : 0 < C.levels) (sharing : PublicPlan.SharingData (C := C) (I := I))
    (column : TerminalRootColumn C I) (left right : ℕ) : TerminalLiveRootAdvice :=
  (terminalLiveLevelAdvice C I hk, (column.1.1.val, column.1.2.val), (left, right), terminalRootColumnTerms sharing column)

theorem terminalLiveRootCoefficient_eq (hk : 0 < C.levels)
    (sharing : PublicPlan.SharingData (C := C) (I := I)) (data : TerminalWiringData C I)
    (column : TerminalRootColumn C I) :
    let D := C.descentPlan I (C.rows I data.1) hk
    ∀ (left : Fin (C.rootBlocks I * max 3 (D.rawFirstCount 0))) (right : Fin (max 3 (D.rawSecondCount 0))),
      terminalLiveRootCoefficient C.levels (terminalRootCoefficientAdvice hk sharing column left.val right.val,
        List.ofFn (terminalWiringSource data)) =
      rootColumn sharing (C.rows I data.1) D.paddedRootCoefficients column (left, right) := by
  intro D left right
  unfold terminalLiveRootCoefficient terminalRootCoefficientAdvice
  dsimp only
  rw [terminalLiveRootBasisData_eq]
  exact terminalRootColumnCoefficient_eq D sharing data column left right

namespace PublicPlan

variable (P : PublicPlan C I)

/-- At the root there are only the original named forms. -/
theorem terminalRootColumns (hk : 0 < C.levels) : P.columns ⟨0, hk⟩ = C.rootColumns I := by
  simp only [columns, InstructionList.columns, InstructionList.keyColumnCount, ite_true]

theorem terminalRootFirstWidth (correct : P.InstructionsCorrect) (hk : 0 < C.levels) :
    P.firstWidth ⟨0, hk⟩ = C.rootBlocks I * max 3 (P.descent.rawFirstCount 0) := by
  let t : Fin C.levels := ⟨0, hk⟩
  have hSize := (correct.2.1 t).1
  change (P.instructions.levels t).first.size = P.descent.rawFirstCount 0 at hSize
  unfold PublicPlan.firstWidth InstructionList.firstWidth InstructionList.firstCount
  simp only [InstructionList.incoming, InstructionList.previousLevel, t, Nat.lt_irrefl, dite_false,
    Option.elim_none, List.map_nil, List.sum_nil, Nat.add_zero, ite_true, hSize]

theorem terminalRootSecondWidth (correct : P.InstructionsCorrect) (hk : 0 < C.levels) :
    P.secondWidth ⟨0, hk⟩ = max 3 (P.descent.rawSecondCount 0) := by
  let t : Fin C.levels := ⟨0, hk⟩
  have hSize := (correct.2.1 t).2.1
  change (P.instructions.levels t).second.size = P.descent.rawSecondCount 0 at hSize
  unfold PublicPlan.secondWidth InstructionList.secondWidth InstructionList.secondCount
  simp only [InstructionList.incoming, InstructionList.previousLevel, t, Nat.lt_irrefl, dite_false,
    Option.elim_none, List.map_nil, List.sum_nil, Nat.add_zero, hSize]

/-- The live printer returns the full native coefficient for a level-zero form. -/
theorem terminalRootCoefficient_eq (hk : 0 < C.levels)
    (sharing : SharingData (C := C) (I := I)) (data : TerminalWiringData C I)
    (hPlan : P = publicPlan C I (C.rows I data.1) hk) (correct : P.InstructionsCorrect)
    (q : Fin (P.columns ⟨0, hk⟩)) (i : Fin (P.firstWidth ⟨0, hk⟩)) (j : Fin (P.secondWidth ⟨0, hk⟩)) :
    let col := (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)).symm (Fin.cast (P.terminalRootColumns hk) q)
    terminalLiveRootCoefficient C.levels (terminalRootCoefficientAdvice hk sharing col i.val j.val,
      List.ofFn (terminalWiringSource data)) = P.coefficient (C.rows I data.1) sharing ⟨0, hk⟩ q (i, j) := by
  subst P
  let P := publicPlan C I (C.rows I data.1) hk
  let t : Fin C.levels := ⟨0, hk⟩
  let col := (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I)).symm (Fin.cast (P.terminalRootColumns hk) q)
  let left := Fin.cast (P.terminalRootFirstWidth correct hk) i
  let right := Fin.cast (P.terminalRootSecondWidth correct hk) j
  change terminalLiveRootCoefficient C.levels (terminalRootCoefficientAdvice hk sharing col left.val right.val,
    List.ofFn (terminalWiringSource data)) = P.coefficient (C.rows I data.1) sharing t q (i, j)
  rw [terminalLiveRootCoefficient_eq hk sharing data col left right]
  have hCol : q.val < C.rootColumns I := (Fin.cast (P.terminalRootColumns hk) q).isLt
  have hLeft : i.val < C.rootBlocks I * max 3 (P.descent.rawFirstCount 0) := left.isLt
  have hRight : j.val < max 3 (P.descent.rawSecondCount 0) := right.isLt
  unfold PublicPlan.coefficient selectorExtendCoefficient
  simp only [t, ite_true, dite_eq_left hCol]
  have hFit : i.val < ((C.sharingIndex I + 1) * C.extendedWidth I + 1) *
      max 3 (P.descent.rawFirstCount 0) ∧ j.val < max 3 (P.descent.rawSecondCount 0) := ⟨hLeft, hRight⟩
  split
  · rfl
  · rename_i h
    exact (h hFit).elim

end PublicPlan

end Obfuscation.FE1

end
