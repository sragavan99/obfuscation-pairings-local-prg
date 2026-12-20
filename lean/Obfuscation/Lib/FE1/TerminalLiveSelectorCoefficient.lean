module

public import Obfuscation.Lib.FE1.TerminalSelectorFormLocal
public import Obfuscation.Lib.FE1.TerminalSuffixContext
public import Obfuscation.Lib.FE1.TerminalSuffixMetadata
public import Obfuscation.Lib.FE1.TerminalLiveForest
import Obfuscation.Lib.FE1.OrderSelectionLayout

/-!
Outside Lean: cslib-frontier's polynomial-time `bitsTakeWithInput`,
`optionElimWithInput` and product composition, and Lean's list search laws.
Checks the live positive-level coefficient machine against every native
coefficient of an incoming selector, using only compiled wiring as input.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalLiveSelectorAdvice := TerminalWiredLayoutAdvice × TerminalLiveLevelAdvice × ℕ × ℕ × ℕ × ℕ
abbrev TerminalLiveSelectorAdviceEncoding := encProd TerminalWiredLayoutAdviceEncoding
  (encProd TerminalLiveLevelAdviceEncoding (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))

abbrev TerminalLiveSelectorInput := TerminalLiveSelectorAdvice × List Bool
abbrev TerminalLiveSelectorInputEncoding := encProd TerminalLiveSelectorAdviceEncoding Turing.MultiTapeTM.encBits

def terminalLiveSelectorLevel (k t : ℕ) (p : TerminalLiveSelectorInput) : TerminalLevelInput :=
  terminalLiveLevelInput k t (p.1.2.1, p.2.take p.1.1.2)

theorem terminalLiveSelectorLevel_polyTime (k t : ℕ) :
    ComputableInPolyTime (terminalLiveSelectorLevel k t) TerminalLiveSelectorInputEncoding
      TerminalLevelInputEncoding := by
  let h := id' (encIn := TerminalLiveSelectorInputEncoding)
  exact (terminalLiveLevelInput_polyTime k t).comp (h.fst'.snd'.fst'.prod
    (bitsTakeWithInput h.snd' h.fst'.fst'.snd'))

def terminalLiveSelectorContext (k old : ℕ) (p : TerminalLiveSelectorInput) : Option TerminalSuffixContext :=
  terminalSuffixContext old (terminalLayoutFromWiredPrefix k (p.1.1, p.2),
    terminalLiveSelectorLevel k old p, p.1.2.2.1)

theorem terminalLiveSelectorContext_polyTime (k old : ℕ) :
    ComputableInPolyTime (terminalLiveSelectorContext k old) TerminalLiveSelectorInputEncoding
      (encSilentOption TerminalSuffixContextEncoding) := by
  let h := id' (encIn := TerminalLiveSelectorInputEncoding)
  exact (terminalSuffixContext_polyTime old).comp
    (((terminalLayoutFromWiredPrefix_polyTime k).comp (h.fst'.fst'.prod h.snd')).prod
      ((terminalLiveSelectorLevel_polyTime k old).prod h.fst'.snd'.snd'.fst'))

def terminalLiveSelectorAt (k old : ℕ) (p : TerminalLiveSelectorInput) (node : TerminalSuffixContext) : ℤ :=
  let next := terminalLiveSelectorLevel k (old + 1) p
  terminalLocalForm k (next, node, p.1.2.2)

theorem terminalLiveSelectorAt_polyTime (k old : ℕ) :
    ComputableInPolyTime (fun p : TerminalLiveSelectorInput × TerminalSuffixContext =>
      terminalLiveSelectorAt k old p.1 p.2)
      (encProd TerminalLiveSelectorInputEncoding TerminalSuffixContextEncoding) encIntBin := by
  let h := id' (encIn := encProd TerminalLiveSelectorInputEncoding TerminalSuffixContextEncoding)
  let next := (terminalLiveSelectorLevel_polyTime k (old + 1)).comp h.fst'
  let coord := h.fst'.fst'.snd'.snd'
  exact (terminalLocalForm_polyTime k).comp
    (next.prod (h.snd'.prod coord))

def terminalLiveSelectorCoefficient (k old : ℕ) (p : TerminalLiveSelectorInput) : ℤ :=
  (terminalLiveSelectorContext k old p).elim 0 (terminalLiveSelectorAt k old p)

theorem terminalLiveSelectorCoefficient_polyTime (k old : ℕ) :
    ComputableInPolyTime (terminalLiveSelectorCoefficient k old) TerminalLiveSelectorInputEncoding encIntBin :=
  optionElimWithInput (terminalLiveSelectorContext_polyTime k old) (const 0)
    (terminalLiveSelectorAt_polyTime k old)

section Native

variable {C : Configuration} {I : Instance} {o : ℕ}

def terminalLiveSelectorAdvice (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    (q i j : ℕ) : TerminalLiveSelectorAdvice :=
  ((terminalLayoutAdvice C I hk, C.terminalWiringInputWidth I), terminalLiveLevelAdvice C I hk, q, C.orderBits I, i, j)

private theorem SetupPlan.terminalNativeSuffixContext_eq (S : SetupPlan C I o)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (old : Fin C.levels) (hNext : old.val + 1 < C.levels) (q : ℕ) :
    let D := S.plan.descent
    let level := terminalLevelInput D.schedule D.addresses D.forestShapes old.val
    terminalSuffixContext old.val (S.terminalNativeLayout, level, q) =
      (((S.plan.instructions.levels old).selectors.find? (terminalSuffixNativeCovers C.pairing (C.groupIndex I) q)).map
        (terminalSuffixNativeContext C.pairing (C.groupIndex I) level)) := by
  unfold SetupPlan.terminalNativeLayout
  rw [hPlan]
  exact terminalSuffixContext_eq (C.descentPlan I (C.rows I S.wirings) S.hk) C.pairing (C.groupIndex I)
    (C.scalarTapeWidth I) (C.encryptionPrefixWidth I) (C.rootBlocks I) (C.rootColumns I) _ _ old hNext q

set_option maxHeartbeats 1350000 in
theorem SetupPlan.terminalLiveSelectorCoefficient_eq (S : SetupPlan C I o)
    (data : TerminalWiringData C I) (hw : S.wirings = data.1)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (level : TerminalSuffixIndex C)
    (q : Fin (S.plan.columns S.orderLaterLevels[level.val]))
    (i : Fin (S.plan.firstWidth S.orderLaterLevels[level.val]))
    (j : Fin (S.plan.secondWidth S.orderLaterLevels[level.val])) :
    terminalLiveSelectorCoefficient C.levels level.val
      (terminalLiveSelectorAdvice C I S.hk q.val i.val j.val,
        List.ofFn (terminalWiringSource data)) =
      S.plan.selectionCoefficient S.orderLaterLevels[level.val] q (i, j) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let D := S.plan.descent
  let t := S.orderLaterLevels[level.val]
  let old := S.terminalPrevious level
  let input : TerminalLiveSelectorInput := (terminalLiveSelectorAdvice C I S.hk q.val i.val j.val,
    List.ofFn (terminalWiringSource data))
  have hOld : old.val = level.val := rfl
  have hLevel : t.val = old.val + 1 := S.terminalLaterLevel_val level
  have hNext : old.val + 1 < C.levels := hLevel ▸ t.isLt
  have hPrevious : InstructionList.previousLevel t = some old := S.terminalLaterLevel_previous level
  have hIncoming : S.plan.instructions.incoming t = (S.plan.instructions.levels old).selectors := by
    simp only [InstructionList.incoming, hPrevious, Option.elim_some]
  have hDescent : D = C.descentPlan I (C.rows I data.1) S.hk := by rw [← hw]; exact congrArg PublicPlan.descent hPlan
  have hWiredTake : (List.ofFn (terminalWiringSource data)).take (C.terminalWiringInputWidth I) =
      List.ofFn (terminalWiringSource data) := List.take_of_length_le (by rw [List.length_ofFn])
  have hNative (a : ℕ) : terminalLiveSelectorLevel C.levels a input =
      terminalLevelInput D.schedule D.addresses D.forestShapes a := by
    unfold terminalLiveSelectorLevel input terminalLiveSelectorAdvice
    dsimp only
    rw [hWiredTake, terminalLiveLevelInput_eq]
    rw [hDescent]
  have hLayout : terminalLayoutFromWiredPrefix C.levels (input.1.1, input.2) = S.terminalNativeLayout := by
    unfold terminalLayoutFromWiredPrefix input terminalLiveSelectorAdvice
    dsimp only
    rw [hWiredTake]
    have h := terminalLayoutMachine_eq_native S.hk data
    dsimp only at h
    rw [← hw, ← hPlan] at h
    exact h
  let cover := terminalSuffixNativeCovers F κ q.val
  let found := ((S.plan.instructions.levels old).selectors.find? cover)
  have hContext : terminalLiveSelectorContext C.levels level.val input = found.map
      (terminalSuffixNativeContext F κ (terminalLevelInput D.schedule D.addresses D.forestShapes old.val)) := by
    unfold terminalLiveSelectorContext
    rw [hLayout, ← hOld, hNative]
    exact S.terminalNativeSuffixContext_eq hPlan old hNext q.val
  have hFind : (S.plan.instructions.incoming t).find? cover = found := by rw [hIncoming]
  change terminalLiveSelectorCoefficient C.levels level.val input = S.plan.selectionCoefficient t q (i, j)
  rw [terminalLiveSelectorCoefficient, hContext]
  cases hFound : found with
  | none =>
    have hNone := hFind.trans hFound
    unfold PublicPlan.selectionCoefficient
    dsimp only
    have hNone' : ((S.plan.instructions.incoming t).find? fun p => p.columnStart ≤ q.val &&
      q.val < p.columnStart + (p.outputOrder F κ).length) = none := hNone
    rw [hNone']
    rfl
  | some node =>
    have hMem : node ∈ (S.plan.instructions.levels old).selectors := List.mem_of_find?_eq_some hFound
    obtain ⟨sel, hSel, offsets, hNode⟩ := OrderHonestState.planSelector_node (S := S) hPlan hMem
    subst node
    let node := D.nodeInstructions old.val sel offsets
    have hInside : cover node = true := List.find?_some hFound
    have hBounds : node.columnStart ≤ q.val ∧ q.val < node.columnStart + (node.outputOrder F κ).length := by
      rw [show cover node = (decide (node.columnStart ≤ q.val) &&
        decide (q.val < node.columnStart + (node.outputOrder F κ).length)) from rfl,
        Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hInside
      exact hInside
    have hColumn : q.val - node.columnStart < (node.outputOrder F κ).length := by omega
    let slot := (node.outputOrder F κ)[q.val - node.columnStart]
    have hSlot : (node.outputOrder F κ)[q.val - node.columnStart]? = some slot :=
      List.getElem?_eq_getElem hColumn
    have hNativeCoeff := S.plan.selectionCoefficient_eq_node hPrevious sel hSel offsets q (hFind.trans hFound) slot hSlot
    rw [hNativeCoeff]
    simp only [Option.map_some, Option.elim_some]
    rw [terminalSuffixNativeContext_eq_node D F κ old.val sel offsets]
    unfold terminalLiveSelectorAt
    dsimp only
    rw [← hOld, hNative]
    change terminalLocalForm C.levels (terminalLevelInput D.schedule D.addresses D.forestShapes (old.val + 1),
      ((terminalLevelInput D.schedule D.addresses D.forestShapes old.val, terminalRawNode (D.nodeAt sel), sel.1.val),
       terminalFormDimensions F κ node, node.firstStart, node.secondStart, node.columnStart),
      q.val, C.orderBits I, i.val, j.val) = _
    rw [hLevel]
    exact D.terminalLocalForm_eq F κ old.val q.val sel hSel offsets slot hSlot i j

end Native

end Obfuscation.FE1

end
