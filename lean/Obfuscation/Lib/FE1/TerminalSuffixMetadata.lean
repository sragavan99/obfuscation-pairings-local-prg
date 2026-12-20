module

public import Obfuscation.Lib.FE1.TerminalSuffixSelectorMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Checks the polynomial-time live shape test and fair quadratic tape reader
for the suffix transition. The group descriptions are direct input wires.
Outside Lean: cslib-frontier's `ComputableInPolyTime` bitstring and unary
arithmetic composition and `BitString.blocksEquiv_symm_apply`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalWiredLayoutAdvice := TerminalLayoutAdvice × ℕ
abbrev TerminalWiredLayoutAdviceEncoding := encProd TerminalLayoutAdviceEncoding encUnary

/-- Parse the live layout from the wired prefix of an extended input. -/
def terminalLayoutFromWiredPrefix (levels : ℕ) (p : TerminalWiredLayoutAdvice × List Bool) : TerminalLayoutInput :=
  terminalLayoutMachine levels (p.1.1, p.2.take p.1.2)

theorem terminalLayoutFromWiredPrefix_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalLayoutFromWiredPrefix levels)
      (encProd TerminalWiredLayoutAdviceEncoding encBits) TerminalLayoutInputEncoding := by
  let h := id' (encIn := encProd TerminalWiredLayoutAdviceEncoding encBits)
  exact (terminalLayoutMachine_polyTime levels).comp (h.fst'.fst'.prod (bitsTakeWithInput h.snd' h.fst'.snd'))

abbrev TerminalSuffixGuardAdvice := TerminalWiredLayoutAdvice × (ℕ × ℕ × ℕ)
abbrev TerminalSuffixGuardAdviceEncoding := encProd TerminalWiredLayoutAdviceEncoding (encProd encUnary (encProd encUnary encUnary))

/-- Test the live shape against the shape of one quadratic branch. -/
def terminalSuffixGuardWord (levels t : ℕ) (p : TerminalSuffixGuardAdvice × List Bool) : List Bool :=
  [decide (terminalLevelShape (terminalLayoutFromWiredPrefix levels (p.1.1, p.2)) t = p.1.2)]

theorem terminalSuffixGuardWord_polyTime (levels t : ℕ) :
    ComputableInPolyTime (terminalSuffixGuardWord levels t) (encProd TerminalSuffixGuardAdviceEncoding encBits) encBits := by
  let h := id' (encIn := encProd TerminalSuffixGuardAdviceEncoding encBits)
  let layout := (terminalLayoutFromWiredPrefix_polyTime levels).comp (h.fst'.fst'.prod h.snd')
  let shape := (terminalLevelShape_polyTime t).comp layout
  refine ((decide_eq' shape h.fst'.snd').ite (const [true] (encOut := encBits)) (const [false])).of_enc_eq ?_
  intro p
  unfold terminalSuffixGuardWord
  dsimp only [Function.comp_apply]
  by_cases he : terminalLevelShape (terminalLayoutFromWiredPrefix levels (p.1.1, p.2)) t = p.1.2 <;>
    simp only [he, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]

abbrev TerminalSuffixTapeAdvice := TerminalWiredLayoutAdvice × (ℕ × ℕ) × List Bool
abbrev TerminalSuffixTapeAdviceEncoding := encProd TerminalWiredLayoutAdviceEncoding
  (encProd (encProd encUnary encUnary) encBits)

/-- Read one fair quadratic draw by its ordinal in the chosen candidate shape. -/
def terminalSuffixTapeWord (levels t : ℕ) (p : TerminalSuffixTapeAdvice × List Bool) : List Bool :=
  let layout := terminalLayoutFromWiredPrefix levels (p.1.1, p.2)
  let (width, ordinal) := p.1.2.1
  terminalReadWord width (terminalFairQuadStart layout t + ordinal * width) p.1.2.2

theorem terminalSuffixTapeWord_polyTime (levels t : ℕ) :
    ComputableInPolyTime (terminalSuffixTapeWord levels t) (encProd TerminalSuffixTapeAdviceEncoding encBits) encBits := by
  let h := id' (encIn := encProd TerminalSuffixTapeAdviceEncoding encBits)
  let layout := (terminalLayoutFromWiredPrefix_polyTime levels).comp (h.fst'.fst'.prod h.snd')
  let start := (terminalFairQuadStart_polyTime t).comp layout
  let width := h.fst'.snd'.fst'.fst'
  let ordinal := h.fst'.snd'.fst'.snd'
  exact terminalReadWord_polyTime width (unary_add' start (unary_mul' ordinal width)) h.fst'.snd'.snd'

section Native

variable {C : Configuration} {I : Instance} {o : ℕ}

theorem terminalLayoutFromWiredPrefix_eq (S : SetupPlan C I o) (data : TerminalWiringData C I)
    (hw : S.wirings = data.1) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (groups : C.LevelDescriptions I) {w : ℕ} (prev : def_bits w) :
    terminalLayoutFromWiredPrefix C.levels ((terminalLayoutAdvice C I S.hk, C.terminalWiringInputWidth I),
      List.ofFn (bitsAppend (terminalSuffixCommonSource groups data) prev)) = S.terminalNativeLayout := by
  have hWired : List.take (C.terminalWiringInputWidth I)
      (List.ofFn (bitsAppend (terminalSuffixCommonSource groups data) prev)) = List.ofFn (terminalWiringSource data) := by
    simp only [terminalSuffixCommonSource, bitsAppend, List.ofFn_fin_append, List.append_assoc]
    rw (occs := .pos [1]) [← List.length_ofFn (f := terminalWiringSource data), List.take_left]
  unfold terminalLayoutFromWiredPrefix
  dsimp only
  rw [hWired]
  have hLayout := terminalLayoutMachine_eq_native S.hk data
  dsimp only at hLayout
  have hPublic : publicPlan C I (C.rows I data.1) S.hk = S.plan := by rw [← hw, hPlan]
  rw [hPublic] at hLayout
  exact hLayout

theorem terminalSuffixGuardWord_eq (S : SetupPlan C I o) (data : TerminalWiringData C I)
    (hw : S.wirings = data.1) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (groups : C.LevelDescriptions I) (t : Fin C.levels) {w U V Q : ℕ} (prev : def_bits w)
    (h₁ : S.plan.firstWidth t ≤ U) (h₂ : S.plan.secondWidth t ≤ V) (h₃ : S.plan.columns t ≤ Q)
    (s : TerminalQuadShape U V Q) :
    BitString.ofList 1 (terminalSuffixGuardWord C.levels t.val
      (((terminalLayoutAdvice C I S.hk, C.terminalWiringInputWidth I), (s.left, s.right, s.keys)),
        List.ofFn (bitsAppend (terminalSuffixCommonSource groups data) prev))) =
      (fun _ => decide (TerminalQuadShape.ofFits h₁ h₂ h₃ = s)) := by
  have hLayout := terminalLayoutFromWiredPrefix_eq S data hw hPlan groups prev
  unfold terminalSuffixGuardWord
  dsimp only
  rw [hLayout, terminalLevelShape_eq_native]
  have eq : ((S.plan.firstWidth t, S.plan.secondWidth t, S.plan.columns t) = (s.left, s.right, s.keys)) ↔
      TerminalQuadShape.ofFits h₁ h₂ h₃ = s := by
    simp only [TerminalQuadShape.ofFits, Prod.ext_iff, Fin.ext_iff]
  funext j
  fin_cases j
  simp [BitString.ofList, eq]

theorem terminalSuffixTapeWord_eq (S : SetupPlan C I o) (data : TerminalWiringData C I)
    (hw : S.wirings = data.1) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (groups : C.LevelDescriptions I) (t : Fin C.levels) {w capacity width u v : ℕ} (prev : def_bits w)
    (fair : def_bits capacity) (slot : QuadSimulatorSlot u v) :
    BitString.ofList width (terminalSuffixTapeWord C.levels t.val
      (((terminalLayoutAdvice C I S.hk, C.terminalWiringInputWidth I), (width, (terminalQuadSlotOrdinal u v slot).val),
        List.ofFn fair), List.ofFn (bitsAppend (terminalSuffixCommonSource groups data) prev))) =
      terminalQuadRawAt fair (terminalFairQuadStart S.terminalNativeLayout t.val) width slot := by
  have hLayout := terminalLayoutFromWiredPrefix_eq S data hw hPlan groups prev
  unfold terminalSuffixTapeWord
  dsimp only
  rw [hLayout]
  unfold terminalReadWord terminalQuadRawAt
  rw [← terminalReadWordAt_eq_tapeWord]
  funext j
  exact List.getD_ofFn _ j false

/-- The group description of a fixed level is an input projection at every suffix step. -/
theorem terminalSuffixDescription_project {α : Type} {U V Q : ℕ}
    (plans : α → SetupPlan C I o) (data : α → TerminalWiringData C I)
    (i : TerminalSuffixIndex C) (groups : C.LevelDescriptions I) (t : Fin C.levels) :
    QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i
      (fun x => terminalSuffixCommonSource groups (data x)))
      (fun _ => C.pairing.encodeDesc (C.groupIndex I) (groups t)) 0 := by
  refine (QuadComputes.project (fun j => Fin.castAdd _ (Fin.natAdd (C.terminalWiringInputWidth I)
    (finProdFinEquiv (t, j))))).eq_output ?_
  intro p
  funext j
  simp only [terminalSuffixInputSource, terminalSuffixCommonSource, bitsAppend, Fin.append_left,
    Fin.append_right, quadEncodeVector, Equiv.symm_apply_apply]

end Native

end Obfuscation.FE1

end
