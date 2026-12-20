module

public import Obfuscation.Lib.FE1.TerminalSelectorLayout
public import Obfuscation.Lib.FE1.TerminalTapeSlices
public import Obfuscation.Lib.FE1.PublicWorkSizes
import Obfuscation.Lib.Bilinear.Floors
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Checks that a live layout reader returns the exact native selector input
when the fair suffix is decoded from the bounded terminal coin.
Outside Lean: Lean's list indexing and finite ordinal laws and
cslib-frontier's `List.getD_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Bilinear PublicWorkNetwork

/-- Tape slicing agrees with the list reader's zero convention at every index. -/
theorem terminalReadWordAt_eq_tapeWord {cap : ℕ} (bits : def_bits cap) (offset width : ℕ) :
    terminalReadWordAt bits offset width = tapeWord width offset (List.ofFn bits) := by
  funext j
  simp only [terminalReadWordAt, tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases h : offset + j.val < cap
  · have fit : offset + j.val < (List.ofFn bits).length := by simpa only [List.length_ofFn] using h
    rw [dite_eq_left h, List.getElem?_eq_getElem fit, Option.getD_some, List.getElem_ofFn]
  · have out : (List.ofFn bits).length ≤ offset + j.val := by simpa only [List.length_ofFn] using Nat.le_of_not_gt h
    rw [dite_eq_right h, List.getElem?_eq_none out, Option.getD_none]

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

/-- The previous level of entry `i` in the ordered suffix list is ordinal `i`. -/
def terminalPrevious (i : Fin S.orderLaterLevels.length) : Fin C.levels :=
  ⟨i.val, i.isLt.trans_le (by simp [orderLaterLevels])⟩

theorem terminalLaterLevel_val (i : Fin S.orderLaterLevels.length) :
    S.orderLaterLevels[i.val].val = i.val + 1 := by
  dsimp only [orderLaterLevels]
  rw [List.getElem_drop, List.getElem_finRange]
  exact Nat.add_comm ..

theorem terminalLaterLevel_incoming (i : Fin S.orderLaterLevels.length) :
    S.plan.instructions.incoming S.orderLaterLevels[i.val] =
      (S.plan.instructions.levels (S.terminalPrevious i)).selectors := by
  unfold InstructionList.incoming InstructionList.previousLevel
  have t := S.terminalLaterLevel_val i
  have hPos : 0 < (S.orderLaterLevels[i.val]).val := by omega
  rw [dite_eq_left hPos]
  apply congrArg (fun j => (S.plan.instructions.levels j).selectors)
  apply Fin.ext
  simp only [t, terminalPrevious, Nat.add_sub_cancel]

/-- The native incoming instructions fit the raw selector parser. -/
theorem terminalIncoming_good (correct : S.plan.InstructionsCorrect)
    (i : Fin S.orderLaterLevels.length) :
    ∀ node ∈ S.plan.instructions.incoming S.orderLaterLevels[i.val],
      node.matchingCap ≤ C.matrixSide I ∧ node.omissions.size = node.triples ∧ 0 < node.triples := by
  rw [S.terminalLaterLevel_incoming i]
  intro node mem
  let prev := S.terminalPrevious i
  have size := ((correct.2.1 prev).2.2.2.2.2.2.1 node mem).1
  obtain ⟨n, _, _, cap, _, _, _⟩ := (correct.2.1 prev).2.2.2.2.2.2.2.2.2.2 node mem
  exact ⟨cap.le.trans (S.plan.descent.schedule.r_le S.plan.descent.rowsPos S.plan.descent.admissible n.2),
    size, correct.selectors_triples_pos prev node mem⟩

/-- Decode the whole incoming selector tape at its native live offset. -/
theorem terminalSelectorSuffix_readPrefix {capacity : ℕ} (fits : S.terminalTapeCodec.width ≤ capacity)
    (fair : def_bits capacity) (i : Fin S.orderLaterLevels.length) :
    let t := S.orderLaterLevels[i.val]
    let codec := terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.plan.instructions.incoming t)
    (S.orderSuffixTapeAt S.orderLaterLevels i ((S.terminalTapeCodec.readPrefix fits fair).2)).1 =
      codec.read (tapeWord codec.width (terminalFairLevelStart S.terminalNativeLayout t.val) (List.ofFn fair)) := by
  intro t codec
  rw [S.terminalSuffixLevel_readPrefix fits fair i]
  let qu := TerminalTapeCodec.uniformBlocks (width := C.scalarTapeWidth I)
    (terminalQuadSlotOrdinal (S.plan.firstWidth t) (S.plan.secondWidth t))
  let start := terminalFairLevelStart S.terminalNativeLayout t.val
  change ((codec.prod qu).readSlice fair start).1 = _
  rw [TerminalTapeCodec.readSlice_prod_fst]
  exact congrArg codec.read (terminalReadWordAt_eq_tapeWord fair _ _)

/-- The live layout metadata and native typed view address identical reader ports. -/
theorem terminalSelectorNativeReadInput_eq
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (i : Fin S.orderLaterLevels.length) (column : ℕ) (ct fair zero₁ zero₂ : List Bool) :
    let t := S.orderLaterLevels[i.val]
    let prev := S.terminalPrevious i
    let F := C.pairing
    let κ := C.groupIndex I
    let ell := C.scalarTapeWidth I
    terminalSelectorLayoutReadInput i.val
      (S.terminalNativeLayout, (C.matrixSide I, column, F.elementLength .one κ, F.elementLength .two κ),
        ct, fair, zero₁, zero₂) =
      terminalSelectorLevelReadInput (C.matrixSide I) (terminalFairLevelStart S.terminalNativeLayout t.val) column
        ((S.plan.instructions.incoming t).map SelectionInstructions.raw)
        (S.plan.firstWidth prev) (S.plan.secondWidth prev)
        (F.elementLength .one κ) (F.elementLength .two κ) ell (SelectorPayloadLength F κ)
        ct fair zero₁ zero₂ := by
  intro t prev F κ ell
  have ht : t.val = prev.val + 1 := S.terminalLaterLevel_val i
  have hNext : prev.val + 1 < C.levels := by rw [← ht]; exact t.isLt
  have hIndex : t = ⟨prev.val + 1, hNext⟩ := Fin.ext ht
  dsimp only [terminalNativeLayout, PublicPlan.firstWidth, PublicPlan.secondWidth, InstructionList.firstWidth,
    InstructionList.secondWidth]
  rw [hIndex, hPlan]
  exact terminalSelectorLayoutReadInput_eq (C.descentPlan I (C.rows I S.wirings) S.hk) _ _ prev hNext column ct fair zero₁ zero₂

set_option maxHeartbeats 800000 in
/-- The Boolean output of the live layout reader is the native packed selector input. -/
theorem terminalSelectorLayoutRead_eq
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect)
    (i : Fin S.orderLaterLevels.length) (column : ℕ) {capacity packed : ℕ}
    (fits : S.terminalTapeCodec.width ≤ capacity) (fair : def_bits capacity)
    (ct : def_bits (quadCiphertextLength C.pairing (C.groupIndex I)
      (S.plan.firstWidth (S.terminalPrevious i)) (S.plan.secondWidth (S.terminalPrevious i))))
    (ctFits : quadCiphertextLength C.pairing (C.groupIndex I)
      (S.plan.firstWidth (S.terminalPrevious i)) (S.plan.secondWidth (S.terminalPrevious i)) ≤ packed) :
    let F := C.pairing
    let κ := C.groupIndex I
    let ell := C.scalarTapeWidth I
    let old := S.groups (S.terminalPrevious i)
    let t := S.orderLaterLevels[i.val]
    BitString.ofList (terminalSelectorWordWidth F κ ell)
      (terminalReadSelectorLevel (terminalSelectorLayoutReadInput i.val
        (S.terminalNativeLayout, (C.matrixSide I, column, F.elementLength .one κ, F.elementLength .two κ),
          List.ofFn (terminalPadWord (m := packed) ct), List.ofFn fair,
          List.ofFn (F.encode .one κ old 0), List.ofFn (F.encode .two κ old 0)))) =
      terminalSelectorColumnWord (terminalSelectorColumnRead old ct (S.plan.instructions.incoming t)
        (S.orderSuffixTapeAt S.orderLaterLevels i ((S.terminalTapeCodec.readPrefix fits fair).2)).1 column) := by
  intro F κ ell old t
  have hRaw := S.terminalSelectorNativeReadInput_eq hPlan i column
    (List.ofFn (terminalPadWord (m := packed) ct)) (List.ofFn fair)
    (List.ofFn (F.encode .one κ old 0)) (List.ofFn (F.encode .two κ old 0))
  have hTape := S.terminalSelectorSuffix_readPrefix fits fair i
  dsimp only at hRaw hTape
  rw [hRaw, hTape]
  exact terminalReadSelectorLevel_eq (C.matrixSide I) _ column _ (S.terminalIncoming_good correct i) old ct ctFits (List.ofFn fair)

end SetupPlan

end Obfuscation.FE1

end
