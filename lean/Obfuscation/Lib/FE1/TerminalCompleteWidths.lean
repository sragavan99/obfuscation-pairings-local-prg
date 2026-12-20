module

public import Obfuscation.Lib.FE1.PublicWorkKeyCounts
public import Obfuscation.Defs.FE1.OrderForward
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Obfuscation.Lib.FE1.PublicWorkSizes
import Obfuscation.Lib.Bilinear.Floors

/-!
Checks the exact complete quadratic word widths from the live raw
instruction records and the fixed root column count.
Outside Lean: cslib-frontier's polynomial-time list maps, unary arithmetic,
bounded binary-to-unary minimum and unary sums; Lean's list equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Bilinear Turing.MultiTapeTM ComputableInPolyTime

def terminalRawSelectorColumnCount (payload side : ℕ) (node : RawSelector) : ℕ :=
  let count := node.2.length
  let triples := min count (node.1.getD 2 0) * min count (node.1.getD 3 0)
  selectorKeyColumnCount payload (digitBase (min side (node.1.getD 1 0))) triples

private theorem selectorColumnCount_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × RawSelector => terminalRawSelectorColumnCount p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) rawSelectorEncoding) encUnary := by
  let par := fst (encProd encUnary encUnary) rawSelectorEncoding
  let record := snd (encProd encUnary encUnary) rawSelectorEncoding
  have raw := record.fst'
  have count := (length_list encNat).comp record.snd'
  have g := binary_min_unary' count (listGetD_binary (encA := encNat) 0 raw (const 2))
  have m := binary_min_unary' count (listGetD_binary (encA := encNat) 0 raw (const 3))
  have r := binary_min_unary' par.snd' (listGetD_binary (encA := encNat) 0 raw (const 1))
  have digit := unary_pow_clog_const (unary_add' r (const 1)) 2 4
  simpa only [terminalRawSelectorColumnCount, selectorKeyColumnCount, pow_two, digitBase, digitExponent, Function.comp_def] using
    unary_mul' (unary_mul' (unary_mul' (const 2) par.fst') (unary_mul' g m)) (unary_mul' digit digit)

def terminalRawColumns (C : Configuration) (p : InstructionInput) (root t : ℕ) : ℕ :=
  let I := instanceOfShape p.1
  let widths := pairingPublicWidths C.implementation (C.groupIndex I)
  let payload := payloadLength (widths.getD 2 0) (widths.getD 3 0)
  if t = 0 then root else
    ((rawIncoming p.2 t).map (terminalRawSelectorColumnCount payload (C.matrixSide I))).sum

private theorem terminalRawColumns_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput × ℕ => terminalRawColumns C p.1 p.2 t)
      (encProd instructionInputEncoding encUnary) encUnary := by
  by_cases h : t = 0
  · simp only [terminalRawColumns, h, ite_true]
    exact snd instructionInputEncoding encUnary
  · let head := fst instructionInputEncoding encUnary
    have shape := head.fst'
    have groups := (computable_keyGroupWidths C valid).comp shape
    have one := listGetDWithInput groups (const 2) 0
    have two := listGetDWithInput groups (const 3) 0
    have pay := unary_add' (const 1)
      (unary_mul' (const 2) (unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)))
    have side := (computable_matrixSide C).comp shape
    have selectors := (computable_rawIncoming t).comp head.snd'
    have counts := mapWith selectorColumnCount_polyTime (pay.prod side) selectors
    simpa only [terminalRawColumns, h, ite_false, payloadLength, payloadShareLength, Function.comp_def] using (unary_sum.comp counts)

def terminalRawCompleteWidth (C : Configuration) (p : InstructionInput) (root t : ℕ) : ℕ :=
  let I := instanceOfShape p.1
  let widths := pairingPublicWidths C.implementation (C.groupIndex I)
  let one := widths.getD 2 0
  let two := widths.getD 3 0
  let u := rawFirstWidth C p t
  let v := rawSecondWidth C p t
  rawLevelKeyWidth C p t + (terminalRawColumns C p root t * 3 * two +
    (3 * one + (u * one + ((2 * v + 2 * u) * one + v * two))))

theorem terminalRawCompleteWidth_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput × ℕ => terminalRawCompleteWidth C p.1 p.2 t)
      (encProd instructionInputEncoding encUnary) encUnary := by
  let head := fst instructionInputEncoding encUnary
  have groups := (computable_keyGroupWidths C valid).comp head.fst'
  have one := listGetDWithInput groups (const 2) 0
  have two := listGetDWithInput groups (const 3) 0
  have u := (computable_rawFirstWidth C valid t).comp head
  have v := (computable_rawSecondWidth C valid t).comp head
  have pk := (computable_rawLevelKeyWidth C valid t).comp head
  have keys := unary_mul' (unary_mul' (terminalRawColumns_polyTime C valid t) (const 3)) two
  have ct := unary_add' (unary_mul' (const 3) one) (unary_add' (unary_mul' u one)
    (unary_add' (unary_mul' (unary_add' (unary_mul' (const 2) v) (unary_mul' (const 2) u)) one) (unary_mul' v two)))
  exact unary_add' pk (unary_add' keys ct)

private theorem rawIncoming_native {k : ℕ} (ins : InstructionList k) (t : Fin k) :
    rawIncoming ins.raw t.val = (ins.incoming t).map SelectionInstructions.raw := by
  unfold rawIncoming InstructionList.incoming InstructionList.previousLevel
  by_cases h : t.val = 0
  · simp [h]
  · let j : Fin k := ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩
    have eq := rawLevelAt_eq ins j
    change rawLevelAt ins.raw (t.val - 1) = _ at eq
    rw [ite_eq_right h, dite_eq_left (Nat.pos_of_ne_zero h), eq]
    rfl

private theorem selectorColumnCount_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) (S : SelectionInstructions)
    (mem : S ∈ P.instructions.incoming t) :
    terminalRawSelectorColumnCount (SelectorPayloadLength C.pairing (C.groupIndex I)) (C.matrixSide I) S.raw =
      S.outputCount C.pairing (C.groupIndex I) := by
  unfold InstructionList.incoming at mem
  cases prev : InstructionList.previousLevel t with
  | none => simp [prev] at mem
  | some j =>
    have hMem : S ∈ (P.instructions.levels j).selectors := by simpa only [prev, Option.elim_some] using mem
    have hSize := ((correct.2.1 j).2.2.2.2.2.2.1 S hMem).1
    have hActive := correct.selectors_triples_pos j S hMem
    obtain ⟨node, _, _, hCap, _, _, _⟩ := (correct.2.1 j).2.2.2.2.2.2.2.2.2.2 S hMem
    have cap := hCap.le.trans (P.descent.schedule.r_le P.descent.rowsPos P.descent.admissible node.2)
    have hg : S.grids ≤ S.triples := by
      have hm : 1 ≤ S.matchings := Nat.pos_of_mul_pos_left hActive
      simpa only [SelectionInstructions.triples, mul_one] using Nat.mul_le_mul_left S.grids hm
    have hm : S.matchings ≤ S.triples := by
      have hg : 1 ≤ S.grids := Nat.pos_of_mul_pos_right hActive
      simpa only [SelectionInstructions.triples, one_mul] using Nat.mul_le_mul_right S.matchings hg
    simp only [terminalRawSelectorColumnCount, SelectionInstructions.raw, Array.length_toList, hSize,
      List.getD_cons_zero, List.getD_cons_succ, Nat.min_eq_right cap, Nat.min_eq_right hg, Nat.min_eq_right hm]
    rfl

theorem terminalRawCompleteWidth_eq {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    terminalRawCompleteWidth C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) (C.rootColumns I) t.val =
      quadViewLength C.pairing (C.groupIndex I) (P.firstWidth t) (P.secondWidth t) (P.columns t) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  have cols : terminalRawColumns C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw)
      (C.rootColumns I) t.val = P.columns t := by
    unfold terminalRawColumns PublicPlan.columns InstructionList.columns InstructionList.keyColumnCount
    simp only [hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ, rawIncoming_native, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun S mem => selectorColumnCount_native correct t S mem)]
  simp only [terminalRawCompleteWidth, hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    rawLevelKeyWidth_eq_native correct t, rawFirstWidth_eq_native correct t, rawSecondWidth_eq_native correct t, cols]

end Obfuscation.FE1.PublicWorkNetwork

end
