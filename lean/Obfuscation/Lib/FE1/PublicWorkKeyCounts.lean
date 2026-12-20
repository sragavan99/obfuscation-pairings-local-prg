module

public import Obfuscation.Lib.FE1.PublicWorkKeyDimensions
public import Obfuscation.Statements.def_instruction_list
import Obfuscation.Lib.Bilinear.Floors
import Obfuscation.Lib.FE1.PublicWorkSizes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

/-!
Checks the padded quadratic key widths computed from the raw instruction
records, including the root block expansion and previous-level extras.
Outside Lean: cslib-frontier's list-map, unary sum and arithmetic
composition theorems, and Lean's list indexing and natural arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Bilinear

abbrev InstructionInput := Shape × RawInstructions
abbrev instructionInputEncoding : InstructionInput ↪ List Bool :=
  encProd shapeEncoding rawInstructionsEncoding

def rawLevelAt (R : RawInstructions) (t : ℕ) : RawLevel :=
  R.2.getD t (0, [], [], [])

def rawIncoming (R : RawInstructions) (t : ℕ) : List RawSelector :=
  if t = 0 then [] else (rawLevelAt R (t - 1)).2.2.2

def rawFirstWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let I := instanceOfShape p.1
  let dims := pairingPublicWidths C.implementation (C.groupIndex I)
  let one := dims.getD 2 0
  let two := dims.getD 3 0
  let n := max 3 ((rawLevelAt p.2 t).2.1.length +
    ((rawIncoming p.2 t).map (rawSelectorCount (8 * payloadLength one two + payloadShareLength one two)
      (C.matrixSide I))).sum)
  if t = 0 then C.rootBlocks I * n else n

def rawSecondWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let I := instanceOfShape p.1
  let dims := pairingPublicWidths C.implementation (C.groupIndex I)
  let one := dims.getD 2 0
  let two := dims.getD 3 0
  max 3 ((rawLevelAt p.2 t).2.2.1.length +
    ((rawIncoming p.2 t).map (rawSelectorCount (4 * payloadLength one two + payloadShareLength one two)
      (C.matrixSide I))).sum)

def rawLevelKeyWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let dims := pairingPublicWidths C.implementation (C.groupIndex (instanceOfShape p.1))
  rawQuadPublicKeyLength (dims.getD 0 0) (dims.getD 2 0) (dims.getD 3 0)
    (rawFirstWidth C p t) (rawSecondWidth C p t)

theorem computable_rawLevelAt (t : ℕ) :
    ComputableInPolyTime (fun r : RawInstructions => rawLevelAt r t) rawInstructionsEncoding rawLevelEncoding :=
  listGetDWithInput (snd encNat (encList rawLevelEncoding)) (const t) (0, [], [], [])

theorem computable_rawIncoming (t : ℕ) :
    ComputableInPolyTime (fun r : RawInstructions => rawIncoming r t) rawInstructionsEncoding
      (encList rawSelectorEncoding) := by
  by_cases h : t = 0
  · simp only [rawIncoming, h, ite_true]
    exact const []
  · simp only [rawIncoming, h, ite_false]
    exact (computable_rawLevelAt (t - 1)).snd'.snd'.snd'

theorem computable_keyGroupWidths (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : Shape =>
      pairingPublicWidths C.implementation (C.groupIndex (instanceOfShape p)))
      shapeEncoding (encList encUnary) :=
  (computable_pairingPublicWidths C.implementation valid.2.1).comp (computable_groupIndex C)

set_option maxHeartbeats 700000 in
private theorem computable_rawExtraWidth (C : Configuration) (valid : C.Valid) (t copies : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput =>
      let I := instanceOfShape p.1
      let dims := pairingPublicWidths C.implementation (C.groupIndex I)
      let one := dims.getD 2 0
      let two := dims.getD 3 0
      ((rawIncoming p.2 t).map (rawSelectorCount (copies * payloadLength one two +
        payloadShareLength one two) (C.matrixSide I))).sum)
      instructionInputEncoding encUnary := by
  have shape := fst shapeEncoding rawInstructionsEncoding
  have group := (computable_keyGroupWidths C valid).comp shape
  have one := listGetDWithInput group (const 2) 0
  have two := listGetDWithInput group (const 3) 0
  have pay := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  have payload := unary_add' (const 1) (unary_mul' (const 2) pay)
  have factor := unary_add' (unary_mul' (const copies) payload) pay
  have side := (computable_matrixSide C).comp shape
  have incoming := (computable_rawIncoming t).comp (snd shapeEncoding rawInstructionsEncoding)
  have mapped := mapWith (encIn := instructionInputEncoding) (encA := rawSelectorEncoding)
    (encB := encUnary) computable_rawSelectorCount (factor.prod side) incoming
  exact (unary_sum.comp mapped).of_enc_eq (fun _ => rfl)

theorem computable_rawFirstWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => rawFirstWidth C p t) instructionInputEncoding encUnary := by
  have head := ((computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)).snd'.fst'
  have len := (length_list rawProductEncoding).comp head
  have extra := computable_rawExtraWidth C valid t 8
  have padded := unary_max.comp ((const 3).prod (unary_add' len extra))
  have root := (computable_rootBlocks C).comp (fst shapeEncoding rawInstructionsEncoding)
  refine ((const (t == 0) (encIn := instructionInputEncoding) (encOut := encBool)).ite
    (unary_mul' root padded) padded).of_enc_eq ?_
  intro p
  simp only [rawFirstWidth, beq_iff_eq, Function.comp_apply]

theorem computable_rawSecondWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => rawSecondWidth C p t) instructionInputEncoding encUnary := by
  have head := ((computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)).snd'.snd'.fst'
  have len := (length_list (encSilentOption rawProductEncoding)).comp head
  exact unary_max.comp ((const 3).prod (unary_add' len (computable_rawExtraWidth C valid t 4)))

theorem computable_rawLevelKeyWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => rawLevelKeyWidth C p t)
      instructionInputEncoding encUnary := by
  have group := (computable_keyGroupWidths C valid).comp (fst shapeEncoding rawInstructionsEncoding)
  have desc := listGetDWithInput group (const 0) 0
  have one := listGetDWithInput group (const 2) 0
  have two := listGetDWithInput group (const 3) 0
  have u := computable_rawFirstWidth C valid t
  have v := computable_rawSecondWidth C valid t
  unfold rawLevelKeyWidth rawQuadPublicKeyLength rawGroupMatrixLength
  polytime [instructionInputEncoding]

theorem rawLevelAt_eq {k : ℕ} (ins : InstructionList k) (t : Fin k) :
    rawLevelAt ins.raw t.val = (ins.levels t).raw := by
  simp [rawLevelAt, InstructionList.raw, List.getD_eq_getElem?_getD, t.isLt]

private theorem rawIncoming_eq {k : ℕ} (ins : InstructionList k) (t : Fin k) :
    rawIncoming ins.raw t.val = (ins.incoming t).map SelectionInstructions.raw := by
  unfold rawIncoming InstructionList.incoming InstructionList.previousLevel
  by_cases ht : t.val = 0
  · simp [ht]
  · let j : Fin k := ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩
    have h := rawLevelAt_eq ins j
    change rawLevelAt ins.raw (t.val - 1) = _ at h
    rw [ite_eq_right ht, dite_eq_left (Nat.pos_of_ne_zero ht), h]
    rfl

theorem rawSelectorCount_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) (S : SelectionInstructions)
    (hS : S ∈ P.instructions.incoming t) (copies : ℕ) :
    rawSelectorCount (copies * SelectorPayloadLength C.pairing (C.groupIndex I) +
      SelectorPayWidth C.pairing (C.groupIndex I)) (C.matrixSide I) S.raw =
      1 + S.triples * S.digitBase *
        (copies * SelectorPayloadLength C.pairing (C.groupIndex I) +
          SelectorPayWidth C.pairing (C.groupIndex I)) := by
  unfold InstructionList.incoming at hS
  cases hPrev : InstructionList.previousLevel t with
  | none => simp [hPrev] at hS
  | some j =>
    have hMem : S ∈ (P.instructions.levels j).selectors := by simpa only [hPrev, Option.elim_some] using hS
    have hSize := ((correct.2.1 j).2.2.2.2.2.2.1 S hMem).1
    have hActive := correct.selectors_triples_pos j S hMem
    obtain ⟨node, _, _, hCap, _, _, _⟩ := (correct.2.1 j).2.2.2.2.2.2.2.2.2.2 S hMem
    rw [rawSelectorCount, rawSelectorMass_eq _ _ (hCap.le.trans
      (P.descent.schedule.r_le P.descent.rowsPos P.descent.admissible node.2)) hSize hActive]

theorem rawFirstWidth_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    rawFirstWidth C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val =
      P.instructions.firstWidth (C := C) (I := I) t := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold rawFirstWidth InstructionList.firstWidth InstructionList.firstCount
  simp only [hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    rawLevelAt_eq, LevelInstructions.raw, List.length_map, Array.length_toList, rawIncoming_eq,
    List.map_map]
  have eq := List.map_congr_left (l := P.instructions.incoming t) (f :=
    rawSelectorCount (8 * payloadLength (C.pairing.elementLength .one (C.groupIndex I))
        (C.pairing.elementLength .two (C.groupIndex I)) +
      payloadShareLength (C.pairing.elementLength .one (C.groupIndex I))
        (C.pairing.elementLength .two (C.groupIndex I))) (C.matrixSide I) ∘ SelectionInstructions.raw)
      (g := fun S => S.leftCount C.pairing (C.groupIndex I))
      (fun S hm => rawSelectorCount_eq_native correct t S hm 8)
  rw [eq]

theorem rawSecondWidth_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    rawSecondWidth C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val =
      P.instructions.secondWidth (C := C) (I := I) t := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold rawSecondWidth InstructionList.secondWidth InstructionList.secondCount
  simp only [hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    rawLevelAt_eq, LevelInstructions.raw, List.length_map, Array.length_toList, rawIncoming_eq,
    List.map_map]
  have eq := List.map_congr_left (l := P.instructions.incoming t) (f :=
    rawSelectorCount (4 * payloadLength (C.pairing.elementLength .one (C.groupIndex I))
        (C.pairing.elementLength .two (C.groupIndex I)) +
      payloadShareLength (C.pairing.elementLength .one (C.groupIndex I))
        (C.pairing.elementLength .two (C.groupIndex I))) (C.matrixSide I) ∘ SelectionInstructions.raw)
      (g := fun S => S.rightCount C.pairing (C.groupIndex I))
      (fun S hm => rawSelectorCount_eq_native correct t S hm 4)
  rw [eq]

theorem rawLevelKeyWidth_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    rawLevelKeyWidth C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val =
      quadPublicKeyLength C.pairing (C.groupIndex I) (P.instructions.firstWidth (C := C) (I := I) t)
        (P.instructions.secondWidth (C := C) (I := I) t) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [rawLevelKeyWidth, hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    rawFirstWidth_eq_native correct t, rawSecondWidth_eq_native correct t, rawQuadPublicKeyLength_eq]

end Obfuscation.FE1.PublicWorkNetwork

end
