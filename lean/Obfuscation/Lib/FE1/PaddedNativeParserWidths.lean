module

public import Obfuscation.Lib.FE1.PublicWorkKeyParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: mathlib's `Nat.clog_pow_left` and cslib-frontier's binary
logarithm, arithmetic, map, and list sum machines.
Checks the exact key widths from native instruction records with no issuance hypothesis.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Bilinear

def exactRawSelectorMass (s : RawSelector) : ℕ :=
  (s.1.getD 2 0 * s.1.getD 3 0) * digitBase (s.1.getD 1 0)

theorem computable_exactDigitWidth : ComputableInPolyTime digitExponent encNat encUnary := by
  have length := binary_clog_two.comp (binary_add' (id' (encIn := encNat)) (const 1))
  have divide := unary_div' (unary_add' length (const 1)) (const 2)
  exact divide.of_enc_eq fun n => by
    simp only [digitExponent, Function.comp_apply]
    exact congrArg encUnary (Nat.clog_pow_left 2 2 (n + 1))

theorem computable_exactDigitBase : ComputableInPolyTime digitBase encNat encNat :=
  binary_two_pow.comp computable_exactDigitWidth

theorem computable_exactRawSelectorMass :
    ComputableInPolyTime exactRawSelectorMass rawSelectorEncoding encNat := by
  let fields := fst (encList encNat) (encList encNat)
  have hField (i : ℕ) := listGetD_binary (encA := encNat) 0 fields (const i)
  exact binary_mul' (binary_mul' (hField 2) (hField 3)) (computable_exactDigitBase.comp (hField 1))

theorem exactRawSelectorMass_eq (s : SelectionInstructions) :
    exactRawSelectorMass s.raw = s.triples * s.digitBase := rfl

theorem rawIncoming_eq_native {k : ℕ} (ins : InstructionList k) (t : Fin k) :
    rawIncoming ins.raw t.val = (ins.incoming t).map SelectionInstructions.raw := by
  unfold rawIncoming InstructionList.incoming InstructionList.previousLevel
  by_cases ht : t.val = 0
  · simp [ht]
  · let j : Fin k := ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩
    have h := rawLevelAt_eq ins j
    change rawLevelAt ins.raw (t.val - 1) = _ at h
    rw [ite_eq_right ht, dite_eq_left (Nat.pos_of_ne_zero ht), h]
    rfl

def exactRawExtraWidth (C : Configuration) (p : InstructionInput) (t copies : ℕ) : ℕ :=
  let dims := pairingPublicWidths C.implementation (C.groupIndex (instanceOfShape p.1))
  let one := dims.getD 2 0
  let two := dims.getD 3 0
  ((rawIncoming p.2 t).map fun s =>
    1 + exactRawSelectorMass s * (copies * payloadLength one two + payloadShareLength one two)).sum

theorem computable_exactRawExtraWidth (C : Configuration) (valid : C.Valid) (t copies : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => exactRawExtraWidth C p t copies)
      instructionInputEncoding encNat := by
  have shape := fst shapeEncoding rawInstructionsEncoding
  have group := (computable_keyGroupWidths C valid).comp shape
  have one := listGetDWithInput group (const 2) 0
  have two := listGetDWithInput group (const 3) 0
  have pay := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  have payload := unary_add' (const 1) (unary_mul' (const 2) pay)
  have factor := unary_to_binary.comp (unary_add' (unary_mul' (const copies) payload) pay)
  have incoming := (computable_rawIncoming t).comp (snd shapeEncoding rawInstructionsEncoding)
  have entry := binary_add' (const 1) (binary_mul'
    (computable_exactRawSelectorMass.comp (snd encNat rawSelectorEncoding))
    (fst encNat rawSelectorEncoding))
  exact binary_sum.comp (mapWith entry factor incoming)

def exactRawFirstWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let n := max 3 ((rawLevelAt p.2 t).2.1.length + exactRawExtraWidth C p t 8)
  if t = 0 then C.rootBlocks (instanceOfShape p.1) * n else n

def exactRawSecondWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  max 3 ((rawLevelAt p.2 t).2.2.1.length + exactRawExtraWidth C p t 4)

theorem computable_exactRawFirstWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => exactRawFirstWidth C p t)
      instructionInputEncoding encNat := by
  have fields := ((computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)).snd'.fst'
  have len := unary_to_binary.comp ((length_list rawProductEncoding).comp fields)
  have extra := computable_exactRawExtraWidth C valid t 8
  have padded := binary_max' (const 3) (binary_add' len extra)
  have root := unary_to_binary.comp ((computable_rootBlocks C).comp (fst shapeEncoding rawInstructionsEncoding))
  by_cases ht : t = 0
  · exact (binary_mul' root padded).of_enc_eq fun p => by simp only [exactRawFirstWidth, ht, ite_true]; rfl
  · exact padded.of_enc_eq fun p => by simp only [exactRawFirstWidth, ht, ite_false]; rfl

theorem computable_exactRawSecondWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => exactRawSecondWidth C p t)
      instructionInputEncoding encNat := by
  have fields := ((computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)).snd'.snd'.fst'
  have len := unary_to_binary.comp ((length_list (encSilentOption rawProductEncoding)).comp fields)
  exact binary_max' (const 3) (binary_add' len (computable_exactRawExtraWidth C valid t 4))

theorem exactRawFirstWidth_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawFirstWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      ins.firstWidth (C := C) (I := I) t := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawFirstWidth, exactRawExtraWidth, InstructionList.firstWidth, InstructionList.firstCount,
    hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ, rawLevelAt_eq,
    LevelInstructions.raw, List.length_map, Array.length_toList, rawIncoming_eq_native, List.map_map,
    Function.comp_def, exactRawSelectorMass_eq, SelectionInstructions.leftCount]

theorem exactRawSecondWidth_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawSecondWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      ins.secondWidth (C := C) (I := I) t := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawSecondWidth, exactRawExtraWidth, InstructionList.secondWidth, InstructionList.secondCount,
    hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ, rawLevelAt_eq,
    LevelInstructions.raw, List.length_map, Array.length_toList, rawIncoming_eq_native, List.map_map,
    Function.comp_def, exactRawSelectorMass_eq, SelectionInstructions.rightCount]

def exactRawLevelKeyWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let dims := pairingPublicWidths C.implementation (C.groupIndex (instanceOfShape p.1))
  rawQuadPublicKeyLength (dims.getD 0 0) (dims.getD 2 0) (dims.getD 3 0)
    (exactRawFirstWidth C p t) (exactRawSecondWidth C p t)

theorem computable_exactRawLevelKeyWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput => exactRawLevelKeyWidth C p t)
      instructionInputEncoding encNat := by
  have group := (computable_keyGroupWidths C valid).comp (fst shapeEncoding rawInstructionsEncoding)
  have width (i : ℕ) := unary_to_binary.comp (listGetDWithInput group (const i) 0)
  have u := computable_exactRawFirstWidth C valid t
  have v := computable_exactRawSecondWidth C valid t
  have one (n : InstructionInput → ℕ) (hn : ComputableInPolyTime n instructionInputEncoding encNat) :=
    binary_mul' (binary_mul' (const 2) hn) (width 2)
  have two (n : InstructionInput → ℕ) (hn : ComputableInPolyTime n instructionInputEncoding encNat) :=
    binary_mul' (binary_mul' (const 2) hn) (width 3)
  exact binary_add' (width 0)
    (binary_add' (one _ (const 3))
      (binary_add' (one _ (binary_add' (binary_mul' (const 2) v) (binary_mul' (const 2) u)))
        (binary_add' (one _ u) (binary_add' (two _ u) (two _ v)))))

theorem exactRawLevelKeyWidth_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawLevelKeyWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      quadPublicKeyLength C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t)
        (ins.secondWidth (C := C) (I := I) t) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawLevelKeyWidth, hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    exactRawFirstWidth_eq_native, exactRawSecondWidth_eq_native, rawQuadPublicKeyLength_eq]

end Obfuscation.FE1.PublicWorkNetwork

end
