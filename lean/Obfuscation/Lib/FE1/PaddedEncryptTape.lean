module

public import Obfuscation.Lib.FE1.PaddedNativeParserWidths
public import Obfuscation.Lib.FE1.TerminalSelectorWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: Mathlib's `Fin.sum_ofFn` and
cslib-frontier's binary arithmetic, powers, list maps and bounded conversion.
Checks the exact encryption-tape width of arbitrary parsed instructions,
and reads any tape offset in binary with the native zero extension.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Bilinear ExpGarbling Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- A row or selector can name an arbitrarily large binary tape offset. -/
theorem terminalReadWord_binary_polyTime {α : Type} {enc : α ↪ List Bool}
    {width offset : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary) (ho : ComputableInPolyTime offset enc encNat)
    (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => terminalReadWord (width x) (offset x) (word x)) enc encBits := by
  have capped := binary_min_unary' (length_bits.comp hword) ho
  refine (terminalReadWord_polyTime hw capped hword).of_enc_eq (fun a => congrArg encBits ?_)
  dsimp only [Function.comp_apply]
  by_cases h : (word a).length ≤ offset a
  · rw [Nat.min_eq_left h]
    simp only [terminalReadWord, tapeWord, List.drop_eq_nil_of_le h, List.drop_length]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]

theorem bitsTakeBinary {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n enc encNat) (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun p => (word p).take (n p)) enc encBits := by
  refine (bitsTakeWithInput hw (binary_min_unary' (length_bits.comp hw) hn)).of_enc_eq
    (fun a => congrArg encBits ?_)
  dsimp only [Function.comp_apply]
  by_cases h : (word a).length ≤ n a
  · rw [Nat.min_eq_left h, List.take_of_length_le h, List.take_of_length_le le_rfl]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]

/-- The actual selector tape size uses the dimensions in the supplied record. -/
def exactRawSelectorTapeWidth (payload draw : ℕ) (S : RawSelector) : ℕ :=
  let cap := S.1.getD 1 0
  let g := S.1.getD 2 0
  let m := S.1.getD 3 0
  let triples := g * m
  2 * digitExponent cap * triples +
    draw * selectorWeightDrawCount payload (digitBase cap) g m + 3 * draw * triples

theorem exactRawSelectorTapeWidth_eq {F : def_pairing} (κ draw : ℕ) (S : SelectionInstructions) :
    exactRawSelectorTapeWidth (SelectorPayloadLength F κ) draw S.raw = S.drawWidth F κ draw := by
  simp only [exactRawSelectorTapeWidth, SelectionInstructions.raw, SelectionInstructions.drawWidth,
    SelectionInstructions.lengthCounts, SelectionInstructions.counts, LengthChoice.selectionTapeBits,
    LengthChoice.selectionOmissions, SelectionInstructions.triples, List.getD_cons_succ, List.getD_cons_zero]

theorem computable_exactRawSelectorTapeWidth :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × RawSelector => exactRawSelectorTapeWidth p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) rawSelectorEncoding) encNat := by
  let param := encProd encNat encNat
  let h := id' (encIn := encProd param rawSelectorEncoding)
  let raw := h.snd'.fst'
  let cap := listGetD_binary (encA := encNat) 0 raw (const 1)
  let g := listGetD_binary (encA := encNat) 0 raw (const 2)
  let m := listGetD_binary (encA := encNat) 0 raw (const 3)
  let triples := binary_mul.comp (g.prod m)
  let exp := unary_to_binary.comp (computable_exactDigitWidth.comp cap)
  let base := computable_exactDigitBase.comp cap
  let draw := h.fst'.snd'
  let payload := h.fst'.fst'
  have fields := binary_mul.comp ((binary_mul.comp (payload.prod base)).prod
    (binary_add' (binary_mul.comp ((const 4).prod g)) (binary_mul.comp ((const 2).prod m))))
  exact binary_add' (binary_add' (binary_mul.comp ((binary_mul.comp ((const 2).prod exp)).prod triples))
    (binary_mul.comp (draw.prod fields))) (binary_mul.comp ((binary_mul.comp ((const 3).prod draw)).prod triples))

def exactRawEncryptionTapeWidth (C : Configuration) (p : InstructionInput) : ℕ :=
  let I := instanceOfShape p.1
  let κ := C.groupIndex I
  let draw := C.scalarTapeWidth I
  let charge := exactRawSelectorTapeWidth (SelectorPayloadLength C.pairing κ) draw
  p.2.1 + ((List.range C.levels).map fun t =>
    6 * draw + ((rawLevelAt p.2 t).2.2.2.map charge).sum).sum

private theorem computable_exactRawTapeLevelWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p : InstructionInput =>
      let I := instanceOfShape p.1
      let draw := C.scalarTapeWidth I
      let charge := exactRawSelectorTapeWidth (SelectorPayloadLength C.pairing (C.groupIndex I)) draw
      6 * draw + ((rawLevelAt p.2 t).2.2.2.map charge).sum) instructionInputEncoding encNat := by
  let shape := fst shapeEncoding rawInstructionsEncoding
  let group := (computable_keyGroupWidths C valid).comp shape
  have one := listGetDWithInput group (const 2) 0
  have two := listGetDWithInput group (const 3) 0
  have share := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  have payload := unary_to_binary.comp (unary_add' (const 1) (unary_mul' (const 2) share))
  have draw := (computable_drawBits C).comp shape
  have selectors := ((computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)).snd'.snd'.snd'
  have mapped := mapWith (encIn := instructionInputEncoding) (encB := encNat)
    computable_exactRawSelectorTapeWidth (payload.prod (unary_to_binary.comp draw)) selectors
  exact binary_add' (unary_to_binary.comp (unary_mul' (const 6) draw)) (binary_sum.comp mapped)

theorem computable_exactRawEncryptionTapeWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (exactRawEncryptionTapeWidth C) instructionInputEncoding encNat :=
  binary_add' (snd shapeEncoding rawInstructionsEncoding).fst'
    (binary_sum.comp (mapConst (List.range C.levels) (fun t _ => computable_exactRawTapeLevelWidth C valid t)))

theorem exactRawEncryptionTapeWidth_eq (C : Configuration) (I : Instance) (ins : InstructionList C.levels) :
    exactRawEncryptionTapeWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) =
      ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold exactRawEncryptionTapeWidth InstructionList.tapeWidth
  simp only [hI]
  apply congrArg (ins.prefixWidth + ·)
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, rawLevelAt_eq ins ⟨i, hi⟩,
    LevelInstructions.raw, List.map_map]
  congr 2

end Obfuscation.FE1.PublicWorkNetwork

end
