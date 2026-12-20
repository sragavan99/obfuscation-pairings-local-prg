module

public import Obfuscation.Lib.FE1.PublicWorkWidthRates
public import Obfuscation.Lib.FE1.NativeLengthWords

/-!
Checks the size of the serialized FE key columns from the public list mass.
Outside Lean: Mathlib's `Finset.sum_le_sum`, `Fintype.card_fin`, and the
natural power and distributivity laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem selectorOutput_le (F : def_pairing) (κ : ℕ) (s : SelectionInstructions) :
    s.outputCount F κ ≤ 2 * SelectorPayloadLength F κ * s.publicWorkMass ^ 2 := by
  have hz : s.triples ≤ s.triples ^ 2 := by
    rcases Nat.eq_zero_or_pos s.triples with h | h
    · simp [h]
    · have hOne : 1 ≤ s.triples := h
      simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left s.triples hOne
  unfold SelectionInstructions.outputCount selectorKeyColumnCount SelectionInstructions.publicWorkMass
  calc
    _ ≤ 2 * SelectorPayloadLength F κ * (s.triples ^ 2) * (s.digitBase ^ 2) := by gcongr
    _ = _ := by rw [mul_pow]; ac_rfl

/-- The root columns and the columns from the preceding selector layer use one bound. -/
theorem InstructionList.columns_le_outputMass (ins : InstructionList C.levels) (t : Fin C.levels) :
    ins.columns (C := C) (I := I) t ≤ C.rootColumns I +
      2 * SelectorPayloadLength C.pairing (C.groupIndex I) * ins.publicWorkMass ^ 2 := by
  let F := C.pairing
  let κ := C.groupIndex I
  let L := SelectorPayloadLength F κ
  let T := ins.publicWorkMass
  let selectors := ins.incoming t
  have hMass : (selectors.map SelectionInstructions.publicWorkMass).sum ≤ T :=
    ins.incomingMass_le_publicWorkMass t
  have perNode (s : SelectionInstructions) (hs : s ∈ selectors) :
      s.outputCount F κ ≤ (2 * L * T) * s.publicWorkMass := by
    have hNode : s.publicWorkMass ≤ T := (List.le_sum_of_mem (List.mem_map_of_mem hs)).trans hMass
    calc
      _ ≤ 2 * L * s.publicWorkMass ^ 2 := selectorOutput_le F κ s
      _ = (2 * L * s.publicWorkMass) * s.publicWorkMass := by rw [pow_two, Nat.mul_assoc (2 * L)]
      _ ≤ _ := by gcongr
  have hSum : (selectors.map (fun s => s.outputCount F κ)).sum ≤ 2 * L * T ^ 2 := by
    calc
      _ ≤ (selectors.map fun s => (2 * L * T) * s.publicWorkMass).sum :=
        List.sum_le_sum perNode
      _ = (2 * L * T) * (selectors.map SelectionInstructions.publicWorkMass).sum := by
        change (selectors.map (((2 * L * T) * ·) ∘ SelectionInstructions.publicWorkMass)).sum = _
        rw [← List.map_map (l := selectors) (f := SelectionInstructions.publicWorkMass)
          (g := ((2 * L * T) * ·)), List.sum_map_mul_left]
        change 2 * L * T * ((selectors.map SelectionInstructions.publicWorkMass).map id).sum = _
        rw [List.map_id]
      _ ≤ (2 * L * T) * T := Nat.mul_le_mul_left _ hMass
      _ = _ := by rw [pow_two, Nat.mul_assoc (2 * L)]
  unfold InstructionList.columns InstructionList.keyColumnCount
  split
  · exact Nat.le_add_right _ _
  · exact hSum.trans (Nat.le_add_left _ _)

/-- The key includes one additional public-key word, the layout and three encodings per column. -/
theorem FunctionalKey.word_length_le_columns (key : FunctionalKey C I o) :
    let L := SelectorPayloadLength C.pairing (C.groupIndex I)
    let columns := C.rootColumns I + 2 * L * key.publicKey.instructions.publicWorkMass ^ 2
    key.word.length ≤ key.publicKey.word.length + key.layoutFrame.length +
      3 * C.pairing.elementLength .two (C.groupIndex I) * C.levels * columns := by
  intro L columns
  rw [key.word_length_eq_bound]
  unfold LengthChoice.functionalKeyBound
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc (3 * C.pairing.elementLength .two (C.groupIndex I)) C.levels columns]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _t : Fin C.levels, columns := Finset.sum_le_sum fun t _ =>
      (key.publicKey.instructions).columns_le_outputMass (C := C) (I := I) t
    _ = _ := by simp

end Obfuscation.FE1

end
