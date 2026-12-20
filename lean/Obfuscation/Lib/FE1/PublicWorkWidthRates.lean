module

public import Obfuscation.Lib.FE1.PublicWorkUnits

/-!
Checks the tape, ciphertext and key charges in terms of the public-work
unit and the sum of the instruction mass and matrix-sampling charge.
Outside Lean: Lean's natural order and product laws and Mathlib's natural
power monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling

variable {C : Configuration} {I : Instance}

theorem publicWork_groupResource_le (valid : C.Valid) :
    C.pairing.descriptionLength (C.groupIndex I) ≤ publicWorkUnit C I ∧
      ∀ side, C.pairing.elementLength side (C.groupIndex I) ≤ publicWorkUnit C I := by
  have hP := valid.2.1.2.2.2.2.2.2.1 (C.groupIndex I)
  have hRes : C.implementation.resources.eval (C.groupIndex I + 1) ≤ publicWorkUnit C I :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  exact ⟨hP.2.2.1.trans hRes, fun side => (hP.2.2.2.2 side).trans hRes⟩

theorem publicWork_payload_le_unit (valid : C.Valid) :
    SelectorPayloadLength C.pairing (C.groupIndex I) ≤ 13 * publicWorkUnit C I := by
  obtain ⟨_, hGroup⟩ := publicWork_groupResource_le (I := I) valid
  have hOne := hGroup .one
  have hTwo := hGroup .two
  have hUnit := publicWorkUnit_pos C I
  change 1 + 2 * (C.pairing.elementLength .two (C.groupIndex I) +
    2 * C.pairing.elementLength .one (C.groupIndex I) + 3) ≤ _
  omega

theorem publicWork_rowFactor_le_unit (valid : C.Valid) :
    InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I) ≤ 115 * publicWorkUnit C I := by
  obtain ⟨_, hGroup⟩ := publicWork_groupResource_le (I := I) valid
  have hOne := hGroup .one
  have hTwo := hGroup .two
  have hUnit := publicWorkUnit_pos C I
  have hPayload := publicWork_payload_le_unit (I := I) valid
  change 5 + 8 * SelectorPayloadLength C.pairing (C.groupIndex I) +
    (C.pairing.elementLength .two (C.groupIndex I) +
      2 * C.pairing.elementLength .one (C.groupIndex I) + 3) ≤ _
  omega

private theorem publicWork_drawFactor_le_unit (valid : C.Valid) :
    6 * C.scalarTapeWidth I + publicWorkDrawFactor C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤
      100 * publicWorkUnit C I ^ 2 := by
  let U := publicWorkUnit C I
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hTape : C.scalarTapeWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hPayload := publicWork_payload_le_unit (I := I) valid
  change 6 * C.scalarTapeWidth I +
    (2 + C.scalarTapeWidth I * (6 * SelectorPayloadLength C.pairing (C.groupIndex I) + 3)) ≤ 100 * U ^ 2
  calc
    _ ≤ 6 * U + (2 + U * (81 * U)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hTape)
        (Nat.add_le_add_left (Nat.mul_le_mul hTape (by change _ ≤ 81 * publicWorkUnit C I; omega)) _)
    _ ≤ _ := by
      have hU2 : U ≤ U ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
      rw [show U * (81 * U) = 81 * U ^ 2 by ring]
      omega

private theorem publicWork_seedCoefficient_le_unit (C : Configuration) (I : Instance) :
    publicWorkSeedCoefficient C I ≤ publicWorkUnit C I ^ 3 := by
  let U := publicWorkUnit C I
  have hShare : C.shares I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hType : C.matrixTypes I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hSeed : SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent ≤ U :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  unfold publicWorkSeedCoefficient
  exact (Nat.mul_le_mul (Nat.mul_le_mul hShare hType) hSeed).trans_eq (by ring)

private theorem publicWork_wiringCoefficient_le_unit (C : Configuration) (I : Instance) :
    publicWorkWiringCoefficient C I ≤ 4 * publicWorkUnit C I ^ 3 := by
  let U := publicWorkUnit C I
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hU2 : U ≤ U ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
  have hShare : C.shares I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hArity : C.generator.arity ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hTable : 2 ^ C.generator.arity ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hLog : SPRG.logLength (C.nativeLength I) ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hLogPow : SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent ≤ U :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  unfold publicWorkWiringCoefficient
  calc
    _ ≤ U * (2 * U + U * U + U) :=
      Nat.mul_le_mul hShare (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ hLogPow) (Nat.mul_le_mul hArity hLog)) hTable)
    _ ≤ U * (4 * U ^ 2) := Nat.mul_le_mul_left _ (by rw [← pow_two]; omega)
    _ = _ := by change _ = 4 * U ^ 3; ring

theorem publicWork_tapeWidth_le_unit (valid : C.Valid) (P : PublicPlan C I)
    (correct : P.InstructionsCorrect) :
    let ins := P.instructions
    ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤
      100 * publicWorkUnit C I ^ 3 * (C.matrixSide I * C.nativeLength I + ins.publicWorkMass) := by
  let U := publicWorkUnit C I
  let N := C.matrixSide I * C.nativeLength I
  let ins := P.instructions
  let mass := ins.publicWorkMass
  let tape := ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hU2 : U ≤ U ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
  have hU3 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right hU (by decide)
  have hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos _) (C.nativeLength_pos I)
  have hPad : C.padBits I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hShares : C.shares I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hExt : C.extendedWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hPrefix : ins.prefixWidth ≤ (3 * U ^ 3) * N := by
    rw [correct.1]
    refine (publicWork_encryptionPrefixWidth_le C I).trans ?_
    have hBase : C.padBits I + C.shares I * C.extendedWidth I ≤ 2 * U ^ 3 := calc
      _ ≤ U + U * U := Nat.add_le_add hPad (Nat.mul_le_mul hShares hExt)
      _ ≤ _ := by rw [← pow_two]; omega
    calc
      _ ≤ 2 * U ^ 3 + U ^ 3 * N :=
        Nat.add_le_add hBase (Nat.mul_le_mul_right _ (publicWork_seedCoefficient_le_unit C I))
      _ ≤ 2 * U ^ 3 * N + U ^ 3 * N :=
        Nat.add_le_add_right (by simpa only [mul_one] using Nat.mul_le_mul_left (2 * U ^ 3) hN) _
      _ = _ := by ring
  change tape ≤ _
  calc
    _ ≤ ins.prefixWidth +
        (6 * C.scalarTapeWidth I + publicWorkDrawFactor C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) * mass :=
      ins.tapeWidth_le_publicWorkMass _ _ _ correct.selectors_triples_pos
    _ ≤ (3 * U ^ 3) * N + (100 * U ^ 2) * mass :=
      Nat.add_le_add hPrefix (Nat.mul_le_mul_right _ (publicWork_drawFactor_le_unit (I := I) valid))
    _ ≤ (100 * U ^ 3) * N + (100 * U ^ 3) * mass :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU3))
    _ = _ := by change _ = 100 * U ^ 3 * (N + mass); ring

theorem publicWork_ciphertextWidth_le_unit (valid : C.Valid) (P : PublicPlan C I)
    (correct : P.InstructionsCorrect) :
    let ins := P.instructions
    Ciphertext.wordWidth C I ins ≤
      2072 * publicWorkUnit C I ^ 4 * (C.matrixSide I * C.nativeLength I + ins.publicWorkMass) := by
  let U := publicWorkUnit C I
  let N := C.matrixSide I * C.nativeLength I
  let ins := P.instructions
  let mass := ins.publicWorkMass
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hU4 : U ^ 2 ≤ U ^ 4 := Nat.pow_le_pow_right hU (by decide)
  have hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos _) (C.nativeLength_pos I)
  obtain ⟨_, hGroup⟩ := publicWork_groupResource_le (I := I) valid
  have hOne : C.pairing.elementLength .one (C.groupIndex I) ≤ U := hGroup .one
  have hTwo : C.pairing.elementLength .two (C.groupIndex I) ≤ U := hGroup .two
  have hLevels : C.levels ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hRoot : C.rootBlocks I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hB : wB (C.scalarTapeWidth I) ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hRow : InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I) ≤ 115 * U :=
    publicWork_rowFactor_le_unit (I := I) valid
  have hBase : 2 * wB (C.scalarTapeWidth I) * C.pairing.elementLength .two (C.groupIndex I) ≤ 2 * U ^ 4 :=
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) hTwo).trans_eq (by ring)).trans (Nat.mul_le_mul_left _ hU4)
  have hRate : (C.levels * (8 * C.pairing.elementLength .one (C.groupIndex I) +
      C.pairing.elementLength .two (C.groupIndex I)) *
      ((1 + C.rootBlocks I) * InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I))) ≤ 2070 * U ^ 4 := by
    calc
      _ ≤ (U * (9 * U)) * ((2 * U) * (115 * U)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hLevels (by omega)) (Nat.mul_le_mul (by omega) hRow)
      _ = _ := by ring
  refine (Ciphertext.wordWidth_le_publicWorkMass C I ins correct.selectors_triples_pos).trans ?_
  calc
    _ ≤ 2 * U ^ 4 + (2070 * U ^ 4) * mass :=
      Nat.add_le_add hBase (Nat.mul_le_mul_right _ hRate)
    _ ≤ (2072 * U ^ 4) * N + (2072 * U ^ 4) * mass :=
      Nat.add_le_add ((by omega : 2 * U ^ 4 ≤ 2072 * U ^ 4).trans
        (by simpa only [mul_one] using Nat.mul_le_mul_left (2072 * U ^ 4) hN))
        (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by change _ = 2072 * U ^ 4 * (N + mass); ring

theorem publicWork_keyLength_le_unit (valid : C.Valid) (pk : PublicKey C I)
    (active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples) :
    pk.word.length ≤
      4835 * publicWorkUnit C I ^ 4 * (C.matrixSide I * C.nativeLength I + pk.instructions.publicWorkMass) +
      pk.instructions.word.length := by
  let U := publicWorkUnit C I
  let N := C.matrixSide I * C.nativeLength I
  let mass := pk.instructions.publicWorkMass
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hU4 : U ≤ U ^ 4 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 4)
  have hU34 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right hU (by decide)
  have hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos _) (C.nativeLength_pos I)
  obtain ⟨hDescription, hGroup⟩ := publicWork_groupResource_le (I := I) valid
  have hDesc : C.pairing.descriptionLength (C.groupIndex I) ≤ U := hDescription
  have hOne : C.pairing.elementLength .one (C.groupIndex I) ≤ U := hGroup .one
  have hTwo : C.pairing.elementLength .two (C.groupIndex I) ≤ U := hGroup .two
  have hLevels : C.levels ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hRoot : C.rootBlocks I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hWord : I.word.length ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hRow : InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I) ≤ 115 * U :=
    publicWork_rowFactor_le_unit (I := I) valid
  have hRate : (C.levels * (C.pairing.descriptionLength (C.groupIndex I) +
      16 * C.pairing.elementLength .one (C.groupIndex I) + 4 * C.pairing.elementLength .two (C.groupIndex I)) *
      ((1 + C.rootBlocks I) * InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I))) ≤ 4830 * U ^ 4 := by
    calc
      _ ≤ (U * (21 * U)) * ((2 * U) * (115 * U)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hLevels (by omega)) (Nat.mul_le_mul (by omega) hRow)
      _ = _ := by ring
  have hWire : C.shares I * C.wiringWidth I ≤ (4 * U ^ 4) * N :=
    (publicWork_wiringWidth_le C I).trans
      (Nat.mul_le_mul_right _ ((publicWork_wiringCoefficient_le_unit C I).trans (Nat.mul_le_mul_left _ hU34)))
  have hHead : I.word.length + C.shares I * C.wiringWidth I ≤ (5 * U ^ 4) * N := calc
    _ ≤ U ^ 4 + (4 * U ^ 4) * N := Nat.add_le_add (hWord.trans hU4) hWire
    _ ≤ U ^ 4 * N + (4 * U ^ 4) * N :=
      Nat.add_le_add_right (by simpa only [mul_one] using Nat.mul_le_mul_left (U ^ 4) hN) _
    _ = _ := by ring
  refine (pk.word_length_le_publicWorkMass active).trans ?_
  calc
    _ ≤ (5 * U ^ 4) * N + pk.instructions.word.length + (4830 * U ^ 4) * mass :=
      Nat.add_le_add (Nat.add_le_add_right hHead _) (Nat.mul_le_mul_right _ hRate)
    _ ≤ (4835 * U ^ 4) * N + pk.instructions.word.length + (4835 * U ^ 4) * mass :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
        (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by change _ = 4835 * U ^ 4 * (N + mass) + pk.instructions.word.length; ring

end Obfuscation.FE1

end
