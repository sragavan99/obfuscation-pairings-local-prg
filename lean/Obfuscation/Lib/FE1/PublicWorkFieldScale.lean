module

public import Obfuscation.Lib.FE1.PublicWorkWidthRates

/-!
Checks the polynomial upper bound on instruction fields before binary
serialization, including the integer forest ordinal and column offset.
Outside Lean: Mathlib's natural power monotonicity and power product laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

set_option maxHeartbeats 500000 in
theorem publicWorkFieldBound_le {C : Configuration} {I : Instance} (valid : C.Valid)
    (ins : InstructionList C.levels) {X : ℕ} (hU : publicWorkUnit C I ≤ X)
    (hM : C.matrixSide I ≤ X) (hMass : ins.publicWorkMass ≤ X)
    (hTape : ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤ X) :
    publicWorkFieldBound C I ins ≤
      (400 + C.levels + 4 * (C.levels + 1) ^ 2 + 210 ^ C.levels) * X ^ (4 * C.levels + 4) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let mass := ins.publicWorkMass
  let L := SelectorPayloadLength F κ
  let order := C.orderBits I
  let roots := rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity
  let k := C.levels
  let inv := 16 * L * C.matrixSide I
  let d := 4 * k + 4
  have hX : 1 ≤ X := Nat.le_trans (show 1 ≤ publicWorkUnit C I from publicWorkUnit_pos C I) hU
  have hNat : C.nativeLength I ≤ X := (publicWork_nativeLength_le_matrixSide C I).trans hM
  have hSh : C.shares I ≤ X := (le_publicWorkUnit (C := C) (I := I) (x := C.shares I)
    (by simp [publicWorkUnits])).trans hU
  have hTy : C.matrixTypes I ≤ X := (le_publicWorkUnit (C := C) (I := I) (x := C.matrixTypes I)
    (by simp [publicWorkUnits])).trans hU
  have hOrder : order ≤ X := (le_publicWorkUnit (C := C) (I := I) (x := C.orderBits I)
    (by simp [publicWorkUnits])).trans hU
  have hRoot : roots ≤ X := (le_publicWorkUnit (C := C) (I := I) (x := roots)
    (by simp [publicWorkUnits, roots])).trans hU
  have hL : L ≤ 13 * X := (publicWork_payload_le_unit (I := I) valid).trans (Nat.mul_le_mul_left _ hU)
  have hInv : inv ≤ 208 * X ^ 2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hL) hM).trans_eq (by ring)
  have hAxis : (1 + InstructionList.publicWorkRowFactor F κ) * mass ≤ 116 * X ^ 2 := by
    have hR : InstructionList.publicWorkRowFactor F κ ≤ 115 * X := (publicWork_rowFactor_le_unit (I := I) valid).trans (Nat.mul_le_mul_left 115 hU)
    have h := Nat.mul_le_mul (show 1 + InstructionList.publicWorkRowFactor F κ ≤ 116 * X by omega) hMass
    exact h.trans_eq (by ring)
  have hCol : 2 * L * mass ^ 2 ≤ 26 * X ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.pow_le_pow_left hMass 2)).trans_eq (by ring)
  have hChild : 2 + inv * order ^ 2 ≤ 210 * X ^ 4 := by
    have hx : 1 ≤ X ^ 4 := Nat.pow_pos hX
    calc
      _ ≤ 2 + (208 * X ^ 2) * X ^ 2 :=
        Nat.add_le_add_left (Nat.mul_le_mul hInv (Nat.pow_le_pow_left hOrder 2)) _
      _ = 2 + 208 * X ^ 4 := by ring
      _ ≤ _ := by omega
  have hTree : roots * (2 + inv * order ^ 2) ^ k ≤ 210 ^ k * X ^ (4 * k + 1) := by
    calc
      _ ≤ X * (210 * X ^ 4) ^ k := Nat.mul_le_mul hRoot (Nat.pow_le_pow_left hChild k)
      _ = _ := by rw [mul_pow, pow_add, pow_mul, pow_one]; ring
  have hXd : 1 ≤ X ^ d := Nat.pow_pos hX
  have hXd1 : X ≤ X ^ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hX (show 1 ≤ d by dsimp [d]; omega)
  have hXd2 : X ^ 2 ≤ X ^ d := Nat.pow_le_pow_right hX (by dsimp [d]; omega)
  have hXd3 : X ^ 3 ≤ X ^ d := Nat.pow_le_pow_right hX (by dsimp [d]; omega)
  have hXdTree : X ^ (4 * k + 1) ≤ X ^ d := Nat.pow_le_pow_right hX (by dsimp [d]; omega)
  let limit := 4 * (k + 1) ^ 2
  change _ ≤ (400 + k + limit + 210 ^ k) * X ^ d
  change 8 + k + limit + mass + ins.tapeWidth F κ (C.scalarTapeWidth I) +
    C.shares I + C.matrixTypes I + C.matrixSide I + C.nativeLength I + order +
    inv + (1 + InstructionList.publicWorkRowFactor F κ) * mass + 2 * L * mass ^ 2 +
    roots * (2 + inv * order ^ 2) ^ k ≤ _
  calc
    _ ≤ 8 + k + limit + 7 * X + 324 * X ^ 2 + 26 * X ^ 3 + 210 ^ k * X ^ (4 * k + 1) := by
      change mass ≤ X at hMass
      change ins.tapeWidth F κ _ ≤ X at hTape
      omega
    _ ≤ (8 + k + limit) * X ^ d + 7 * X ^ d + 324 * X ^ d + 26 * X ^ d + 210 ^ k * X ^ d := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_
        (Nat.mul_le_mul_left _ hXd1)) (Nat.mul_le_mul_left _ hXd2)) (Nat.mul_le_mul_left _ hXd3))
        (Nat.mul_le_mul_left _ hXdTree)
      simpa only [mul_one] using Nat.mul_le_mul_left (8 + k + limit) hXd
    _ = (365 + k + limit + 210 ^ k) * X ^ d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Obfuscation.FE1

end
