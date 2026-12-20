module

public import Obfuscation.Statements.lem_dims
import Obfuscation.Lib.FE1.Dimensions
import Obfuscation.Lib.CompilerProof.HardnessScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's real powers, square roots, floor and ceiling,
`Nat.le_pow_clog` and `Nat.clog_pow`, and their order lemmas.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1

private theorem roundedBase_power (n k : ℕ) :
    Theorem.nextPowerOfTwo (Theorem.nextPowerOfTwo n ^ k) = Theorem.nextPowerOfTwo n ^ k := by
  unfold Theorem.nextPowerOfTwo
  rw [← pow_mul, Nat.clog_pow _ _ (by decide)]

private theorem dimension_root_power (cap b : ℕ) :
    let r := ((16 * cap : ℕ) : ℝ) ^ (1 / ((2 * b + 2 : ℕ) : ℝ))
    r ^ (b + 1) = 4 * Real.sqrt (cap : ℝ) := by
  dsimp only
  have e : (1 / ((2 * b + 2 : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ) = 1 / 2 := by
    push_cast
    have : 0 < (b : ℝ) + 1 := by positivity
    field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), e, ← Real.sqrt_eq_rpow]
  push_cast
  have sqrtSixteen : Real.sqrt (16 : ℝ) = 4 := calc
    _ = Real.sqrt ((4 : ℝ) ^ 2) := by norm_num
    _ = _ := Real.sqrt_sq (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), sqrtSixteen]

private theorem matrix_side_cases (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants) :
    let b := stretchDenominator B
    let j := powerDenominator c
    let Y := I.innerY B c C
    let M := I.matrixWidth B c C
    4 * Real.sqrt (I.functionCap : ℝ) ≤ M ∧
      (M = Y ^ (4 * j * (b + 1)) ∨ (M : ℝ) ≤ 2 ^ (b + 3) * Real.sqrt (I.functionCap : ℝ)) := by
  dsimp only
  let b := stretchDenominator B
  let j := powerDenominator c
  let Y := I.innerY B c C
  let w := I.outputBase B c C
  let M := I.matrixWidth B c C
  let r := ((16 * I.functionCap : ℕ) : ℝ) ^ (1 / ((2 * b + 2 : ℕ) : ℝ))
  let wFloor := I.outputBaseFloor B c C
  have rootEq : compilerRootCeil (2 * b + 2) (16 * I.functionCap) = Nat.ceil r :=
    compilerRootCeil_eq_natCeil _ _ (by omega)
  have ceilBase : Nat.ceil r ≤ w := by
    rw [← rootEq]
    exact (le_max_right (Y ^ (4 * j)) _).trans (Nat.le_pow_clog (by decide) wFloor)
  have rLeW : r ≤ (w : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ceilBase)
  have mEq : (M : ℝ) = (w : ℝ) ^ (b + 1) := Nat.cast_pow _ _
  have lower : 4 * Real.sqrt (I.functionCap : ℝ) ≤ M := by
    rw [← dimension_root_power I.functionCap b, mEq]
    exact pow_le_pow_left₀ (by positivity) rLeW _
  refine ⟨lower, ?_⟩
  change M = Y ^ (4 * j * (b + 1)) ∨ (M : ℝ) ≤ 2 ^ (b + 3) * Real.sqrt (I.functionCap : ℝ)
  by_cases first : compilerRootCeil (2 * b + 2) (16 * I.functionCap) ≤ Y ^ (4 * j)
  · left
    have rounded : w = Y ^ (4 * j) := by
      change Theorem.nextPowerOfTwo (max (Y ^ (4 * j)) (compilerRootCeil (2 * b + 2)
        (16 * I.functionCap))) = _
      rw [max_eq_left first]
      exact roundedBase_power _ _
    change w ^ (b + 1) = Y ^ (4 * j * (b + 1))
    rw [rounded, ← pow_mul]
  · right
    have yPower : 1 ≤ Y ^ (4 * j) := Nat.one_le_pow _ _ (I.innerY_pos B c C)
    have rGt : 1 < r := by
      have h : 1 < Nat.ceil r := yPower.trans_lt (by rwa [← rootEq, ← not_le])
      simpa using Nat.lt_ceil.mp h
    have wUpper : (w : ℝ) ≤ 2 * r := by
      change (Theorem.nextPowerOfTwo (max (Y ^ (4 * j)) (compilerRootCeil (2 * b + 2)
        (16 * I.functionCap))) : ℝ) ≤ _
      rw [max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge first)), rootEq]
      exact (nextPowerOfTwo_natCeil_lt rGt).le
    calc
      (M : ℝ) = (w : ℝ) ^ (b + 1) := mEq
      _ ≤ (2 * r) ^ (b + 1) := pow_le_pow_left₀ (by positivity) wUpper _
      _ = 2 ^ (b + 3) * Real.sqrt (I.functionCap : ℝ) := by
        rw [mul_pow, dimension_root_power I.functionCap b, show b + 3 = b + 1 + 2 by omega, pow_add]
        norm_num
        ring

private theorem matrix_side_upper (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants)
    (valid : I.Valid B c C) :
    let b := stretchDenominator B
    let j := powerDenominator c
    let Y := I.innerY B c C
    let M := I.matrixWidth B c C
    (M : ℝ) ≤ (2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1)) * Real.sqrt I.functionCap ∧
      M ≤ Y ^ C.functionRootDegree := by
  obtain ⟨_, _, capPos, _, _, _, floorLower, degreeLower⟩ := valid
  dsimp only
  let b := stretchDenominator B
  let j := powerDenominator c
  let Y := I.innerY B c C
  let M := I.matrixWidth B c C
  let H := C.functionRootDegree
  let target := 16 * (1 + j) * (1 + b) * (1 + levelCount B)
  have targetLe : target ≤ H := degreeLower
  have eLe : 4 * j * (b + 1) ≤ H := (show 4 * j * (b + 1) ≤ target by
    dsimp [target]
    calc
      4 * j * (b + 1) ≤ 16 * (1 + j) * (b + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 16 * (1 + j) * (1 + b) := by rw [Nat.add_comm b 1]
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)).trans targetLe
  have bLe : 2 * (b + 3) ≤ H := (show 2 * (b + 3) ≤ target by
    dsimp [target]
    calc
      2 * (b + 3) ≤ 16 * 1 * (1 + b) * 1 := by omega
      _ ≤ _ := by gcongr <;> omega).trans targetLe
  have Hpos : 0 < H := by omega
  let scaleInput := C.capacityFloor + I.security + I.messageWidth + 32 + levelCount B + j + b +
    compilerRootCeil H I.functionCap
  have scaleLower : scaleInput ≤ Y := Nat.le_pow_clog (by decide) _
  have yGe : 2 ≤ Y := by dsimp [scaleInput] at scaleLower; omega
  have capLe : I.functionCap ≤ Y ^ H := (Compiler.rootCeil_le_iff Hpos.ne').mp
    ((show compilerRootCeil H I.functionCap ≤ scaleInput by dsimp [scaleInput]; omega).trans scaleLower)
  have sqrtLe : Real.sqrt (I.functionCap : ℝ) ≤ (Y : ℝ) ^ ((H : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (H : ℝ) / 2 = (H : ℝ) * (1 / 2) by ring,
      Real.rpow_mul (Nat.cast_nonneg Y), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast capLe) (by norm_num)
  have scalePowerGeOne : (1 : ℝ) ≤ (Y : ℝ) ^ (4 * j * (b + 1)) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ Y by omega))
  have sqrtGeOne : (1 : ℝ) ≤ Real.sqrt (I.functionCap : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr capPos)
  rcases (matrix_side_cases I B c C).2 with direct | big
  · change M = Y ^ (4 * j * (b + 1)) at direct
    constructor
    · change (M : ℝ) ≤ _
      rw [direct, Nat.cast_pow]
      calc
        (Y : ℝ) ^ (4 * j * (b + 1)) ≤ (2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1)) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ _ := le_mul_of_one_le_right (by positivity) sqrtGeOne
    · change M ≤ Y ^ H
      rw [direct]
      exact Nat.pow_le_pow_right (by omega : 0 < Y) eLe
  · refine ⟨big.trans ?_, ?_⟩
    · calc
        (2 : ℝ) ^ (b + 3) * Real.sqrt (I.functionCap : ℝ) ≤
            ((2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1))) * Real.sqrt (I.functionCap : ℝ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) scalePowerGeOne)
            (Real.sqrt_nonneg _)
        _ = _ := rfl
    · have expLe : ((b + 3 : ℕ) : ℝ) ≤ (H : ℝ) / 2 := by
        have h : (↑(2 * (b + 3) : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr bLe
        push_cast at h ⊢
        linarith
      have powerOfTwoLe : (2 : ℝ) ^ (b + 3) ≤ (Y : ℝ) ^ ((H : ℝ) / 2) := calc
        _ ≤ (Y : ℝ) ^ (b + 3) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast yGe) _
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) expLe
      have upper : (M : ℝ) ≤ (Y : ℝ) ^ H := calc
        _ ≤ (2 : ℝ) ^ (b + 3) * Real.sqrt (I.functionCap : ℝ) := big
        _ ≤ (Y : ℝ) ^ ((H : ℝ) / 2) * (Y : ℝ) ^ ((H : ℝ) / 2) :=
          mul_le_mul powerOfTwoLe sqrtLe (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr (I.innerY_pos B c C)),
            show ((H : ℝ) / 2 + (H : ℝ) / 2) = H by ring, Real.rpow_natCast]
      exact_mod_cast upper

private theorem native_length_relations (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants)
    (stretchPos : 0 < B.stretch) :
    let M := I.matrixWidth B c C
    let nG := I.nativeLength B c C
    (nG : ℝ) = (M : ℝ) ^ (1 - alpha B) ∧ M ≤ SPRG.outputLength nG B.stretch := by
  dsimp only
  let b := stretchDenominator B
  let w := I.outputBase B c C
  let M := I.matrixWidth B c C
  let nG := I.nativeLength B c C
  have wPos : 0 < w := Nat.two_pow_pos _
  have wGeOne : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr wPos
  have mEq : (M : ℝ) = (w : ℝ) ^ (b + 1) := Nat.cast_pow _ _
  have nEq : (nG : ℝ) = (w : ℝ) ^ b := Nat.cast_pow _ _
  have expEq : ((b + 1 : ℕ) : ℝ) * (1 - alpha B) = b := by
    unfold alpha Theorem.feAlpha
    change ((b + 1 : ℕ) : ℝ) * (1 - 1 / ((b : ℝ) + 1)) = b
    push_cast
    have : 0 < (b : ℝ) + 1 := by positivity
    field_simp
    ring
  have stretchFits : 1 ≤ (b : ℝ) * B.stretch := by
    apply (div_le_iff₀ stretchPos).mp
    unfold b FE1.stretchDenominator Theorem.stretchDenominator
    push_cast
    linarith [Nat.lt_floor_add_one (1 / B.stretch)]
  refine ⟨?_, ?_⟩
  · change (nG : ℝ) = (M : ℝ) ^ (1 - alpha B)
    simp only [nEq, mEq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg w), expEq]
  · apply Nat.le_floor
    change (M : ℝ) ≤ (nG : ℝ) ^ (1 + B.stretch)
    simp only [mEq, nEq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg w)]
    apply Real.rpow_le_rpow_of_exponent_le wGeOne
    push_cast
    linarith

private theorem matrix_rpow_upper (Y M cap b j : ℕ) {gap : ℝ} (yPos : 0 < Y)
    (gapNonneg : 0 ≤ gap) (gapLeTwo : gap ≤ 2)
    (mLe : (M : ℝ) ≤ (2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1)) * Real.sqrt cap) :
    (M : ℝ) ^ (2 - gap) ≤
      (2 : ℝ) ^ (2 * b + 6) * (Y : ℝ) ^ (8 * j * (b + 1)) * (cap : ℝ) ^ (1 - gap / 2) := by
  let L := (2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1))
  have yGeOne : (1 : ℝ) ≤ Y := Nat.one_le_cast.mpr yPos
  have LGeOne : 1 ≤ L :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ yGeOne)
  have square : L ^ (2 : ℕ) = (2 : ℝ) ^ (2 * b + 6) * (Y : ℝ) ^ (8 * j * (b + 1)) := by
    dsimp [L]
    rw [mul_pow, ← pow_mul, ← pow_mul,
      show (b + 3) * 2 = 2 * b + 6 by omega, show 4 * j * (b + 1) * 2 = 8 * j * (b + 1) by ring]
  calc
    _ ≤ (L * Real.sqrt cap) ^ (2 - gap) := Real.rpow_le_rpow (by positivity) mLe (sub_nonneg.mpr gapLeTwo)
    _ = L ^ (2 - gap) * (cap : ℝ) ^ (1 - gap / 2) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ L) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg cap), show (1 / 2 : ℝ) * (2 - gap) = 1 - gap / 2 by ring]
    _ ≤ _ := by
      rw [← square]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le LGeOne (by push_cast; linarith)

theorem lem_dims : Statements.lem_dims := by
  intro B c C I valid
  dsimp only
  obtain ⟨gapPos, gapLeAlpha, alphaLt⟩ := gamma_bounds B valid.2.2.2.1
  let M := I.matrixWidth B c C
  let nG := I.nativeLength B c C
  have mPos : 0 < M := pow_pos (Nat.two_pow_pos _) _
  obtain ⟨mUpper, degreeBound⟩ := matrix_side_upper I B c C valid
  obtain ⟨nativeEq, capacity⟩ := native_length_relations I B c C valid.2.2.2.2.1
  refine ⟨(matrix_side_cases I B c C).1, mUpper, degreeBound, nativeEq, capacity, ?_, ?_⟩
  · change (M : ℝ) * (nG : ℝ) ≤ (M : ℝ) ^ (2 - gamma B)
    calc
      _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (1 - alpha B) := by rw [Real.rpow_one, nativeEq]
      _ = (M : ℝ) ^ (2 - alpha B) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr mPos)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr mPos)
        (sub_le_sub_left gapLeAlpha _)
  · have rate : 1 / (2 / gamma B) = gamma B / 2 := by field_simp
    rw [rate]
    exact matrix_rpow_upper _ _ _ _ _ (I.innerY_pos B c C) gapPos.le (by linarith) mUpper

end Obfuscation

end
