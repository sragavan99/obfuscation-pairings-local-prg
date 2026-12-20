module

public import Obfuscation.Statements.thm_fe_sublinear
import Obfuscation.Proofs.lem_dims
import Obfuscation.Lib.FE1.Dimensions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's ceiling, `Nat.le_pow_clog`, real-power
comparison, and real-power multiplication and addition lemmas.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1

private theorem scale_for_succinctness (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance)
    (capPos : 0 < I.functionCap) (degreePos : 0 < C.functionRootDegree) :
    let YBar₀ := Theorem.feCapacityEnvelope B c C.capacityFloor
    (I.innerY B c C : ℝ) ≤ (YBar₀ : ℝ) * ((I.security + I.messageWidth + 2 : ℕ) : ℝ) *
      (I.functionCap : ℝ) ^ (1 / (C.functionRootDegree : ℝ)) := by
  dsimp only
  let k := levelCount B
  let j := powerDenominator c
  let b := stretchDenominator B
  let a := I.security + I.messageWidth + 2
  let r := (I.functionCap : ℝ) ^ (1 / (C.functionRootDegree : ℝ))
  let S := C.capacityFloor + I.security + I.messageWidth + 32 + k + j + b +
    compilerRootCeil C.functionRootDegree I.functionCap
  let YBar₀ := Theorem.feCapacityEnvelope B c C.capacityFloor
  have Sge : 1 < S := by dsimp [S]; omega
  have rounded : (I.innerY B c C : ℝ) ≤ 2 * (S : ℝ) := by
    have h := nextPowerOfTwo_natCeil_lt (x := (S : ℝ)) (Nat.one_lt_cast.mpr Sge)
    change (Theorem.nextPowerOfTwo S : ℝ) ≤ _
    simpa only [Nat.ceil_natCast] using h.le
  have rGeOne : 1 ≤ r := Real.one_le_rpow (Nat.one_le_cast.mpr capPos) (by positivity)
  have aGeOne : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (by dsimp [a]; omega)
  let X := (a : ℝ) * r
  have XgeOne : 1 ≤ X := one_le_mul_of_one_le_of_one_le aGeOne rGeOne
  have XgeA : (a : ℝ) ≤ X := le_mul_of_one_le_right (by positivity) rGeOne
  have XgeR : r ≤ X := le_mul_of_one_le_left (by positivity) aGeOne
  have ceilUpper : (compilerRootCeil C.functionRootDegree I.functionCap : ℝ) ≤ r + 1 := by
    rw [compilerRootCeil_eq_natCeil _ _ degreePos]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have Sbound : (S : ℝ) ≤ (C.capacityFloor : ℝ) + 33 + k + j + b + (a : ℝ) + r := by
    dsimp [S, a]
    push_cast
    linarith only [ceilUpper]
  have constBound : (C.capacityFloor : ℝ) + 33 + k + j + b ≤
      ((C.capacityFloor : ℝ) + 33 + k + j + b) * X :=
    le_mul_of_one_le_right (by positivity) XgeOne
  change (I.innerY B c C : ℝ) ≤ (YBar₀ : ℝ) * a * r
  calc
    _ ≤ 2 * (S : ℝ) := rounded
    _ ≤ (YBar₀ : ℝ) * X := by
      dsimp [YBar₀, Theorem.feCapacityEnvelope]
      push_cast
      nlinarith only [Sbound, constBound, XgeA, XgeR, XgeOne]
    _ = _ := by dsimp only [X]; ring

private theorem absorb_scale_constants (A YBar₀ C_H EStar : ℕ) (baseGe : 2 ≤ A) :
    (C_H : ℝ) * (YBar₀ : ℝ) ^ EStar * (A : ℝ) ^ EStar ≤
      (A : ℝ) ^ (Theorem.feAbsorptionExponent EStar C_H YBar₀) := by
  let L := Nat.clog 2 (2 + C_H * YBar₀ ^ EStar)
  have coeffBound : (C_H : ℝ) * (YBar₀ : ℝ) ^ EStar ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.le_add_left (C_H * YBar₀ ^ EStar) 2).trans (Nat.le_pow_clog (by decide) _)
  calc
    _ ≤ (2 : ℝ) ^ L * (A : ℝ) ^ EStar := mul_le_mul_of_nonneg_right coeffBound (by positivity)
    _ ≤ (A : ℝ) ^ L * (A : ℝ) ^ EStar :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr baseGe) _) (by positivity)
    _ = (A : ℝ) ^ (L + EStar) := (pow_add _ _ _).symm
    _ ≤ _ := by
      change (A : ℝ) ^ (L + EStar) ≤ (A : ℝ) ^ (2 + EStar + L)
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)

private theorem succinctness_chain (A YBar₀ C_H EStar Y H cap : ℕ) {gap : ℝ}
    (A_ge : 2 ≤ A) (capPos : 0 < cap)
    (scaleBound : (Y : ℝ) ≤ (YBar₀ : ℝ) * A * (cap : ℝ) ^ (1 / (H : ℝ)))
    (expBound : (EStar : ℝ) / H ≤ gap / 4) :
    (C_H : ℝ) * (Y : ℝ) ^ EStar * (cap : ℝ) ^ (1 - gap / 2) ≤
      (A : ℝ) ^ (Theorem.feAbsorptionExponent EStar C_H YBar₀) * (cap : ℝ) ^ (1 - gap / 4) := by
  let r := (cap : ℝ) ^ (1 / (H : ℝ))
  let factor := (C_H : ℝ) * (YBar₀ : ℝ) ^ EStar * (A : ℝ) ^ EStar
  have rootPower : r ^ EStar = (cap : ℝ) ^ ((EStar : ℝ) / H) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg cap),
      show (1 / (H : ℝ)) * EStar = (EStar : ℝ) / H by ring]
  have expLe : (EStar : ℝ) / H + (1 - gap / 2) ≤ 1 - gap / 4 := by linarith
  calc
    _ ≤ (C_H : ℝ) * ((YBar₀ : ℝ) * A * r) ^ EStar * (cap : ℝ) ^ (1 - gap / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) scaleBound _) (by positivity)) (by positivity)
    _ = factor * ((cap : ℝ) ^ ((EStar : ℝ) / H) * (cap : ℝ) ^ (1 - gap / 2)) := by
      rw [mul_pow, mul_pow, rootPower]
      dsimp [factor]
      ring
    _ = factor * (cap : ℝ) ^ ((EStar : ℝ) / H + (1 - gap / 2)) := by
      rw [Real.rpow_add (Nat.cast_pos.mpr capPos)]
    _ ≤ factor * (cap : ℝ) ^ (1 - gap / 4) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr capPos) expLe)
        (by dsimp [factor]; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_scale_constants A YBar₀ C_H EStar A_ge) (by positivity)

theorem thm_fe_sublinear : Statements.thm_fe_sublinear := by
  intro B c floor tape E₁ arityPos stretchPos cPos floorLower
  dsimp only
  intro coefficient coeffPos I securityPos widthPos capPos
  let b := stretchDenominator B
  let j := powerDenominator c
  let EStar := Theorem.feWorkExponent B c E₁
  let H := Theorem.feRootDegree B c E₁
  let C_H := Theorem.feEnlargedCoefficient B coefficient
  let YBar₀ := Theorem.feCapacityEnvelope B c floor
  let AStar := Theorem.feAbsorptionExponent EStar C_H YBar₀
  let C : Constants := ⟨floor, H, tape⟩
  let Y := I.innerY B c C
  let M := I.matrixWidth B c C
  let A := I.security + I.messageWidth + 2
  let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving B)
  have gapPos := (gamma_bounds B arityPos).1
  have Hpos : 0 < H := ((by unfold minimumRootDegree Theorem.feMinimumRootDegree; positivity) :
    0 < minimumRootDegree B c).trans_le (le_max_left _ _)
  have expLe : (EStar : ℝ) / H ≤ gamma B / 4 := by
    have expFloor : 4 * (EStar : ℝ) / gamma B ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h := (div_le_iff₀ gapPos).mp expFloor
    apply (div_le_iff₀ (Nat.cast_pos.mpr Hpos)).mpr
    linarith only [h]
  have rate : 1 / (2 / gamma B) = gamma B / 2 := by field_simp
  have mainBound : (C_H : ℝ) * (Y : ℝ) ^ EStar * (I.functionCap : ℝ) ^ (1 - gamma B / 2) ≤
      budget :=
    succinctness_chain A YBar₀ C_H EStar Y H I.functionCap (by dsimp [A]; omega) capPos
      (scale_for_succinctness B c C I capPos Hpos) expLe
  refine ⟨by simpa only [rate] using mainBound, ?_⟩
  have mBound := (lem_dims B c C I
    ⟨securityPos, widthPos, capPos, arityPos, stretchPos, cPos, floorLower, le_max_left _ _⟩).2.2.2.2.2.2
  rw [rate] at mBound
  have coefficientBound : coefficient * (2 : ℝ) ^ (2 * b + 6) ≤ (C_H : ℝ) := by
    dsimp only [C_H, Theorem.feEnlargedCoefficient, Theorem.feCoefficientFactor]
    push_cast
    rw [mul_comm coefficient]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have exponentBound : (Y : ℝ) ^ (E₁ + 8 * j * (b + 1)) ≤ (Y : ℝ) ^ EStar :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr (I.innerY_pos B c C)) (by
      change E₁ + 8 * j * (b + 1) ≤ 2 + E₁ + 8 * j * (b + 1)
      omega)
  have rawLe : coefficient * (Y : ℝ) ^ E₁ * (M : ℝ) ^ (2 - gamma B) ≤ budget := calc
    _ ≤ coefficient * (Y : ℝ) ^ E₁ *
          ((2 : ℝ) ^ (2 * b + 6) * (Y : ℝ) ^ (8 * j * (b + 1)) *
          (I.functionCap : ℝ) ^ (1 - gamma B / 2)) :=
      mul_le_mul_of_nonneg_left mBound (by positivity)
    _ = (coefficient * (2 : ℝ) ^ (2 * b + 6)) * (Y : ℝ) ^ (E₁ + 8 * j * (b + 1)) *
          (I.functionCap : ℝ) ^ (1 - gamma B / 2) := by rw [pow_add]; ring
    _ ≤ (C_H : ℝ) * (Y : ℝ) ^ EStar * (I.functionCap : ℝ) ^ (1 - gamma B / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul coefficientBound exponentBound (by positivity) (by positivity))
        (by positivity)
    _ ≤ _ := mainBound
  intro pk ct tapeBits enc pkBound ctBound tapeBound encBound
  exact ⟨pkBound.trans rawLe, ctBound.trans rawLe, tapeBound.trans rawLe, encBound.trans rawLe⟩

end Obfuscation

end
