module

public import Obfuscation.Statements.lem_native_lengths
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Checks the four native-parameter bounds of `lem:native-lengths`.
Outside Lean: `Mathlib.Data.Nat.Log` (`Nat.le_pow_clog`),
`Mathlib.Algebra.Order.Floor.Semiring` (`Nat.lt_floor_add_one`, `Nat.le_ceil`), and
`Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_mul`, `Real.rpow_natCast`,
`Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`).
-/

@[expose] public section

namespace Obfuscation

open FE1 Theorem

theorem lem_native_lengths : Statements.lem_native_lengths := by
  intro B c C F P jP keyBound _valid hc _capacity hP _hjP s levelCap hInputs _hCaps
  dsimp only
  let w := mainScale C s
  let A := constructionExponent B c
  have hw : 1 ≤ w := by unfold w mainScale; omega
  have scales (i : ℕ) :
      let I := mainLevelInstance C keyBound s i (levelCap i)
      w ^ 16 ≤ I.innerY B c C ∧ I.innerY B c C ≤ I.groupW B c C := by
    dsimp only
    constructor
    · calc
        w ^ 16 ≤ w ^ mainSecurityExponent keyBound :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        _ ≤ (mainLevelInstance C keyBound s i (levelCap i)).innerY B c C := by
          unfold Instance.innerY Instance.innerYAtDepth nextPowerOfTwo
          refine le_trans ?_ (Nat.le_pow_clog (by decide) _)
          unfold mainLevelInstance w
          dsimp only
          omega
    · exact Nat.le_add_right _ _
  have native (m : ℕ) (hm : m ∈ mainNativeLengths B c C keyBound s levelCap) :
      w ^ (5 * A) ≤ m := by
    rw [mainNativeLengths, ite_eq_left hInputs, Finset.mem_insert] at hm
    rcases hm with rfl | hi
    · change w ^ (5 * A) ≤ (2 * w ^ 5) ^ A
      rw [pow_mul w 5 A]
      exact Nat.pow_le_pow_left (by omega) A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
      let I := mainLevelInstance C keyBound s i (levelCap i)
      have hBase : I.innerY B c C ^ (4 * Theorem.powerDenominator c) ≤ I.outputBase B c C := by
        change _ ≤ 2 ^ Nat.clog 2 (I.outputBaseFloor B c C)
        exact (le_max_left _ _).trans (Nat.le_pow_clog (by decide) _)
      calc
        w ^ (5 * A) ≤ w ^ (16 * A) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (w ^ 16) ^ A := pow_mul _ _ _
        _ ≤ I.innerY B c C ^ A := Nat.pow_le_pow_left (scales i).1 _
        _ ≤ I.nativeLength B c C := by
          unfold A constructionExponent Instance.nativeLength
          rw [pow_mul]
          exact Nat.pow_le_pow_left hBase _
  refine ⟨fun i _ => scales i, native, ?_, ?_⟩
  · intro i _
    let I := mainLevelInstance C keyBound s i (levelCap i)
    have hInitial : 1 ≤ Instance.groupInitial P jP := by
      have hCoefficient : (0 : ℝ) < P.lowerOrderCoefficient := Rat.cast_pos.mpr hP.1
      refine le_trans ?_ (le_max_right _ _)
      have hPositive : (0 : ℝ) < (2 / (P.lowerOrderCoefficient : ℝ)) ^
          ((jP : ℝ) / ((jP : ℝ) - 1)) := Real.rpow_pos_of_pos (by positivity) _
      exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hPositive))
    constructor
    · rw [show 64 * jP = 16 * (4 * jP) by omega, pow_mul]
      exact Nat.pow_le_pow_left ((scales i).1.trans (scales i).2) _
    · exact Nat.le_mul_of_pos_left _ hInitial
  · have hcReal : 0 < (c : ℝ) := Rat.cast_pos.mpr hc
    have hJ : 1 / (c : ℝ) < (Theorem.powerDenominator c : ℝ) := by
      unfold Theorem.powerDenominator
      push_cast
      linarith only [Nat.lt_floor_add_one (1 / (c : ℝ))]
    have hJc := (div_lt_iff₀ hcReal).mp hJ
    have hB : (2 : ℝ) ≤ Theorem.stretchDenominator B := by
      exact_mod_cast (show 2 ≤ Theorem.stretchDenominator B by unfold Theorem.stretchDenominator; omega)
    have hA : 8 < (A : ℝ) * (c : ℝ) := by
      calc
        (8 : ℝ) = 4 * 1 * 2 := by norm_num
        _ ≤ 4 * 1 * (Theorem.stretchDenominator B : ℝ) := by gcongr
        _ < 4 * ((Theorem.powerDenominator c : ℝ) * (c : ℝ)) * (Theorem.stretchDenominator B : ℝ) := by
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hJc (by norm_num)) (by linarith)
        _ = (A : ℝ) * (c : ℝ) := by unfold A constructionExponent; push_cast; ring
    refine ⟨hA, fun m hm => ?_⟩
    have hwReal : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hNativeReal : (w : ℝ) ^ (5 * A : ℕ) ≤ m := by exact_mod_cast native m hm
    have hExponent : (40 : ℝ) ≤ ((5 * A : ℕ) : ℝ) * (c : ℝ) := by
      push_cast
      nlinarith only [hA]
    rw [← Real.rpow_natCast]
    calc
      (w : ℝ) ^ (40 : ℝ) ≤ (w : ℝ) ^ (((5 * A : ℕ) : ℝ) * (c : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hwReal hExponent
      _ = ((w : ℝ) ^ (5 * A : ℕ)) ^ (c : ℝ) := by
        rw [Real.rpow_mul (Nat.cast_nonneg w), Real.rpow_natCast]
      _ ≤ (m : ℝ) ^ (c : ℝ) := Real.rpow_le_rpow (by positivity) hNativeReal hcReal.le

end Obfuscation

end
