module

public import Obfuscation.Statements.lem_group_params
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Outside Lean: cslib-frontier's `PMF.pi_uniformOfFintype` and `PMF.pi_map`.
Mathlib's ceiling inequalities, `Nat.le_pow_clog`, real powers, and
`Real.le_logb_iff_rpow_le` and `Real.logb_le_iff_le_rpow`.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability

namespace FE1

theorem groupParameter_ge_initial {F : def_pairing} (P : Theorem.PairingImplementation F)
    (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ) :
    Instance.groupInitial P jP ≤ I.groupParameter B c C P jP := by
  unfold Instance.groupParameter
  have widthPos : 0 < I.groupW B c C :=
    (I.innerY_pos B c C).trans_le (Nat.le_add_right _ _)
  exact Nat.le_mul_of_pos_right _ (pow_pos widthPos _)

theorem generated_order_log_bounds {F : def_pairing} (P : Theorem.PairingImplementation F)
    (valid : P.Valid) (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ)
    {d : F.Desc (I.groupParameter B c C P jP)}
    (sampled : d ∈ (F.setup (I.groupParameter B c C P jP)).support) :
    let κ := I.groupParameter B c C P jP
    (P.lowerOrderCoefficient : ℝ) * κ ≤ Real.logb 2 (F.order κ d) ∧
      Real.logb 2 (F.order κ d) ≤ P.upperOrderCoefficient * (κ : ℝ) :=
  valid.2.2.2.2.2.1 _ ((le_max_left _ _).trans (groupParameter_ge_initial P B c C I jP)) d sampled

theorem generated_order_le_power {F : def_pairing} (P : Theorem.PairingImplementation F)
    (valid : P.Valid) (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ)
    {d : F.Desc (I.groupParameter B c C P jP)}
    (sampled : d ∈ (F.setup (I.groupParameter B c C P jP)).support) :
    let κ := I.groupParameter B c C P jP
    F.order κ d ≤ (2 : ℕ) ^ (P.upperOrderCoefficient * κ) := by
  dsimp only
  have orderPos : (0 : ℝ) < F.order (I.groupParameter B c C P jP) d := by
    exact_mod_cast Nat.zero_lt_two.trans_le ((F.orderFloor_ge_two _).trans (F.orderFloor_le _ d))
  have upper := (generated_order_log_bounds P valid B c C I jP sampled).2
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) orderPos).mp upper
  rw [← Nat.cast_mul, Real.rpow_natCast] at h
  exact_mod_cast h

private theorem levelGroupLaw_eq_product {F : def_pairing} (P : Theorem.PairingImplementation F)
    (valid : P.Valid) (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ) :
    levelGroupLaw P I B c C jP = independentLevelGroups F (levelCount B) (I.groupParameter B c C P jP) := by
  let κ := I.groupParameter B c C P jP
  let _ : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  unfold levelGroupLaw independentLevelGroups groupsOnTape
  dsimp only
  rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map]
  change PMF.pi (fun _ : Fin (levelCount B) => (uniformBits _).map (P.setupDescription κ)) =
    PMF.pi (fun _ : Fin (levelCount B) => F.setup κ)
  rw [valid.2.2.2.1 κ]

private theorem scale_ge_capacity (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants) :
    C.capacityFloor ≤ I.innerY B c C := by
  let floor := C.capacityFloor + I.security + I.messageWidth + 32 + levelCount B +
    powerDenominator c + stretchDenominator B + compilerRootCeil C.functionRootDegree I.functionCap
  change C.capacityFloor ≤ 2 ^ Nat.clog 2 floor
  exact (show C.capacityFloor ≤ floor by dsimp [floor]; omega).trans (Nat.le_pow_clog (by decide) _)

private theorem orderThreshold {cp j initial κ : ℝ} (cpPos : 0 < cp) (cpLeOne : cp ≤ 1)
    (jGtOne : 1 < j) (initialLower : (2 / cp) ^ (j / (j - 1)) ≤ initial)
    (κGeInitial : initial ≤ κ) :
    2 ≤ cp * initial ∧ 2 * κ ^ (1 / j) ≤ cp * κ := by
  have jSubPos : 0 < j - 1 := sub_pos.mpr jGtOne
  have baseGeOne : 1 ≤ 2 / cp := (le_div_iff₀ cpPos).mpr (by linarith)
  have powerGeOne : 1 ≤ j / (j - 1) := (le_div_iff₀ jSubPos).mpr (by linarith)
  have baseLower : 2 / cp ≤ initial :=
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le baseGeOne powerGeOne
      : 2 / cp ≤ (2 / cp) ^ (j / (j - 1))).trans initialLower
  refine ⟨by simpa only [mul_comm] using (div_le_iff₀ cpPos).mp baseLower, ?_⟩
  have kLower := initialLower.trans κGeInitial
  have jPos : 0 < j := by linarith
  have κPos : 0 < κ := (by positivity : 0 < (2 / cp) ^ (j / (j - 1))).trans_le kLower
  have expProduct : (j / (j - 1)) * ((j - 1) / j) = 1 := by field_simp
  have expSum : (j - 1) / j + 1 / j = 1 := by field_simp; ring
  have baseLeKappa : 2 / cp ≤ κ ^ ((j - 1) / j) := by
    have h := Real.rpow_le_rpow (by positivity) kLower (by positivity : 0 ≤ (j - 1) / j)
    rwa [← Real.rpow_mul (by positivity), expProduct, Real.rpow_one] at h
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ cpPos).mp baseLeKappa)
    (Real.rpow_nonneg κPos.le (1 / j))
  rwa [mul_comm _ cp, mul_assoc, ← Real.rpow_add κPos, expSum, Real.rpow_one] at h

private theorem widthForcesOrder {W M jP p : ℕ} (positiveExponent : 0 < jP)
    (orderPos : 0 < p) (widthOfMatrix : Nat.clog 2 (2 * M + 2) ≤ W)
    (bound : (2 : ℝ) * (W : ℝ) ^ (4 * jP) ≤ Real.logb 2 p) : 4 * M < p := by
  have powWidth : 2 * M + 2 ≤ (2 : ℕ) ^ W :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) widthOfMatrix)
  have Wle : (W : ℝ) ≤ (W : ℝ) ^ (4 * jP) := by
    exact_mod_cast Nat.le_pow (Nat.mul_pos (by decide : 0 < 4) positiveExponent)
  have pLower : (2 : ℝ) ^ (2 * W : ℕ) ≤ p := by
    rw [← Real.rpow_natCast]
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr orderPos)).mp
    push_cast
    exact (mul_le_mul_of_nonneg_left Wle (by norm_num)).trans bound
  have hM : (2 : ℝ) * M + 2 ≤ (2 : ℝ) ^ W := by exact_mod_cast powWidth
  have fourM : 4 * (M : ℝ) < p := calc
    _ < (2 * (M : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg (M : ℝ)]
    _ ≤ ((2 : ℝ) ^ W) ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
    _ ≤ p := by simpa only [← pow_mul, mul_comm W] using pLower
  exact_mod_cast fourM

end FE1

open FE1

theorem lem_group_params : Statements.lem_group_params := by
  intro F P B c C I jP valid shapeValid jPBound
  dsimp only
  let W := I.groupW B c C
  let κ := I.groupParameter B c C P jP
  let initial := Instance.groupInitial P jP
  let M := I.matrixWidth B c C
  let cp : ℝ := P.lowerOrderCoefficient
  let j : ℝ := jP
  have widthLower : 32 ≤ W :=
    shapeValid.2.2.2.2.2.2.1.trans ((scale_ge_capacity I B c C).trans (Nat.le_add_right _ _))
  refine ⟨levelGroupLaw_eq_product P valid B c C I jP, widthLower, ?_⟩
  intro d sampled
  let p := F.order κ d
  have pPos : 0 < p :=
    Nat.zero_lt_two.trans_le ((F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d))
  have logLower := (generated_order_log_bounds P valid B c C I jP sampled).1
  change cp * (κ : ℝ) ≤ Real.logb 2 p at logLower
  have cpPos : 0 < cp := Rat.cast_pos.mpr valid.1
  have cpLeOne : cp ≤ 1 := by
    change (P.lowerOrderCoefficient : ℝ) ≤ 1
    exact_mod_cast valid.2.1
  have jGtOne : 1 < j := Nat.one_lt_cast.mpr (by omega)
  have initialLower : (2 / cp) ^ (j / (j - 1)) ≤ (initial : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right P.orderOnset
      (Nat.ceil ((2 / cp) ^ (j / (j - 1))))))
  obtain ⟨coeffLower, kappaLower⟩ := orderThreshold cpPos cpLeOne jGtOne initialLower
    (Nat.cast_le.mpr (groupParameter_ge_initial P B c C I jP))
  have logWidthLower : (2 : ℝ) * (W : ℝ) ^ (4 * jP) ≤ Real.logb 2 p := calc
    _ ≤ (cp * (initial : ℝ)) * (W : ℝ) ^ (4 * jP) :=
      mul_le_mul_of_nonneg_right coeffLower (by positivity)
    _ = cp * (κ : ℝ) := by rw [show κ = initial * W ^ (4 * jP) from rfl, Nat.cast_mul,
      Nat.cast_pow, mul_assoc]
    _ ≤ Real.logb 2 p := logLower
  have fourM : 4 * M < p :=
    widthForcesOrder (by omega) pPos (Nat.le_add_left _ _) logWidthLower
  have pUpper : p < (2 : ℕ) ^ (I.orderBits B c C P jP) :=
    (generated_order_le_power P valid B c C I jP sampled).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  exact ⟨logWidthLower, kappaLower.trans logLower, fourM, pUpper⟩

end Obfuscation

end
