module

public import Obfuscation.Defs.FE1.SecurityCounts
public import Obfuscation.Lib.FE1.OrderBoundedWords
import Obfuscation.Lib.FE1.HybridAverages
import Obfuscation.Lib.TrackC.BilateralRank
import Obfuscation.Proofs.lem_group_params
import Obfuscation.Proofs.lem_modp_draw
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Outside Lean: Mathlib's `NNReal.coe_rpow`, `Real.rpow_neg`, `Real.rpow_natCast`,
`Real.le_logb_iff_rpow_le`, and finite sums, and cslib-frontier's
`PMF.dist_pi_le_sum`, `PMF.pi_uniformOfFintype`, `PMF.tsum_toReal`,
`PMF.tsum_toReal_mul_mono_support`, and `PMF.dist_bind_le`.

Checks the pointwise field-draw and inverse-order budgets of lem:fe-selective,
their averaging and the final arithmetic field-error bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF NNReal

theorem SecurityCounts.coe_fieldErrorUnit (W : ℕ) :
    (fieldErrorUnit W : ℝ) = ((2 : ℝ) ^ (2 * W ^ 4))⁻¹ := by
  rw [fieldErrorUnit, NNReal.coe_rpow]
  change (2 : ℝ) ^ (-(2 * (W : ℝ) ^ (4 : ℕ))) = _
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Nat.cast_pow,
    ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, Real.rpow_natCast]

theorem Configuration.one_div_order_sub_one_le_fieldErrorUnit
    (C : Configuration) (I : Instance) (valid : C.Valid) (shape : C.ValidInstance I)
    {d : C.pairing.Desc (C.groupIndex I)}
    (hd : d ∈ (C.pairing.setup (C.groupIndex I)).support) :
    1 / ((C.pairing.order (C.groupIndex I) d : ℝ) - 1) ≤
      (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) / 2 := by
  let W := C.groupW I
  let p := C.pairing.order (C.groupIndex I) d
  have hp : 2 ≤ p := (C.pairing.orderFloor_ge_two _).trans (C.pairing.orderFloor_le _ _)
  obtain ⟨_, hW, hlog⟩ := lem_group_params C.implementation C.generator C.compression
    C.constants I C.groupExponent valid.2.1 shape valid.2.2.1
  change 32 ≤ W at hW
  have hWpos : 0 < W ^ 4 := Nat.pow_pos (by omega)
  have hWsucc : W ^ 4 + 1 ≤ W ^ 5 := calc
    _ ≤ W ^ 4 * 2 := by omega
    _ ≤ W ^ 4 * W := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ W 4).symm
  have hexp : 2 * W ^ 4 + 2 ≤ 2 * W ^ (4 * C.groupExponent) := by
    have hj := valid.2.2.1
    have hpow := Nat.pow_le_pow_right (show 0 < W by omega)
      (show 5 ≤ 4 * C.groupExponent by omega)
    have h := Nat.mul_le_mul_left 2 (hWsucc.trans hpow)
    omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlower : (2 : ℝ) ^ (2 * W ^ 4 + 2) ≤ p := by
    rw [← Real.rpow_natCast]
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hp').mp
    have hcast : ((2 * W ^ 4 + 2 : ℕ) : ℝ) ≤ (2 : ℝ) * (W : ℝ) ^ (4 * C.groupExponent) := by
      exact_mod_cast hexp
    exact hcast.trans (hlog d hd).1
  rw [pow_add] at hlower
  norm_num at hlower
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * W ^ 4) := one_le_pow₀ (by norm_num)
  have horder : (0 : ℝ) < (p : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  change 1 / ((p : ℝ) - 1) ≤ (SecurityCounts.fieldErrorUnit W : ℝ) / 2
  rw [SecurityCounts.coe_fieldErrorUnit, inv_eq_one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem Configuration.groupAverage_inverse_order_le_fieldErrorUnit
    (C : Configuration) (I : Instance) (valid : C.Valid) (shape : C.ValidInstance I) :
    groupAverage C.pairing (C.groupIndex I) (fun d => 1 / ((C.pairing.order (C.groupIndex I) d : ℝ) - 1)) ≤
      (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) / 2 := by
  let law := C.pairing.setup (C.groupIndex I)
  let charge := fun d => 1 / ((C.pairing.order (C.groupIndex I) d : ℝ) - 1)
  let cap := (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) / 2
  have denominators d : (1 : ℝ) ≤ (C.pairing.order (C.groupIndex I) d : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ C.pairing.order (C.groupIndex I) d := by
      exact_mod_cast (C.pairing.orderFloor_ge_two _).trans (C.pairing.orderFloor_le _ _)
    linarith
  change ∑' d, (law d).toReal * charge d ≤ cap
  calc
    _ ≤ ∑' d, (law d).toReal * cap := by
      apply PMF.tsum_toReal_mul_mono_support law
      · exact summable_pmf_score law charge
          (fun d => one_div_nonneg.mpr (by linarith [denominators d]))
          (fun d => (div_le_one (by linarith [denominators d])).mpr (denominators d))
      · exact (PMF.summable_toReal law).mul_right cap
      · exact fun d hd => C.one_div_order_sub_one_le_fieldErrorUnit I valid shape hd
    _ = cap := by rw [tsum_mul_right, PMF.tsum_toReal, one_mul]

theorem Configuration.quadWidthSlack_le_fieldErrorUnit (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) :
    quadWidthSlack C.pairing (C.groupIndex I) ≤ SecurityCounts.fieldErrorUnit (C.groupW I) := by
  obtain ⟨d, hd, hmin⟩ := quadMinOrder_exists C.pairing (C.groupIndex I)
  have h := C.one_div_order_sub_one_le_fieldErrorUnit I valid shape hd
  rw [hmin] at h
  have hone : (1 : ℝ≥0) ≤ quadMinOrder C.pairing (C.groupIndex I) := by
    exact_mod_cast (show 1 ≤ quadMinOrder C.pairing (C.groupIndex I) from
      (by decide : 1 ≤ 2).trans (quadMinOrder_ge_two _ _))
  apply NNReal.coe_le_coe.mp
  unfold quadWidthSlack
  rw [NNReal.coe_div, NNReal.coe_sub hone, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show (2 : ℝ) = 2 * 1 from by norm_num, mul_div_assoc]
  linarith

/-- Replacing independent field draws after fixing their supported group descriptions. -/
theorem Configuration.boundedFieldDraws_dist (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) {ι : Type} [Fintype ι] [DecidableEq ι]
    (groups : ι → C.pairing.Desc (C.groupIndex I))
    (good : ∀ i, groups i ∈ (C.pairing.setup (C.groupIndex I)).support) :
    dist (PMF.pi fun i => modPDrawLaw (C.scalarTapeWidth I) (C.pairing.order (C.groupIndex I) (groups i)))
      (PMF.uniformOfFintype ((i : ι) → C.pairing.Scalar (C.groupIndex I) (groups i))) ≤
      (Fintype.card ι : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  rw [← PMF.pi_uniformOfFintype]
  refine (PMF.dist_pi_le_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [SecurityCounts.coe_fieldErrorUnit]
      have h := lem_modp_draw C.implementation C.generator C.compression C.constants I C.groupExponent
        valid.2.1 shape valid.2.2.1 (groups i) (good i)
      exact h.1.trans (by simpa only [one_div] using h.2)
    _ = _ := by simp

/-- Both native endpoints and both endpoints of each comparison contribute a draw charge. -/
theorem boundedDrawEndpointCharges_le {m : ℕ} {α : Type} [Fintype α]
    (bounded exactLaw : Option (Fin m × Bool) → PMF α) (F K : ℕ) (δ : ℝ)
    (leftBounded leftExact : PMF α)
    (hδ : 0 ≤ δ) (hm : m ≤ K)
    (leftCharge : dist leftBounded leftExact ≤ (F : ℝ) * δ)
    (endpoint : ∀ j, dist (bounded j) (exactLaw j) ≤ (F : ℝ) * δ) :
    dist leftBounded leftExact + dist (bounded none) (exactLaw none) +
      ∑ j : Fin m, (dist (bounded (some (j, true))) (exactLaw (some (j, true))) +
        dist (bounded (some (j, false))) (exactLaw (some (j, false)))) ≤
      ((2 + 2 * K) * F : ℕ) * δ := by
  have hsum : (∑ j : Fin m, (dist (bounded (some (j, true))) (exactLaw (some (j, true))) +
      dist (bounded (some (j, false))) (exactLaw (some (j, false))))) ≤ (m : ℝ) * (2 * F * δ) := by
    calc
      _ ≤ ∑ _ : Fin m, (2 * F * δ : ℝ) := Finset.sum_le_sum fun j _ => by
        nlinarith [endpoint (some (j, true)), endpoint (some (j, false))]
      _ = _ := by simp
  have hm' : (m : ℝ) ≤ K := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hm' (show (0 : ℝ) ≤ 2 * F * δ by positivity)
  push_cast
  nlinarith [endpoint none]

/-- Summing the field charges yields the statistical term used by the selective statement. -/
theorem SecurityCounts.fieldErrorSum_le_fieldCharge (counts : SecurityCounts)
    (C : Configuration) (I : Instance) (valid : C.Valid) (shape : C.ValidInstance I)
    (hlevels : 6 * counts.levels ≤ counts.twoSidedComparisons) :
    counts.fieldErrorSum C.pairing (C.groupIndex I) (C.groupW I) ≤
      (counts.fieldCharge : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  let δ := (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ)
  let F := (counts.fieldOperationBound : ℝ)
  let K := (counts.twoSidedComparisons : ℝ)
  let L := (counts.levels : ℝ)
  have δpos : 0 ≤ δ := NNReal.coe_nonneg _
  have havg := C.groupAverage_inverse_order_le_fieldErrorUnit I valid shape
  have hquad : quadraticLevelCharge C.pairing (C.groupIndex I) ≤ 3 * δ := by
    unfold quadraticLevelCharge
    change _ ≤ δ / 2 at havg
    linarith
  have hrank : widthRankCharge C.pairing (C.groupIndex I) ≤ δ := by
    unfold widthRankCharge
    change _ ≤ δ / 2 at havg
    linarith
  have hL : 6 * L ≤ K := by dsimp [L, K]; exact_mod_cast hlevels
  unfold fieldErrorSum fieldCharge
  push_cast
  change ((2 + 2 * K) * F + 2 * F + 2 * F) * δ +
    2 * L * quadraticLevelCharge C.pairing (C.groupIndex I) +
    K * widthRankCharge C.pairing (C.groupIndex I) ≤ 32 * (1 + K) * (1 + F) * δ
  calc
    _ ≤ ((6 + 2 * K) * F + 2 * K) * δ := by
      have h₁ := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 2 * L by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hrank (show 0 ≤ K by positivity)
      have h₃ := mul_le_mul_of_nonneg_right hL δpos
      linarith only [h₁, h₂, h₃]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ δpos
      nlinarith [show 0 ≤ K by positivity, show 0 ≤ F by positivity,
        show 0 ≤ K * F by positivity]

end Obfuscation.FE1

end
