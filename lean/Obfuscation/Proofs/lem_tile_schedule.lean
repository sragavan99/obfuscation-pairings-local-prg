module

public import Obfuscation.Statements.lem_tile_schedule
public import Obfuscation.Lib.Bilinear.Floors
public import Mathlib.Algebra.Ring.GeomSum

/-!
Outside Lean: Mathlib.Algebra.Ring.GeomSum (`geom_sum_mul`),
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_mul`, `Real.mul_rpow`,
`Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`), and
Mathlib.Algebra.Order.Floor.Semiring (`Nat.floor_le`, `Nat.le_floor`).

Proof of `lem_tile_schedule`, the five arithmetic properties of the warm-up schedule.
-/

@[expose] public section

namespace Obfuscation

open Bilinear
open scoped BigOperators

private theorem tileBeta_antitone {k : ℕ} {α : ℝ} (hα : 0 < α) :
    Antitone (@tileBeta k α) := by
  intro u v huv
  unfold tileBeta
  exact div_le_div_of_nonneg_left hα.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) huv) (by norm_num))

private theorem tileBeta_step {k : ℕ} (α : ℝ) (ν : Step k) :
    tileBeta α ν.next = tileBeta α ν.round / 512 := by
  simp only [tileBeta, Step.next, Step.round, pow_succ, div_div]
  ring

private theorem tileBeta_sum {k : ℕ} {α : ℝ} (hα : 0 < α) :
    (∑ ν : Fin k, tileBeta α ν) < α / 4 := by
  have hterm (i : ℕ) : α / (16 * (512 : ℝ) ^ i) =
      (α / 16) * (1 / 512 : ℝ) ^ i := by
    rw [div_pow, one_pow, div_mul_div_comm, mul_one]
  simp only [tileBeta, hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hgeom := geom_sum_mul (1 / 512 : ℝ) k
  have hsum : (∑ i ∈ Finset.range k, (1 / 512 : ℝ) ^ i) < 4 := by
    have hpos : 0 < (1 / 512 : ℝ) ^ k := by positivity
    linarith [hgeom, hpos]
  calc
    _ < (α / 16) * 4 := mul_lt_mul_of_pos_left hsum (by positivity)
    _ = α / 4 := by ring

private theorem tileRho_le {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) (ν : Fin k) :
    tileRho hk α ν ≤ tileBeta α ν / 1024 := by
  have hfinal : ν ≤ lastRound hk := by
    change ν.val ≤ k - 1
    have := ν.isLt
    omega
  have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ (k - 1 - ν.val) := one_le_pow₀ (by norm_num)
  unfold tileRho
  calc
    _ ≤ tileBeta α (lastRound hk) / 1024 :=
      div_le_div_of_nonneg_left (by unfold tileBeta; positivity) (by norm_num)
        (by linarith [hpow])
    _ ≤ _ := div_le_div_of_nonneg_right (tileBeta_antitone hα hfinal) (by norm_num)

private theorem tileRho_eq {k : ℕ} {α : ℝ} (hk : 0 < k) (ν : Fin k) :
    tileRho hk α ν = tileRho hk α (firstRound hk) * (4 : ℝ) ^ ν.val := by
  have hsplit : k - 1 = k - 1 - ν.val + ν.val := by
    have := ν.isLt
    omega
  simp only [tileRho, firstRound, Nat.sub_zero]
  rw [show (4 : ℝ) ^ (k - 1) = (4 : ℝ) ^ (k - 1 - ν.val) * 4 ^ ν.val by
    conv_lhs => rw [hsplit, pow_add]]
  field_simp

private theorem tileRho_prefix {k : ℕ} {α : ℝ} (hk : 0 < k) (ν : Fin k) :
    tileRhoBefore hk α ν = (tileRho hk α ν - tileRho hk α (firstRound hk)) / 3 := by
  let prefixRounds := Finset.univ.filter (fun u : Fin k => u < ν)
  have himage : prefixRounds.image Fin.val = Finset.range ν.val := by
    ext i
    simp only [prefixRounds, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.lt_def]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hi
      exact ⟨⟨i, hi.trans ν.isLt⟩, hi, rfl⟩
  have hsum := Finset.sum_image (s := prefixRounds) (f := fun i : ℕ => (4 : ℝ) ^ i)
    (g := Fin.val) (fun _ _ _ _ h => Fin.ext h)
  rw [himage] at hsum
  have hgeom := geom_sum_mul (4 : ℝ) ν.val
  norm_num at hgeom
  change ∑ u ∈ prefixRounds, tileRho hk α u = _
  rw [Finset.sum_congr rfl (fun u _ => tileRho_eq hk u), ← Finset.mul_sum, ← hsum,
    tileRho_eq hk ν]
  have hscaled := congrArg (fun x : ℝ => tileRho hk α (firstRound hk) * x) hgeom
  nlinarith only [hscaled]

private theorem tileSaving_eq {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    (tileSchedule hk hα).gamma = tileSaving k α := by
  simp only [tileSchedule, tileRho, tileBeta, firstRound, lastRound,
    Nat.sub_zero, tileSaving, div_div]
  congr 1
  calc
    _ = (2 : ℝ) ^ (4 : ℕ) * (2 ^ (9 : ℕ)) ^ (k - 1) *
        (2 ^ (10 : ℕ) * (2 ^ (2 : ℕ)) ^ (k - 1)) * 2 ^ (1 : ℕ) := by norm_num
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

private theorem tileNextWidth {k M : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hM : 0 < M) (ν : Step k) :
    ((tileSchedule hk hα).B M ν.next : ℝ) ≤
      2 * ((tileSchedule hk hα).B M ν.round : ℝ) ^ (1 / 128 : ℝ) := by
  let s := tileSchedule hk hα
  let B : ℝ := s.B M ν.round
  have hBase : (0 : ℝ) ≤ M := by positivity
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ (s.B M ν.round : ℝ)
    exact_mod_cast (s.B_pos M ν.round)
  have hbeta : s.beta ν.next = s.beta ν.round / 512 := tileBeta_step α ν
  have hpower : (M : ℝ) ^ s.beta ν.next = ((M : ℝ) ^ s.beta ν.round) ^ (1 / 512 : ℝ) := by
    rw [hbeta, ← Real.rpow_mul hBase]
    congr 1
    ring
  have hfloor : (M : ℝ) ^ s.beta ν.round ≤ 2 * B := by
    have h := (s.B_bounds hM ν.round).1
    change _ < B at h
    linarith
  have htwo : (2 : ℝ) ^ (1 / 512 : ℝ) ≤ 2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (1 / 512 : ℝ) ≤ 1 by norm_num))
  calc
    _ ≤ (M : ℝ) ^ s.beta ν.next := (s.B_bounds hM ν.next).2
    _ = _ := hpower
    _ ≤ (2 * B) ^ (1 / 512 : ℝ) := Real.rpow_le_rpow (by positivity) hfloor (by norm_num)
    _ = (2 : ℝ) ^ (1 / 512 : ℝ) * B ^ (1 / 512 : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ _ := mul_le_mul htwo
      (Real.rpow_le_rpow_of_exponent_le hB (by norm_num)) (by positivity) (by norm_num)

private theorem tileDigitInv {k M : ℕ} {α x : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hM : 0 < M) (ν : Step k) (hx : (1 / 1024 : ℝ) ≤ x) :
    ((tileSchedule hk hα).B M ν.round : ℝ) ^ (-x) ≤
      1 / ((tileSchedule hk hα).r M ν : ℝ) := by
  let s := tileSchedule hk hα
  let B : ℝ := s.B M ν.round
  let r : ℝ := s.r M ν
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ (s.B M ν.round : ℝ)
    exact_mod_cast (s.B_pos M ν.round)
  have hr : 0 < r := by
    change (0 : ℝ) < (s.r M ν : ℝ)
    exact_mod_cast s.r_pos M ν
  have hlog : 0 ≤ Real.logb 2 M :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  have hrho : s.rho ν ≤ s.beta ν.round / 1024 := tileRho_le hk hα ν.round
  have hfloor : 1024 * ⌊s.rho ν * Real.logb 2 M⌋₊ ≤ ⌊s.beta ν.round * Real.logb 2 M⌋₊ := by
    apply Nat.le_floor
    push_cast
    have h := Nat.floor_le (mul_nonneg (s.rho_nonneg ν) hlog)
    have hscaled := mul_le_mul_of_nonneg_right hrho hlog
    linarith
  have hpow : r ^ (1024 : ℕ) ≤ B := by
    dsimp [r, B, Schedule.r, Schedule.B]
    push_cast
    rw [← pow_mul, mul_comm _ (1024 : ℕ)]
    exact pow_le_pow_right₀ (by norm_num) hfloor
  have hroot : r ≤ B ^ (1 / 1024 : ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ r ^ (1024 : ℕ) by positivity) hpow
      (by norm_num : (0 : ℝ) ≤ 1 / 1024)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le] at h
    norm_num at h
    exact h
  calc
    _ ≤ B ^ (-(1 / 1024) : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    _ = (B ^ (1 / 1024 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ hr hroot

theorem lem_tile_schedule : Statements.lem_tile_schedule := by
  intro k M m α hk hα hM _ hα₁ _
  let s := tileSchedule hk hα
  have hsum : (∑ ν : Fin k, s.beta ν) < α / 4 := tileBeta_sum hα
  have hprefix (ν : Fin k) : s.betaBefore ν < α / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun u _ _ => s.beta_nonneg u)).trans_lt hsum
  have hβ₁ (ν : Fin k) : s.beta ν ≤ 1 := by
    have hν : firstRound hk ≤ ν := Nat.zero_le _
    have h := tileBeta_antitone hα hν
    change s.beta ν ≤ α / (16 * (512 : ℝ) ^ (0 : ℕ)) at h
    norm_num at h
    linarith
  have hA : s.Admissible := by
    refine ⟨fun ν _ => hβ₁ ν, fun ν => ⟨tileBeta_antitone hα (Nat.le_succ _), ?_⟩⟩
    have h : s.rho ν ≤ s.beta ν.round / 1024 := tileRho_le hk hα ν.round
    linarith [hβ₁ ν.round]
  refine ⟨⟨hsum, fun ν => ?_, ?_⟩, ⟨hA, fun ν => ⟨s.B_dvd_of_admissible M hM hA ν,
    tileNextWidth hk hα hM ν⟩⟩, tileRho_prefix hk, ⟨tileRho_le hk hα, fun ν => ⟨
      tileDigitInv hk hα hM ν (by norm_num), tileDigitInv hk hα hM ν (by norm_num)⟩⟩,
      tileSaving_eq hk hα⟩
  · exact (s.pi_le hM ν).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hM) (hprefix ν).le)
  · linarith [hprefix (lastRound hk)]

end Obfuscation

end
