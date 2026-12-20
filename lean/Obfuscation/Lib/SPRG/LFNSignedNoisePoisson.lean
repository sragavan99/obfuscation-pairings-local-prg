module

public import Obfuscation.Lib.SPRG.LFNSignedNoise
public import CslibFrontier.Foundations.Algebra.Group.AddChar
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.Finset.ExpectPi
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.ToReal
public import CslibFrontier.Probability.PMF.Variance
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
Outside Lean: `CslibFrontier.Foundations.BooleanAnalysis.Fourier`
(`BitString.chiChar`, `chi_update_of_mem`, `chi_update_of_notMem`,
`chi_eq_prod_univ`, `fourierCoeff_injective`),
`CslibFrontier.Foundations.Algebra.Group.AddChar` (`AddChar.map_sum_eq_prod`),
`CslibFrontier.Foundations.Data.Finset.ExpectPi` (`Fintype.prod_expect`),
and `CslibFrontier.Probability.PMF` with its `Expect`, `Variance` and `ToReal`
modules (`sum_map_mul`, `expect_uniformOfFintype`, `toReal_apply_le_one`,
`sum_toReal`). `Mathlib.Probability.Distributions.Poisson.Basic`
(`hasSum_one_poissonMeasure`), `Mathlib.Analysis.Normed.Algebra.Exponential`
(`NormedSpace.exp_eq_tsum_div`), and Mathlib's infinite-sum modules
(`Summable.tsum_finsetSum`, `Summable.sum_add_tsum_nat_add`) give the series identities.

The uniform unit-vector walk has one-hit Walsh
coefficient 1−2|S|/B, and the coefficient of j independent hits is its j-th
power. The resulting Poisson mixture is exactly a product of independent
Bernoulli masks. The truncation and rounding estimates compare the enabled
count distribution with this Poisson mixture in real variation norm.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.SignedNoise

open Cslib
open Cslib.Probability.PMF (expect sum_map_mul uniformOfFintype)
open scoped BigOperators

def poissonWeight (xi : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-xi) * xi ^ j / (j.factorial : ℝ)

private theorem poissonWeight_nonneg {xi : ℝ} (hxi : 0 ≤ xi) (j : ℕ) :
    0 ≤ poissonWeight xi j := by
  unfold poissonWeight
  positivity

private theorem poissonWeight_hasSum {xi : ℝ} (hxi : 0 ≤ xi) :
    HasSum (poissonWeight xi) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨xi, hxi⟩

private def walsh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  ∑ x, f x * BitString.chi ℝ S x

private theorem chi_unitVector {B : ℕ} (S : Finset (Fin B)) (i : Fin B) :
    BitString.chi ℝ S (unitVector i) = if i ∈ S then -1 else 1 := by
  by_cases hi : i ∈ S
  · rw [unitVector, BitString.chi_update_of_mem hi]
    simp [hi]
  · rw [unitVector, BitString.chi_update_of_notMem hi]
    simp [hi]

private theorem expect_chi_unitVector {B : ℕ} (hB : 0 < B) (S : Finset (Fin B)) :
    (𝔼 i, BitString.chi ℝ S (unitVector i)) = 1 - 2 * (S.card : ℝ) / (B : ℝ) := by
  simp only [chi_unitVector, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hsum : (∑ i : Fin B, if i ∈ S then (-1 : ℝ) else 1) = (B : ℝ) - 2 * S.card := by
    calc
      _ = ∑ i : Fin B, (1 - 2 * (if i ∈ S then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> norm_num
      _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]
  rw [hsum, sub_div, div_self (by exact_mod_cast hB.ne')]

private theorem walsh_unitWalkLaw {B : ℕ} (hB : 0 < B) (j : ℕ) (S : Finset (Fin B)) :
    walsh (realMass (unitWalkLaw hB j)) S = (1 - 2 * (S.card : ℝ) / B) ^ j := by
  let : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let word : (Fin j → Fin B) → def_bits B := fun cells => ∑ hit, unitVector (cells hit)
  change (∑ x, ((uniformOfFintype (Fin j → Fin B)).map word x).toReal * BitString.chi ℝ S x) = _
  rw [sum_map_mul]
  change expect (uniformOfFintype (Fin j → Fin B)) (fun cells => BitString.chi ℝ S (word cells)) = _
  rw [Probability.PMF.expect_uniformOfFintype]
  have hchi (cells : Fin j → Fin B) :
      BitString.chi ℝ S (word cells) = ∏ i, BitString.chi ℝ S (unitVector (cells i)) :=
    Cslib.ForMathlib.AddChar.map_sum_eq_prod (BitString.chiChar ℝ S) Finset.univ _
  simp_rw [hchi]
  rw [← Fintype.prod_expect (fun _ : Fin j => fun i => BitString.chi ℝ S (unitVector i))]
  simp [expect_chi_unitVector hB]

private theorem walsh_signedBern {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (S : Finset ι) : walsh (signedBern p) S = (1 - 2 * p) ^ S.card := by
  unfold walsh
  simp only [signedBern, BitString.bernoulliWeight, BitString.chi_eq_prod_univ,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    (if b then p else 1 - p) * (if i ∈ S then (-1 : ℝ) ^ b.toNat else 1))]
  have hterm (i : ι) :
      (∑ b : Bool, (if b then p else 1 - p) * (if i ∈ S then (-1 : ℝ) ^ b.toNat else 1)) =
        if i ∈ S then 1 - 2 * p else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ S
    · simp [h]
      ring
    · simp [h]
  simp_rw [hterm]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private def poissonWalk {B : ℕ} (hB : 0 < B) (xi : ℝ) (x : def_bits B) : ℝ :=
  ∑' j : ℕ, poissonWeight xi j * realMass (unitWalkLaw hB j) x

private theorem summable_poissonWalk {B : ℕ} (hB : 0 < B) {xi : ℝ} (hxi : 0 ≤ xi)
    (x : def_bits B) :
    Summable (fun j => poissonWeight xi j * realMass (unitWalkLaw hB j) x) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (poissonWeight_nonneg hxi j) ?_)
    (fun j => mul_le_of_le_one_right (poissonWeight_nonneg hxi j) ?_)
    (poissonWeight_hasSum hxi).summable
  · exact ENNReal.toReal_nonneg
  · exact Probability.PMF.toReal_apply_le_one _ _

private theorem walsh_poissonWalk {B : ℕ} (hB : 0 < B) {xi : ℝ} (hxi : 0 ≤ xi)
    (S : Finset (Fin B)) :
    walsh (poissonWalk hB xi) S =
      Real.exp (-(2 * xi * (S.card : ℝ) / (B : ℝ))) := by
  unfold walsh poissonWalk
  have hs (x : def_bits B) :
      Summable (fun j => (poissonWeight xi j * realMass (unitWalkLaw hB j) x) *
        BitString.chi ℝ S x) :=
    (summable_poissonWalk hB hxi x).mul_right _
  calc
    _ = ∑ x : def_bits B, (∑' j : ℕ,
        (poissonWeight xi j * realMass (unitWalkLaw hB j) x) * BitString.chi ℝ S x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact ((summable_poissonWalk hB hxi x).tsum_mul_right _).symm
    _ = ∑' j : ℕ, poissonWeight xi j * (1 - 2 * (S.card : ℝ) / B) ^ j := by
      rw [← Summable.tsum_finsetSum (fun x _ => hs x)]
      apply tsum_congr
      intro j
      simp only [mul_assoc, ← Finset.mul_sum]
      change poissonWeight xi j * walsh (realMass (unitWalkLaw hB j)) S = _
      rw [walsh_unitWalkLaw]
    _ = _ := by
      let t : ℝ := 1 - 2 * (S.card : ℝ) / B
      change (∑' j : ℕ, poissonWeight xi j * t ^ j) = _
      have ht (j : ℕ) : poissonWeight xi j * t ^ j =
          Real.exp (-xi) * ((xi * t) ^ j / (j.factorial : ℝ)) := by
        rw [poissonWeight, mul_pow]
        ring
      simp_rw [ht]
      rw [(Real.summable_pow_div_factorial (xi * t)).tsum_mul_left]
      rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (xi * t), ← Real.exp_eq_exp_ℝ,
        ← Real.exp_add]
      congr 1
      dsimp [t]
      ring

private theorem poissonWalk_eq_signedBern {B : ℕ} (hB : 0 < B) {xi : ℝ} (hxi : 0 ≤ xi) :
    poissonWalk hB xi = signedBern (poissonRate xi B) := by
  apply BitString.fourierCoeff_injective
  funext S
  have h :
      walsh (poissonWalk hB xi) S = walsh (signedBern (poissonRate xi B)) S := by
    rw [walsh_poissonWalk hB hxi, walsh_signedBern]
    have hr : 1 - 2 * poissonRate xi B = Real.exp (-(2 * xi / (B : ℝ))) := by
      unfold poissonRate
      ring
    rw [hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  simp only [BitString.fourierCoeff_eq_sum]
  exact congrArg (fun x : ℝ => x / 2 ^ Fintype.card (Fin B)) h

/-- Mass of the first k outcomes, with the count carrier indexed from zero. -/
def initialMass {A : ℕ} (f : Fin (A + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin (A + 1) => j.val < k), f i

private theorem initialMass_zero {A : ℕ} (f : Fin (A + 1) → ℝ) :
    initialMass f 0 = 0 := by simp [initialMass]

private theorem initialMass_full {A : ℕ} (f : Fin (A + 1) → ℝ) :
    initialMass f (A + 1) = ∑ i, f i := by
  unfold initialMass
  rw [Finset.filter_true_of_mem (fun j _ => j.isLt)]

private theorem initialMass_succ {A : ℕ} (f : Fin (A + 1) → ℝ) (j : Fin (A + 1)) :
    initialMass f (j.val + 1) = initialMass f j.val + f j := by
  have heq : Finset.univ.filter (fun i : Fin (A + 1) => i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin (A + 1) => i.val < j.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  unfold initialMass
  rw [heq, Finset.sum_insert]
  · ac_rfl
  · simp

def truncatedMass (A : ℕ) (xi : ℝ) : ℝ :=
  ∑ j : Fin (A + 1), poissonWeight xi j.val

def truncatedPoissonWeight {A : ℕ} (xi : ℝ) (j : Fin (A + 1)) : ℝ :=
  poissonWeight xi j.val / truncatedMass A xi

private theorem truncatedMass_pos (A : ℕ) {xi : ℝ} (hxi : 0 ≤ xi) :
    0 < truncatedMass A xi := by
  have hfirst : 0 < poissonWeight xi 0 := by simp [poissonWeight, Real.exp_pos]
  exact hfirst.trans_le
    (Finset.single_le_sum (fun (j : Fin (A + 1)) _ => poissonWeight_nonneg hxi j.val)
      (Finset.mem_univ (0 : Fin (A + 1))))

private theorem truncatedMass_le_one (A : ℕ) {xi : ℝ} (hxi : 0 ≤ xi) :
    truncatedMass A xi ≤ 1 := by
  rw [truncatedMass, Fin.sum_univ_eq_sum_range, ← (poissonWeight_hasSum hxi).tsum_eq]
  exact (poissonWeight_hasSum hxi).summable.sum_le_tsum _ (fun j _ => poissonWeight_nonneg hxi j)

private theorem truncatedPoissonWeight_nonneg {A : ℕ} {xi : ℝ} (hxi : 0 ≤ xi)
    (j : Fin (A + 1)) : 0 ≤ truncatedPoissonWeight xi j :=
  div_nonneg (poissonWeight_nonneg hxi _) (truncatedMass_pos A hxi).le

private theorem totalMass_truncatedPoissonWeight (A : ℕ) {xi : ℝ} (hxi : 0 ≤ xi) :
    totalMass (truncatedPoissonWeight (A := A) xi) = 1 := by
  simp only [totalMass, truncatedPoissonWeight, ← Finset.sum_div]
  exact div_self (truncatedMass_pos A hxi).ne'

/-- Every cumulative hit-count probability is rounded down by at most one tape cell. -/
def RoundedCount {A : ℕ} (xi : ℝ) (tapeSize : ℕ) (counts : PMF (Fin (A + 1))) : Prop :=
  ∀ k : ℕ, k ≤ A + 1 →
    let residual := initialMass (truncatedPoissonWeight (A := A) xi) k -
      initialMass (realMass counts) k
    0 ≤ residual ∧ residual ≤ ((2 : ℝ) ^ tapeSize)⁻¹

theorem roundedCount_of_floor {A u : ℕ} {xi : ℝ} (hxi : 0 ≤ xi) (counts : PMF (Fin (A + 1)))
    (hfloor : ∀ k ≤ A + 1,
      initialMass (realMass counts) k =
        (Nat.floor ((2 : ℝ) ^ u * initialMass (truncatedPoissonWeight (A := A) xi) k) : ℝ) /
          (2 : ℝ) ^ u) :
    RoundedCount xi u counts := by
  intro k hk
  let f := initialMass (truncatedPoissonWeight (A := A) xi) k
  let d := (2 : ℝ) ^ u
  have hd : 0 < d := by dsimp [d]; positivity
  have hf : 0 ≤ f := Finset.sum_nonneg (fun j _ => truncatedPoissonWeight_nonneg hxi j)
  have hlow : (Nat.floor (d * f) : ℝ) ≤ d * f := Nat.floor_le (mul_nonneg hd.le hf)
  have hhigh : d * f < (Nat.floor (d * f) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hfloor k hk]
  change 0 ≤ f - (Nat.floor (d * f) : ℝ) / d ∧
    f - (Nat.floor (d * f) : ℝ) / d ≤ d⁻¹
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hd).mpr (mul_comm d f ▸ hlow))
  · rw [sub_le_iff_le_add, ← one_div, ← add_div]
    exact (le_div_iff₀ hd).mpr (by linarith [hhigh, mul_comm d f])

private theorem countWeight_variation_le {A u : ℕ} {xi : ℝ} (hxi : 0 ≤ xi)
    (counts : PMF (Fin (A + 1))) (rounded : RoundedCount xi u counts) :
    variation (realMass counts - truncatedPoissonWeight xi) ≤
      2 * (A : ℝ) * ((2 : ℝ) ^ u)⁻¹ := by
  let err := fun k => initialMass (truncatedPoissonWeight (A := A) xi) k -
    initialMass (realMass counts) k
  have errzero : err 0 = 0 := by simp [err, initialMass_zero]
  have errfull : err (A + 1) = 0 := by
    dsimp [err]
    rw [initialMass_full, initialMass_full]
    change totalMass (truncatedPoissonWeight xi : Fin (A + 1) → ℝ) -
      totalMass (realMass counts) = 0
    rw [totalMass_truncatedPoissonWeight _ hxi]
    change (1 : ℝ) - (∑ i, (counts i).toReal) = 0
    rw [Probability.PMF.sum_toReal, sub_self]
  have hfirst : (∑ j : Fin (A + 1), err j.val) = ∑ j : Fin A, err (j.val + 1) := by
    rw [Fin.sum_univ_succ]
    simp [errzero]
  have hlast : (∑ j : Fin (A + 1), err (j.val + 1)) = ∑ j : Fin A, err (j.val + 1) := by
    rw [Fin.sum_univ_castSucc]
    simp [errfull]
  have herr (j : Fin (A + 1)) :
      realMass counts j - truncatedPoissonWeight xi j = err j.val - err (j.val + 1) := by
    simp only [err, initialMass_succ]
    ring
  have hlocal (j : Fin A) : err (j.val + 1) ≤ ((2 : ℝ) ^ u)⁻¹ :=
    (rounded _ (by omega)).2
  unfold variation
  simp only [Pi.sub_apply]
  simp_rw [herr]
  calc
    _ ≤ ∑ j : Fin (A + 1), (err j.val + err (j.val + 1)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h0 : 0 ≤ err j.val := (rounded _ j.isLt.le).1
      have h1 : 0 ≤ err (j.val + 1) := (rounded _ j.isLt).1
      rw [abs_le]
      constructor <;> linarith
    _ = 2 * (∑ j : Fin A, err (j.val + 1)) := by
      rw [Finset.sum_add_distrib, hfirst, hlast]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      calc
        _ ≤ ∑ _ : Fin A, ((2 : ℝ) ^ u)⁻¹ := Finset.sum_le_sum (fun j _ => hlocal j)
        _ = _ := by simp

private def mixedWalk {A B : ℕ} (hB : 0 < B) (weights : Fin (A + 1) → ℝ)
    (x : def_bits B) : ℝ :=
  ∑ j, weights j * realMass (unitWalkLaw hB j.val) x

private theorem totalMass_mixedWalk {A B : ℕ} (hB : 0 < B) (weights : Fin (A + 1) → ℝ) :
    totalMass (mixedWalk hB weights) = totalMass weights := by
  simp only [totalMass, mixedWalk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  simp [realMass, Probability.PMF.sum_toReal]

private theorem mixedWalk_realMass {A B : ℕ} (hB : 0 < B) (counts : PMF (Fin (A + 1))) :
    mixedWalk hB (realMass counts) = realMass (bucketNoiseLaw hB counts) := by
  funext x
  rw [realMass, bucketNoiseLaw, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [mixedWalk, realMass, ENNReal.toReal_mul]
  · intro j _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem variation_mixedWalk_le {A B : ℕ} (hB : 0 < B) (weights : Fin (A + 1) → ℝ) :
    variation (mixedWalk hB weights) ≤ variation weights := by
  simp only [variation, mixedWalk]
  calc
    _ ≤ ∑ x : def_bits B, ∑ j : Fin (A + 1), |weights j| * realMass (unitWalkLaw hB j.val) x := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa [abs_mul, realMass, abs_of_nonneg ENNReal.toReal_nonneg] using
        Finset.abs_sum_le_sum_abs (fun j : Fin (A + 1) =>
          weights j * realMass (unitWalkLaw hB j.val) x) Finset.univ
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      simp [realMass, Probability.PMF.sum_toReal]

private theorem mixedWalk_sub {A B : ℕ} (hB : 0 < B) (f g : Fin (A + 1) → ℝ) :
    mixedWalk hB f - mixedWalk hB g = mixedWalk hB (f - g) := by
  funext x
  simp [mixedWalk, sub_mul, Finset.sum_sub_distrib]

private theorem poissonTail_le (A : ℕ) {xi : ℝ} (hxi : 0 ≤ xi) (hxihalf : xi ≤ 1 / 2) :
    1 - truncatedMass A xi ≤ 2 * xi ^ (A + 1) := by
  have hp := (poissonWeight_hasSum hxi).summable
  have htail : 1 - truncatedMass A xi = ∑' j : ℕ, poissonWeight xi (j + (A + 1)) := by
    have h := hp.sum_add_tsum_nat_add (A + 1)
    rw [(poissonWeight_hasSum hxi).tsum_eq, ← Fin.sum_univ_eq_sum_range] at h
    change truncatedMass A xi + _ = 1 at h
    linarith
  have hUpper (j : ℕ) : poissonWeight xi j ≤ xi ^ j := by
    unfold poissonWeight
    have hc : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have he : Real.exp (-xi) ≤ 1 := (Real.exp_le_one_iff).mpr (by linarith)
    calc
      _ ≤ (Real.exp (-xi) * xi ^ j) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hc
      _ ≤ _ := by simp only [div_one]; exact mul_le_of_le_one_left (by positivity) he
  have hxilt : xi < 1 := by linarith
  have hgeometric : Summable (fun j : ℕ => xi ^ (j + (A + 1))) := by
    simpa only [pow_add] using (summable_geometric_of_lt_one hxi hxilt).mul_right (xi ^ (A + 1))
  have hpos : ∀ j : ℕ, 0 ≤ poissonWeight xi (j + (A + 1)) := fun j =>
    poissonWeight_nonneg hxi _
  have hTailSum := Summable.of_nonneg_of_le hpos (fun j => hUpper _) hgeometric
  rw [htail]
  calc
    _ ≤ ∑' j : ℕ, xi ^ (j + (A + 1)) := hTailSum.tsum_le_tsum (fun j => hUpper _) hgeometric
    _ = (1 - xi)⁻¹ * xi ^ (A + 1) := by
      simp_rw [pow_add]
      rw [(summable_geometric_of_lt_one hxi hxilt).tsum_mul_right, tsum_geometric_of_lt_one hxi hxilt]
    _ ≤ _ := by
      gcongr
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - xi)]
      linarith

private theorem variation_truncatedWalk_le {A B : ℕ} (hB : 0 < B)
    {xi : ℝ} (hxi : 0 ≤ xi) (hxihalf : xi ≤ 1 / 2) :
    variation (mixedWalk (A := A) hB (truncatedPoissonWeight xi) - poissonWalk hB xi) ≤
      4 * xi ^ (A + 1) := by
  let truncated := mixedWalk (A := A) hB (truncatedPoissonWeight xi)
  let raw := mixedWalk hB (fun j : Fin (A + 1) => poissonWeight xi j.val)
  have htrunc : totalMass truncated = 1 := by
    rw [show truncated = mixedWalk (A := A) hB (truncatedPoissonWeight xi) from rfl,
      totalMass_mixedWalk, totalMass_truncatedPoissonWeight _ hxi]
  have hraw : totalMass raw = truncatedMass A xi := totalMass_mixedWalk _ _
  have hfull : totalMass (poissonWalk hB xi) = 1 := by
    rw [poissonWalk_eq_signedBern hB hxi, totalMass_signedBern]
  have hraw_trunc (x : def_bits B) : raw x ≤ truncated x := by
    dsimp [raw, truncated, mixedWalk]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [truncatedPoissonWeight]
    exact (le_div_iff₀ (truncatedMass_pos A hxi)).mpr
      (mul_le_of_le_one_right (poissonWeight_nonneg hxi _) (truncatedMass_le_one A hxi))
  have hraw_full (x : def_bits B) : raw x ≤ poissonWalk hB xi x := by
    simp only [raw, mixedWalk, poissonWalk]
    rw [Fin.sum_univ_eq_sum_range (fun j => poissonWeight xi j * realMass (unitWalkLaw hB j) x)]
    exact (summable_poissonWalk hB hxi x).sum_le_tsum _ (fun j _ =>
      mul_nonneg (poissonWeight_nonneg hxi _) ENNReal.toReal_nonneg)
  have hleft : variation (truncated - raw) = 1 - truncatedMass A xi := by
    simp only [variation, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hraw_trunc _))]
    rw [Finset.sum_sub_distrib]
    change totalMass truncated - totalMass raw = _
    rw [htrunc, hraw]
  have hright : variation (raw - poissonWalk hB xi) = 1 - truncatedMass A xi := by
    simp only [variation, Pi.sub_apply, abs_of_nonpos (sub_nonpos.mpr (hraw_full _)), neg_sub]
    rw [Finset.sum_sub_distrib]
    change totalMass (poissonWalk hB xi) - totalMass raw = _
    rw [hfull, hraw]
  calc
    _ ≤ variation (truncated - raw) + variation (raw - poissonWalk hB xi) :=
      variation_sub_triangle ..
    _ ≤ _ := by
      rw [hleft, hright]
      linarith [poissonTail_le A hxi hxihalf]

/-- Exact CDF rounding and Poisson truncation give the bucket variation estimate. -/
theorem variation_bucket_le {A B u : ℕ} (hB : 0 < B) {xi : ℝ} (hxi : 0 ≤ xi)
    (hxihalf : xi ≤ 1 / 2) (counts : PMF (Fin (A + 1))) (rounded : RoundedCount xi u counts) :
    variation (realMass (bucketNoiseLaw hB counts) - signedBern (poissonRate xi B)) ≤
      4 * xi ^ (A + 1) + 2 * (A : ℝ) * ((2 : ℝ) ^ u)⁻¹ := by
  rw [← mixedWalk_realMass, ← poissonWalk_eq_signedBern hB hxi]
  calc
    _ ≤ variation (mixedWalk hB (realMass counts) - mixedWalk hB (truncatedPoissonWeight xi)) +
        variation (mixedWalk (A := A) hB (truncatedPoissonWeight xi) - poissonWalk hB xi) :=
      variation_sub_triangle ..
    _ ≤ _ := by
      rw [mixedWalk_sub]
      linarith [variation_truncatedWalk_le (A := A) hB hxi hxihalf,
        (variation_mixedWalk_le hB _).trans (countWeight_variation_le hxi counts rounded)]

end Obfuscation.SPRG.SignedNoise

end
