module

public import Obfuscation.Defs.LFN.Laws
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Outside Lean: `Cslib.Probability.PMF` (`uniformOfFintype`),
`CslibFrontier.Probability.PMF` (`sum_toReal`),
`CslibFrontier.Probability.Product` (`pi_apply`),
`CslibFrontier.Probability.BitString.BinarySymmetricChannel` (`bscNoise_apply_toReal`),
and `CslibFrontier.Foundations.BooleanAnalysis.Bernoulli` (`bernoulliWeight`).
Mathlib supplies `Equiv.sum_comp`, `Fintype.prod_sum`, `Finset.abs_sum_le_sum_abs`
and `Real.add_one_le_exp` through its big-operator and exponential modules.

The signed convolution uses real masses and finite sums. The
one-bit inverse of Bernoulli(η) has signed rate −η/(1−2η). Convolving its tensor
power with the bucket law gives a correction per bucket. The full kernel is
their product. The generic bound uses the bucket's distance from the positive
product channel at rate (1−exp(−2ξ/B))/2.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.SignedNoise

open Cslib
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators

/-- A bucket hit toggles the selected bit. -/
def unitVector {B : ℕ} (i : Fin B) : def_bits B :=
  Function.update 0 i true

/-- The parity sum of independent uniform unit vectors. -/
def unitWalkLaw {B : ℕ} (hB : 0 < B) (hits : ℕ) : PMF (def_bits B) :=
  letI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  (uniformOfFintype (Fin hits → Fin B)).map
    (fun cells => ∑ hit, unitVector (cells hit))

/-- The number of enabled hits is independent of their locations. -/
def bucketNoiseLaw {A B : ℕ} (hB : 0 < B) (counts : PMF (Fin (A + 1))) :
    PMF (def_bits B) :=
  counts.bind (fun j => unitWalkLaw hB j.val)

def realMass {X : Type*} (law : PMF X) (x : X) : ℝ :=
  (law x).toReal

def totalMass {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  ∑ x, f x

def variation {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  ∑ x, |f x|

def convolve {X : Type*} [Fintype X] [AddCommGroup X] (f g : X → ℝ) (z : X) : ℝ :=
  ∑ x, f x * g (z - x)

def tensor {X ι : Type*} [Fintype ι] (f : X → ℝ) (xs : ι → X) : ℝ :=
  ∏ i, f (xs i)

private theorem sum_translate {X : Type*} [Fintype X] [AddCommGroup X]
    (z : X) (f : X → ℝ) : (∑ x, f (x - z)) = ∑ x, f x := by
  simp only [sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-z)) f

private theorem totalMass_convolve {X : Type*} [Fintype X] [AddCommGroup X]
    (f g : X → ℝ) :
    totalMass (convolve f g) = totalMass f * totalMass g := by
  simp only [totalMass, convolve]
  rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, sum_translate x g]

theorem variation_nonneg {X : Type*} [Fintype X] (f : X → ℝ) : 0 ≤ variation f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem variation_realMass {X : Type*} [Fintype X] (p : PMF X) :
    variation (realMass p) = 1 := by
  simp only [variation, realMass, abs_of_nonneg ENNReal.toReal_nonneg]
  exact Probability.PMF.sum_toReal p

private theorem variation_add_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    variation (f + g) ≤ variation f + variation g := by
  unfold variation
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le ..)

theorem variation_sub_triangle {X : Type*} [Fintype X] (f g h : X → ℝ) :
    variation (f - h) ≤ variation (f - g) + variation (g - h) := by
  rw [← sub_add_sub_cancel f g h]
  exact variation_add_le _ _

private theorem variation_convolve_le {X : Type*} [Fintype X] [AddCommGroup X]
    (f g : X → ℝ) :
    variation (convolve f g) ≤ variation f * variation g := by
  unfold variation convolve
  calc
    (∑ z, |∑ x, f x * g (z - x)|) ≤ ∑ z, ∑ x, |f x * g (z - x)| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      simp_rw [abs_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.mul_sum, sum_translate x (fun y => |g y|)]

private theorem convolve_assoc {X : Type*} [Fintype X] [AddCommGroup X]
    (f g h : X → ℝ) : convolve (convolve f g) h = convolve f (convolve g h) := by
  funext z
  calc
    convolve (convolve f g) h z = ∑ x, ∑ y, f y * g (x - y) * h (z - x) := by
      simp only [convolve, Finset.sum_mul]
    _ = ∑ y, ∑ w, f y * g w * h (z - (y + w)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Equiv.sum_comp (Equiv.addLeft y)]
      simp
    _ = _ := by
      simp only [convolve, Finset.mul_sum, sub_sub, mul_assoc]

private theorem convolve_tensor {X ι : Type*} [Fintype X] [AddCommGroup X] [Fintype ι] [DecidableEq ι]
    (f g : X → ℝ) :
    convolve (tensor (ι := ι) f) (tensor g) = tensor (convolve f g) := by
  classical
  funext z
  simp only [tensor, convolve, Pi.sub_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (x : X) => f x * g (z i - x))).symm

private theorem totalMass_tensor {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (f : X → ℝ) :
    totalMass (tensor (ι := ι) f) = totalMass f ^ Fintype.card ι := by
  classical
  simp only [totalMass, tensor, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ]

private theorem variation_tensor {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (f : X → ℝ) :
    variation (tensor (ι := ι) f) = variation f ^ Fintype.card ι := by
  classical
  simp only [variation, tensor, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun _ : ι => fun x => |f x|)]
  simp

private def realCoin (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Bernoulli product weights for a real rate, allowing a signed rate. -/
abbrev signedBern {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
  BitString.bernoulliWeight p x

theorem signedBern_bsc {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval) :
    signedBern (ι := ι) (p : ℝ) = realMass (BitString.bscNoise p) := by
  funext x
  exact (BitString.bscNoise_apply_toReal p x).symm

theorem totalMass_signedBern {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    totalMass (signedBern (ι := ι) p) = 1 := by
  change totalMass (tensor (ι := ι) (realCoin p)) = 1
  rw [totalMass_tensor]
  simp [totalMass, realCoin]

private theorem variation_signedBern {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : p ≤ 0) :
    variation (signedBern (ι := ι) p) = (1 - 2 * p) ^ Fintype.card ι := by
  change variation (tensor (ι := ι) (realCoin p)) = _
  rw [variation_tensor]
  congr 1
  simp only [variation, Fintype.sum_bool, realCoin, Bool.false_eq_true, ↓reduceIte,
    abs_of_nonpos hp, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  ring

private theorem convolve_signedBern {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    convolve (signedBern (ι := ι) p) (signedBern q) =
      signedBern (p + q - 2 * p * q) := by
  change convolve (tensor (realCoin p)) (tensor (realCoin q)) =
    tensor (realCoin (p + q - 2 * p * q))
  rw [convolve_tensor]
  congr 1
  funext bit
  simp only [convolve, Fintype.sum_bool]
  cases bit
  · change p * q + (1 - p) * (1 - q) = 1 - (p + q - 2 * p * q)
    ring
  · change p * (1 - q) + (1 - p) * q = p + q - 2 * p * q
    ring

private theorem convolve_signedBern_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : convolve f (signedBern 0) = f := by
  classical
  have delta (x : ι → Bool) : signedBern 0 x = if x = 0 then 1 else 0 := by
    by_cases heq : x = 0
    · subst x
      simp [BitString.bernoulliWeight, Bool.zero_eq_false]
    · simp only [heq, ↓reduceIte]
      have hx : ∃ i, x i = true := by
        by_contra! hall
        apply heq
        funext i
        cases hv : x i <;> simp_all [Bool.zero_eq_false]
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  funext z
  simp [convolve, delta, sub_eq_zero, mul_ite]

private theorem tensor_realMass {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι] (p : PMF X) :
    tensor (ι := ι) (realMass p) = realMass (Probability.PMF.pi (fun _ : ι => p)) := by
  funext x
  simp [tensor, realMass, Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- The parity probability of a Poisson number of hits of rate ξ/B at one bit. -/
def poissonRate (xi : ℝ) (B : ℕ) : ℝ :=
  (1 - Real.exp (-(2 * xi / (B : ℝ)))) / 2

/-- The kernel estimate from a bucket law close to the Poisson product channel. -/
theorem exists_kernel_of_distance {B K : ℕ} (hB : 0 < B) (bucket : PMF (def_bits B))
    (eta : unitInterval) {xi error : ℝ}
    (hEta : (eta : ℝ) ≤ poissonRate xi B)
    (hSmall : Real.exp (2 * xi) ≤ 2)
    (hDist : variation (realMass bucket - signedBern (poissonRate xi B)) ≤ error)
    (hBudget : 2 * (K : ℝ) * error ≤ 1 / 2) :
    ∃ S : (Fin K → def_bits B) → ℝ,
      (∑ w, S w) = 1 ∧
      (∑ w, |S w|) ≤ Real.exp (1 / 2) ∧
      ∀ y, (Probability.PMF.pi (fun _ : Fin K => bucket) y).toReal =
        ∑ w, S w * (Probability.PMF.pi (fun _ : Fin K => BitString.bscNoise eta) (y + w)).toReal := by
  let p := poissonRate xi B
  let q := -(eta : ℝ) / (1 - 2 * (eta : ℝ))
  let inverse := signedBern (ι := Fin B) q
  let R := convolve (realMass bucket) inverse
  have hEta0 : 0 ≤ (eta : ℝ) := eta.property.1
  have hp : p < 1 / 2 := by
    dsimp [p, poissonRate]
    linarith [Real.exp_pos (-(2 * xi / (B : ℝ)))]
  have hden : 0 < 1 - 2 * (eta : ℝ) := by linarith
  have hq : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hqrate : 1 - 2 * q = (1 - 2 * (eta : ℝ))⁻¹ := by
    dsimp [q]
    field_simp [hden.ne']
    ring
  have hqmul : q * (1 - 2 * (eta : ℝ)) = -(eta : ℝ) :=
    div_mul_cancel₀ _ hden.ne'
  have hpq : p + q - 2 * p * q = (p - (eta : ℝ)) / (1 - 2 * (eta : ℝ)) := by
    apply (eq_div_iff hden.ne').mpr
    calc
      _ = p * (1 - 2 * (eta : ℝ)) + (1 - 2 * p) * (q * (1 - 2 * (eta : ℝ))) := by ring
      _ = _ := by
        rw [hqmul]
        ring
  have hqeta : q + (eta : ℝ) - 2 * q * (eta : ℝ) = 0 := by
    calc
      _ = q * (1 - 2 * (eta : ℝ)) + (eta : ℝ) := by ring
      _ = _ := by rw [hqmul, neg_add_cancel]
  have hinverse : variation inverse ≤ 2 := by
    have hexp : Real.exp (-(2 * xi / (B : ℝ))) ≤ 1 - 2 * (eta : ℝ) := by
      unfold poissonRate at hEta
      linarith
    have hrecip : (1 - 2 * (eta : ℝ))⁻¹ ≤ Real.exp (2 * xi / (B : ℝ)) := by
      calc
        _ ≤ (Real.exp (-(2 * xi / (B : ℝ))))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp
        _ = _ := by rw [← Real.exp_neg, neg_neg]
    change variation (signedBern (ι := Fin B) q) ≤ _
    rw [variation_signedBern hq, hqrate, Fintype.card_fin]
    calc
      _ ≤ (Real.exp (2 * xi / (B : ℝ))) ^ B :=
        pow_le_pow_left₀ (by positivity) hrecip _
      _ = Real.exp (2 * xi) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
        field_simp
      _ ≤ 2 := hSmall
  have hBaseNorm : variation (convolve (signedBern p) inverse) = 1 := by
    let p' : unitInterval :=
      ⟨(p - (eta : ℝ)) / (1 - 2 * (eta : ℝ)),
        div_nonneg (sub_nonneg.mpr hEta) hden.le,
        (div_le_one hden).mpr (by linarith)⟩
    change variation (convolve (signedBern (ι := Fin B) p) (signedBern q)) = 1
    rw [convolve_signedBern, hpq]
    change variation (signedBern (ι := Fin B) (p' : ℝ)) = 1
    rw [signedBern_bsc, variation_realMass]
  have hRdecomp : R =
      convolve (signedBern p) inverse + convolve (realMass bucket - signedBern p) inverse := by
    funext z
    dsimp [R, convolve]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  have herr : 0 ≤ error := (variation_nonneg _).trans hDist
  have hRnorm : variation R ≤ 1 + 2 * error := by
    rw [hRdecomp]
    calc
      _ ≤ variation (convolve (signedBern p) inverse) +
          variation (convolve (realMass bucket - signedBern p) inverse) :=
        variation_add_le _ _
      _ ≤ 1 + error * 2 := by
        rw [hBaseNorm]
        gcongr
        exact (variation_convolve_le ..).trans
          (mul_le_mul hDist hinverse (variation_nonneg _) herr)
      _ = _ := by ring
  have hRmass : totalMass R = 1 := by
    change totalMass (convolve (realMass bucket) (signedBern q)) = 1
    rw [totalMass_convolve, totalMass_signedBern, mul_one]
    exact Probability.PMF.sum_toReal bucket
  have hR : convolve R (realMass (BitString.bscNoise eta)) = realMass bucket := by
    change convolve (convolve (realMass bucket) (signedBern q))
      (realMass (BitString.bscNoise eta)) = _
    rw [← signedBern_bsc, convolve_assoc, convolve_signedBern, hqeta,
      convolve_signedBern_zero_right]
  refine ⟨tensor R, ?_, ?_, ?_⟩
  · change totalMass (tensor (ι := Fin K) R) = 1
    rw [totalMass_tensor, hRmass, one_pow]
  · change variation (tensor (ι := Fin K) R) ≤ _
    rw [variation_tensor, Fintype.card_fin]
    calc
      _ ≤ (1 + 2 * error) ^ K := pow_le_pow_left₀ (variation_nonneg _) hRnorm _
      _ ≤ (Real.exp (2 * error)) ^ K := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith [Real.add_one_le_exp (2 * error)]
      _ = Real.exp (2 * (K : ℝ) * error) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hBudget
  · intro y
    have hvec (w : Fin K → def_bits B) : y - w = y + w := by
      funext i j
      change y i j - w i j = y i j + w i j
      cases y i j <;> cases w i j <;> rfl
    change realMass (Probability.PMF.pi (fun _ : Fin K => bucket)) y =
      ∑ w, tensor R w * realMass (Probability.PMF.pi (fun _ : Fin K => BitString.bscNoise eta))
        (y + w)
    simp_rw [← hvec]
    change realMass (Probability.PMF.pi (fun _ : Fin K => bucket)) y =
      convolve (tensor R) (realMass (Probability.PMF.pi (fun _ : Fin K => BitString.bscNoise eta))) y
    simp only [← tensor_realMass]
    rw [convolve_tensor, hR]

end Obfuscation.SPRG.SignedNoise

end
