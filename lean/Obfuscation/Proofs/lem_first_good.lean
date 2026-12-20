module

public import Obfuscation.Statements.lem_first_good
import Obfuscation.Lib.Trees.ProductExpect
import Mathlib.Order.Interval.Finset.Fin

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Variance` (`expect_const`, `expect_add`,
`expect_sub`, `expect_mul_const`, `expect_sum`), and Mathlib's `Fin.sum_univ_succ`,
`Fin.prod_univ_succ`, `Fin.card_Iio`, `Fintype.prod_ite_mem`, `Finset.prod_le_prod₀`,
`Finset.abs_sum_le_sum_abs`, and `Function.update_self` and `Function.update_of_ne`.

This file proves `lem:first-good`, including the application to the signed
gap of the structured-seed generator.
-/

@[expose] public section

namespace Obfuscation

open Cslib.Probability.PMF
open Trees
open SPRG (expect_const_mul)
open scoped NNReal

private theorem firstGood_partition {h : ℕ} (g : Fin h → unitInterval) :
    (∑ v, firstGoodWeight g v) + noGoodWeight g = 1 := by
  induction h with
  | zero => simp [noGoodWeight]
  | succ h ih =>
    let tail : Fin h → unitInterval := fun v => g v.succ
    have hzero : firstGoodWeight g 0 = (g 0 : ℝ) := by simp [firstGoodWeight]
    have hsucc (v : Fin h) : firstGoodWeight g v.succ =
        (1 - (g 0 : ℝ)) * firstGoodWeight tail v := by
      simp only [firstGoodWeight, Finset.prod_filter]
      rw [Fin.prod_univ_succ]
      have hlt : (0 : Fin (h + 1)) < v.succ := Nat.zero_lt_succ v.val
      simp only [hlt, ↓reduceIte, Fin.succ_lt_succ_iff, tail]
      ring
    rw [Fin.sum_univ_succ, hzero, noGoodWeight, Fin.prod_univ_succ]
    simp only [hsucc, ← Finset.mul_sum]
    have htail := ih tail
    unfold noGoodWeight at htail
    change _ + _ * (∏ u, (1 - (tail u : ℝ))) = _
    rw [add_assoc, ← mul_add, htail, mul_one]
    ring

private theorem noGood_nonneg {h : ℕ} (g : Fin h → unitInterval) : 0 ≤ noGoodWeight g :=
  Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (unitInterval.le_one _))

private theorem firstGood_nonneg {h : ℕ} (g : Fin h → unitInterval) (v : Fin h) :
    0 ≤ firstGoodWeight g v :=
  mul_nonneg (unitInterval.nonneg _) (Finset.prod_nonneg
    (fun _ _ => sub_nonneg.mpr (unitInterval.le_one _)))

section Independent

variable {h : ℕ} {X : Fin h → Type} [∀ v, Fintype (X v)]

private theorem expect_failure_product (laws : (v : Fin h) → PMF (X v))
    (theta : unitInterval) (g : (v : Fin h) → X v → unitInterval)
    (hlaw : ∀ v, (theta : ℝ) ≤ expect (laws v) (fun i => (g v i : ℝ)))
    (s : Finset (Fin h)) :
    expect (pi laws) (fun xs => ∏ v ∈ s, (1 - (g v (xs v) : ℝ))) ≤
      (1 - (theta : ℝ)) ^ s.card := by
  classical
  calc
    _ = ∏ v ∈ s, expect (laws v) (fun i => 1 - (g v i : ℝ)) := by
      let f (v : Fin h) (i : X v) := if v ∈ s then 1 - (g v i : ℝ) else 1
      have out (v : Fin h) : expect (laws v) (f v) =
          if v ∈ s then expect (laws v) (fun i => 1 - (g v i : ℝ)) else 1 := by
        by_cases hv : v ∈ s <;> simp [f, hv, expect_const]
      simpa [f, Fintype.prod_ite_mem, out] using expect_pi_prod laws f
    _ = ∏ v ∈ s, (1 - expect (laws v) (fun i => (g v i : ℝ))) := by
      simp only [expect_sub, expect_const]
    _ ≤ ∏ _ ∈ s, (1 - (theta : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro v _
        exact sub_nonneg.mpr ((expect_le (laws v)
          (g := fun _ => 1) (fun i => unitInterval.le_one (g v i))).trans_eq (expect_const _ _))
      · intro v _
        exact sub_le_sub_left (hlaw v) 1
    _ = _ := Finset.prod_const _

private theorem prefixCard (v : Fin h) :
    (Finset.univ.filter (· < v)).card = v.val := by
  rw [show Finset.univ.filter (· < v) = Finset.Iio v by ext u; simp]
  exact Fin.card_Iio v

private theorem expect_noGood_le (laws : (v : Fin h) → PMF (X v))
    (theta : unitInterval) (g : (v : Fin h) → X v → unitInterval)
    (hlaw : ∀ v, (theta : ℝ) ≤ expect (laws v) (fun i => (g v i : ℝ))) :
    expect (pi laws) (fun xs => noGoodWeight (fun v => g v (xs v))) ≤ (1 - (theta : ℝ)) ^ h := by
  simpa only [noGoodWeight, Finset.card_univ, Fintype.card_fin] using
    expect_failure_product laws theta g hlaw Finset.univ

variable {Z : Type} [Fintype Z]

private theorem advice_abs_le (law : PMF ((v : Fin h) → X v)) (adviceLaw : PMF Z)
    (kappa : Z → unitInterval) (gap : ((v : Fin h) → X v) → Z → ℝ) {c : ℝ}
    (hp : ∀ z, |expect law (fun xs => gap xs z)| ≤ c) :
    |weightedAdviceGap law adviceLaw kappa gap| ≤
      expect adviceLaw (fun z => (kappa z : ℝ)) * c := by
  unfold weightedAdviceGap
  calc
    _ ≤ expect adviceLaw (fun z => (kappa z : ℝ) * c) := by
      apply abs_expect_le
      intro z
      rw [abs_mul, abs_of_nonneg (unitInterval.nonneg (kappa z))]
      exact mul_le_mul_of_nonneg_left (hp z) (unitInterval.nonneg _)
    _ = _ := expect_mul_const _ _ _

private theorem firstGood_term_bound (laws : (v : Fin h) → PMF (X v))
    (adviceLaw : PMF Z) (kappa : Z → unitInterval) (theta : unitInterval)
    (g : (v : Fin h) → X v → unitInterval) (gap : ((v : Fin h) → X v) → Z → ℝ)
    (hlaw : ∀ v, (theta : ℝ) ≤ expect (laws v) (fun i => (g v i : ℝ)))
    (v : Fin h) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hcoord : ∀ xs z, |coordinateGap laws g gap v xs z| ≤ delta) :
    |weightedAdviceGap (pi laws) adviceLaw kappa
      (fun xs z => firstGoodWeight (fun u => g u (xs u)) v * gap xs z)| ≤
      expect adviceLaw (fun z => (kappa z : ℝ)) * (1 - (theta : ℝ)) ^ v.val * delta := by
  let earlier := Finset.univ.filter (fun u : Fin h => u < v)
  let previous (xs : (u : Fin h) → X u) := ∏ u ∈ earlier, (1 - (g u (xs u) : ℝ))
  have hprefix (xs : (u : Fin h) → X u) (i : X v) :
      previous (Function.update xs v i) = previous xs := by
    apply Finset.prod_congr rfl
    intro u hu
    have hlt : u < v := (Finset.mem_filter.mp hu).2
    simp only [Function.update_of_ne hlt.ne]
  have hinner (xs : (u : Fin h) → X u) (z : Z) :
      expect (laws v) (fun i =>
        firstGoodWeight (fun u => g u (Function.update xs v i u)) v *
        gap (Function.update xs v i) z) = previous xs * coordinateGap laws g gap v xs z := by
    unfold coordinateGap
    rw [← expect_const_mul]
    congr 1
    funext i
    change (g v (Function.update xs v i v) : ℝ) * previous (Function.update xs v i) * _ = _
    rw [Function.update_self, hprefix]
    ring
  rw [mul_assoc]
  apply advice_abs_le
  intro z
  rw [expect_pi_update laws v, show (fun xs => expect (laws v) (fun i =>
      firstGoodWeight (fun u => g u (Function.update xs v i u)) v *
        gap (Function.update xs v i) z)) = _ from funext (fun xs => hinner xs z)]
  calc
    _ ≤ expect (pi laws) (fun xs => previous xs * delta) := by
      apply abs_expect_le
      intro xs
      have hnonneg : 0 ≤ previous xs :=
        Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (unitInterval.le_one _))
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left (hcoord xs z) hnonneg
    _ = expect (pi laws) previous * delta := expect_mul_const _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hdelta
      simpa only [previous, earlier, prefixCard] using expect_failure_product laws theta g hlaw earlier

private theorem noGood_term_bound (laws : (v : Fin h) → PMF (X v))
    (adviceLaw : PMF Z) (kappa : Z → unitInterval) (theta : unitInterval)
    (g : (v : Fin h) → X v → unitInterval) (gap : ((v : Fin h) → X v) → Z → ℝ)
    (hlaw : ∀ v, (theta : ℝ) ≤ expect (laws v) (fun i => (g v i : ℝ)))
    (hgap : ∀ xs z, |gap xs z| ≤ 1) :
    |weightedAdviceGap (pi laws) adviceLaw kappa
      (fun xs z => noGoodWeight (fun u => g u (xs u)) * gap xs z)| ≤
      expect adviceLaw (fun z => (kappa z : ℝ)) * (1 - (theta : ℝ)) ^ h := by
  apply advice_abs_le
  intro z
  refine (abs_expect_le (pi laws) (g := fun xs => noGoodWeight (fun u => g u (xs u)))
    (fun xs => ?_)).trans (expect_noGood_le laws theta g hlaw)
  have hn := noGood_nonneg (fun u => g u (xs u))
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hgap xs z)

private theorem advice_add (law : PMF ((v : Fin h) → X v)) (adviceLaw : PMF Z)
    (kappa : Z → unitInterval) (f g : ((v : Fin h) → X v) → Z → ℝ) :
    weightedAdviceGap law adviceLaw kappa (fun xs z => f xs z + g xs z) =
      weightedAdviceGap law adviceLaw kappa f + weightedAdviceGap law adviceLaw kappa g := by
  simp only [weightedAdviceGap, expect_add, mul_add]

private theorem advice_sum {ι : Type} [Fintype ι] (law : PMF ((v : Fin h) → X v))
    (adviceLaw : PMF Z) (kappa : Z → unitInterval) (f : ι → ((v : Fin h) → X v) → Z → ℝ) :
    weightedAdviceGap law adviceLaw kappa (fun xs z => ∑ j, f j xs z) =
      ∑ j, weightedAdviceGap law adviceLaw kappa (f j) := by
  simp only [weightedAdviceGap, expect_sum, Finset.mul_sum]

private theorem advice_partition (law : PMF ((v : Fin h) → X v)) (adviceLaw : PMF Z)
    (kappa : Z → unitInterval) (g : (v : Fin h) → X v → unitInterval)
    (gap : ((v : Fin h) → X v) → Z → ℝ) :
    weightedAdviceGap law adviceLaw kappa gap =
      (∑ v, weightedAdviceGap law adviceLaw kappa
        (fun xs z => firstGoodWeight (fun u => g u (xs u)) v * gap xs z)) +
      weightedAdviceGap law adviceLaw kappa
        (fun xs z => noGoodWeight (fun u => g u (xs u)) * gap xs z) := by
  rw [← advice_sum, ← advice_add]
  congr 1
  funext xs z
  rw [← Finset.sum_mul, ← add_mul, firstGood_partition, one_mul]

private theorem expected_firstGood_sum (law : PMF ((v : Fin h) → X v))
    (g : (v : Fin h) → X v → unitInterval) :
    ∑ v, expect law (fun xs => firstGoodWeight (fun u => g u (xs u)) v) ≤ 1 := by
  rw [← expect_sum, ← expect_const law 1]
  apply expect_le
  intro xs
  have h := firstGood_partition (fun u => g u (xs u))
  linarith [noGood_nonneg (fun u => g u (xs u))]

private theorem other_term_bound (law : PMF ((v : Fin h) → X v)) (adviceLaw : PMF Z)
    (kappa : Z → unitInterval) (g : (v : Fin h) → X v → unitInterval)
    (other : ((v : Fin h) → X v) → Z → ℝ) (v : Fin h) (cost : ℝ)
    (hother : ∀ xs, |expect adviceLaw (fun z => (kappa z : ℝ) * other xs z)| ≤ cost) :
    |weightedAdviceGap law adviceLaw kappa
      (fun xs z => firstGoodWeight (fun u => g u (xs u)) v * other xs z)| ≤
      expect law (fun xs => firstGoodWeight (fun u => g u (xs u)) v) * cost := by
  let piece (xs : (u : Fin h) → X u) := firstGoodWeight (fun u => g u (xs u)) v
  rw [weightedAdviceGap]
  change |expect adviceLaw (fun z => (kappa z : ℝ) *
    expect law (fun xs => piece xs * other xs z))| ≤ expect law piece * cost
  simp only [← expect_const_mul law, mul_left_comm (kappa _ : ℝ)]
  rw [expect_comm, ← expect_mul_const]
  simp only [expect_const_mul adviceLaw]
  apply abs_expect_le
  intro xs
  have hn := firstGood_nonneg (fun u => g u (xs u)) v
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hother xs) hn

end Independent

/-- The first-good decomposition, its refinement, and the capped SPRG specialization. -/
theorem lem_first_good : Statements.lem_first_good := by
  classical
  unfold Statements.lem_first_good
  constructor
  · intro h X _ Z _ laws adviceLaw theta g kappa hlaw
    dsimp only
    let law := pi laws
    let mean := expect adviceLaw (fun z => (kappa z : ℝ))
    have hmean : 0 ≤ mean := by
      rw [← expect_const adviceLaw 0]
      exact expect_le adviceLaw (fun z => unitInterval.nonneg (kappa z))
    let residual := (1 - (theta : ℝ)) ^ h
    let charge (v : Fin h) (delta : ℝ≥0) := (1 - (theta : ℝ)) ^ v.val * (delta : ℝ)
    refine ⟨fun xs => firstGood_partition _, expect_noGood_le laws theta g hlaw, ?_, ?_⟩
    · intro gap delta hgap hcoord
      have piece (v : Fin h) := firstGood_term_bound laws adviceLaw kappa theta g gap hlaw
        v (delta v).property (hcoord v)
      have rem := noGood_term_bound laws adviceLaw kappa theta g gap hlaw hgap
      refine ⟨piece, rem, ?_⟩
      rw [advice_partition law adviceLaw kappa g gap]
      calc
        _ ≤ (∑ v, |weightedAdviceGap law adviceLaw kappa
            (fun xs z => firstGoodWeight (fun u => g u (xs u)) v * gap xs z)|) +
            |weightedAdviceGap law adviceLaw kappa
              (fun xs z => noGoodWeight (fun u => g u (xs u)) * gap xs z)| :=
          (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
        _ ≤ (∑ v, mean * charge v (delta v)) + mean * residual :=
          add_le_add (Finset.sum_le_sum fun v _ => by
            have hp := piece v
            rw [mul_assoc] at hp
            exact hp) rem
        _ = _ := by simp only [← Finset.mul_sum, ← mul_add, charge, mean, residual]
    · intro k gap group other delta eta hgap hdecomp hcoord hother
      let part (v : Fin h) (f : ((u : Fin h) → X u) → Z → ℝ) :=
        weightedAdviceGap law adviceLaw kappa
          (fun xs z => firstGoodWeight (fun u => g u (xs u)) v * f xs z)
      let mass (v : Fin h) := expect law (fun xs => firstGoodWeight (fun u => g u (xs u)) v)
      have piece (v : Fin h) : |part v (group v)| ≤ mean * charge v (delta v) := by
        have hp := firstGood_term_bound laws adviceLaw kappa theta g (group v) hlaw
          v (delta v).property (hcoord v)
        rw [mul_assoc] at hp
        exact hp
      have rem := noGood_term_bound laws adviceLaw kappa theta g gap hlaw hgap
      have hweighted (v : Fin h) (j : Fin k) (xs : (u : Fin h) → X u) :
          |expect adviceLaw (fun z => (kappa z : ℝ) * other v j xs z)| ≤ mean * (eta j : ℝ) := by
        rcases hother v j with ⟨hone, hplain⟩ | hw
        · simpa only [mean, hone, (show ((1 : unitInterval) : ℝ) = 1 from rfl), one_mul, expect_const] using hplain xs
        · exact hw xs
      have hpart (v : Fin h) : part v gap = part v (group v) + ∑ j, part v (other v j) := by
        simp only [part, hdecomp v, mul_add, Finset.mul_sum, advice_add, advice_sum]
      have hpart_bound (v : Fin h) : |part v gap| ≤ mean * charge v (delta v) +
          ∑ j, mass v * (mean * (eta j : ℝ)) := by
        calc
          |part v gap| ≤ |part v (group v)| + ∑ j, |part v (other v j)| := by
            rw [hpart]
            exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          _ ≤ _ := add_le_add (piece v) (Finset.sum_le_sum fun j _ =>
            other_term_bound law adviceLaw kappa g (other v j) v _ (hweighted v j))
      have hmass : (∑ v, mass v) ≤ 1 := expected_firstGood_sum law g
      have happly : (∑ v, ∑ j, mass v * (mean * (eta j : ℝ))) ≤ mean * ∑ j, (eta j : ℝ) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg hmean (eta j).property) hmass
      rw [advice_partition law adviceLaw kappa g gap]
      change |(∑ v, part v gap) + _| ≤ _
      calc
        _ ≤ (∑ v, |part v gap|) + _ :=
          (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
        _ ≤ (∑ v, (mean * charge v (delta v) + ∑ j, mass v * (mean * (eta j : ℝ)))) +
            mean * residual := add_le_add (Finset.sum_le_sum fun v _ => hpart_bound v) rem
        _ ≤ (∑ v, mean * charge v (delta v)) + mean * (∑ j, (eta j : ℝ)) + mean * residual := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (add_le_add le_rfl happly) le_rfl
        _ = _ := by simp only [← Finset.mul_sum, ← mul_add, charge, mean, residual]
  · intro m out B h cap eps theta g Z _ adviceLaw kappa hmean hcontrol v D htest
    apply firstGood_term_bound (fun _ : Fin h => B.indexLaw) adviceLaw kappa theta
      (fun _ => g) _ (fun _ => hmean) v eps.property
    intro indices advice
    let test := D (fun u => indices u.val) advice
    change |expect B.indexLaw (fun I => (g I : ℝ) *
      B.conditionalGap (D (fun u => Function.update indices v I u.val) advice)
        (Function.update indices v I v))| ≤ (eps : ℝ)
    simp only [Function.update_self]
    have others (I : def_bits B.indexWidth) :
        (fun u : {u : Fin h // u ≠ v} => Function.update indices v I u.val) =
          fun u => indices u.val := by
      funext u
      exact Function.update_of_ne u.property I indices
    simp only [others]
    exact hcontrol test (htest _ _)

end Obfuscation

end
