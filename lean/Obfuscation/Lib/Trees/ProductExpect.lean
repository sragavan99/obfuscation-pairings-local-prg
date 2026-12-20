module

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Variance
public import Obfuscation.Lib.SPRG.Acceptance
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Outside Lean: `CslibFrontier.Probability.Product` (`pi_apply`, `pi_map`, `pi_bind_update`),
`CslibFrontier.Probability.PMF.Expect` (`sum_map_mul`, `sum_bind_mul`),
`CslibFrontier.Probability.PMF.Variance` (`expect`), and Mathlib's `PMF.map_const`, `PMF.map_id`,
`Fintype.prod_sum`, `ENNReal.toReal_prod`, `Finset.sum_comm`, `Finset.prod_mul_distrib`,
and `Finset.abs_sum_le_sum_abs`.

This file checks the product-law and averaging identities used in `lem:first-good`.
-/

@[expose] public section

namespace Obfuscation.Trees

open Cslib.Probability.PMF

/-- Pointwise bounds are preserved by a finite PMF. -/
theorem expect_le {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : expect p f ≤ expect p g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg)

/-- An absolute expectation is bounded by the expectation of a pointwise absolute bound. -/
theorem abs_expect_le {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ x, |f x| ≤ g x) : |expect p f| ≤ expect p g := by
  calc
    |expect p f| ≤ expect p (fun x => |f x|) := by
      simpa only [expect, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        Finset.abs_sum_le_sum_abs (fun x => (p x).toReal * f x) Finset.univ
    _ ≤ expect p g := expect_le p h

/-- Interchange the order of expectation under independent laws. -/
theorem expect_comm {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β)
    (f : α → β → ℝ) : expect p (fun x => expect q (f x)) =
      expect q (fun y => expect p (fun x => f x y)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl
    (fun x _ => mul_left_comm _ _ _))

/-- The expectation of a product of coordinate functions factors under the independent law. -/
theorem expect_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (laws : (i : ι) → PMF (X i)) (f : (i : ι) → X i → ℝ) :
    expect (pi laws) (fun xs => ∏ i, f i (xs i)) = ∏ i, expect (laws i) (f i) := by
  classical
  simp only [expect, pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (laws i x).toReal * f i x)).symm

/-- Redrawing one coordinate independently preserves a product law. -/
theorem expect_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ u, Fintype (X u)] (laws : (u : ι) → PMF (X u))
    (v : ι) (score : ((u : ι) → X u) → ℝ) :
    expect (pi laws) score = expect (pi laws) (fun xs =>
      expect (laws v) (fun i => score (Function.update xs v i))) := by
  have hmap (i : X v) : pi (Function.update laws v (PMF.pure i)) =
      (pi laws).map (fun xs => Function.update xs v i) := by
    let replace := Function.update (fun u => (id : X u → X u)) v (fun _ => i)
    have laws_eq : Function.update laws v (PMF.pure i) =
        fun u => (laws u).map (replace u) := by
      funext u
      by_cases h : u = v
      · subst u
        simp only [replace, Function.update_self]
        exact (PMF.map_const (p := laws v) (b := i)).symm
      · simp [replace, Function.update_of_ne h, PMF.map_id]
    have update_eq (xs : (u : ι) → X u) :
        (fun u => replace u (xs u)) = Function.update xs v i := by
      funext u
      by_cases h : u = v
      · subst u
        simp [replace]
      · simp [replace, Function.update_of_ne h]
    rw [laws_eq, pi_map]
    exact congrArg ((pi laws).map ·) (funext update_eq)
  calc
    expect (pi laws) score = expect ((laws v).bind
        (fun i => pi (Function.update laws v (PMF.pure i)))) score := by
      rw [pi_bind_update]
    _ = expect (laws v) (fun i => expect (pi laws)
          (fun xs => score (Function.update xs v i))) := by
      simp only [hmap]
      rw [show expect ((laws v).bind (fun i => (pi laws).map fun xs => Function.update xs v i))
        score = expect (laws v) (fun i => expect ((pi laws).map
            (fun xs => Function.update xs v i)) score) from sum_bind_mul _ _ _]
      congr 1
      funext i
      exact sum_map_mul _ _ _
    _ = _ := expect_comm _ _ _

end Obfuscation.Trees

end
