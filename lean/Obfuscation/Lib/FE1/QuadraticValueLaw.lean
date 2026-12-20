module

public import Obfuscation.Defs.Quad
public import Obfuscation.Defs.Bilinear.BilinearForm
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's dot products, Fintype.sum_prod_type, and Finset's sum distribution lemmas.

Checks evaluation of quadratic columns under sums, differences and changes to the layout of the two lists.
-/

@[expose] public section

namespace Obfuscation.FE1

open scoped BigOperators
open Bilinear

theorem quadValue_sum_prod {R : Type} [Semiring R] {u v : ℕ}
    (left : Fin u → R) (right : Fin v → R) (form : QuadForm R u v) :
    quadValue left right form = ∑ i, ∑ j, left i * right j * form (i, j) := by
  simp only [quadValue, dotProduct, quadTensor, Fintype.sum_prod_type]

theorem quadValue_zero_form {R : Type} [Semiring R] {u v : ℕ}
    (left : Fin u → R) (right : Fin v → R) :
    quadValue left right 0 = 0 := by
  simp [quadValue, dotProduct]

theorem quadValue_add_form {R : Type} [Semiring R] {u v : ℕ}
    (left : Fin u → R) (right : Fin v → R) (f g : QuadForm R u v) :
    quadValue left right (f + g) = quadValue left right f + quadValue left right g := by
  simp [quadValue, dotProduct, mul_add, Finset.sum_add_distrib]

theorem quadValue_sub_form {R : Type} [Ring R] {u v : ℕ}
    (left : Fin u → R) (right : Fin v → R) (f g : QuadForm R u v) :
    quadValue left right (f - g) = quadValue left right f - quadValue left right g := by
  simp [quadValue, dotProduct, mul_sub, Finset.sum_sub_distrib]

theorem quadValue_scale_form {R : Type} [CommSemiring R] {u v : ℕ}
    (left : Fin u → R) (right : Fin v → R) (c : R) (f : QuadForm R u v) :
    quadValue left right (fun ij => c * f ij) = c * quadValue left right f := by
  simp only [quadValue, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem quadValue_sum_form {R A : Type} [Semiring R] {u v : ℕ}
    (left : Fin u → R) (right : Fin v → R) (S : Finset A) (f : A → QuadForm R u v) :
    quadValue left right (fun ij => ∑ a ∈ S, f a ij) = ∑ a ∈ S, quadValue left right (f a) := by
  simp only [quadValue, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

theorem quadValue_eq_bilinear {u v : ℕ}
    (left : Fin u → ℤ) (right : Fin v → ℤ) (form : QuadForm ℤ u v) :
    quadValue left right form = bilinearValue left (fun i j => form (i, j)) right := by
  rw [quadValue_sum_prod]
  unfold bilinearValue dotProduct
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem quadValue_cast_int {R : Type} [Ring R] {u v : ℕ}
    (left : Fin u → ℤ) (right : Fin v → ℤ) (form : QuadForm ℤ u v) :
    quadValue (fun i => (left i : R)) (fun j => (right j : R)) (fun ij => (form ij : R)) =
      (quadValue (R := ℤ) left right form : R) := by
  simp only [quadValue, dotProduct, quadTensor, Int.cast_sum, Int.cast_mul]

end Obfuscation.FE1

end
