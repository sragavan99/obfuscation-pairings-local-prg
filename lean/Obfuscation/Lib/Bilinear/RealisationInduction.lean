module

public import Obfuscation.Defs.Bilinear.Realisation

/-!
Outside Lean: Mathlib.Data.Matrix.Mul (`Matrix.add_mulVec`, `dotProduct_add`),
Mathlib.Algebra.BigOperators.Group.List.Basic (`map_list_sum`), and
Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_ite_eq'`).

Checks the matrix construction and signed recursion for cor:layer-realise from its local expansions.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped Matrix BigOperators

variable {k M m : ℕ} {L : RealisationLayout k M} {s : Schedule k}
    {a : Fin L.count → Addresses k M m}

/-- The local public expansion, with concrete indices for its two reads. -/
structure IndexedExpansion (L : RealisationLayout k M) (s : Schedule k)
    (a : Fin L.count → Addresses k M m) (u : L.Cell) where
  expansion : L.Expansion
  first : Fin (L.firstCount m)
  second : Fin (L.secondCount s a)
  expansion_eq : L.localExpansion s (a u.1) u.1 u.2 = some expansion
  first_eq : ((L.firstRecipes m).get first).1 = expansion.first
  second_eq : ((L.secondRecipes s a).get second).1 = expansion.second
  second_ne_const : ∀ j : Fin L.count, expansion.second ≠ L.constantKey j
  branches : expansion.subtractions.length + 1 ≤ expansion.branchBound
  child_round : ∀ w ∈ expansion.subtractions, (L.round w.1).val = (L.round u.1).val + 1
  evaluation : ∀ E : L.States m, L.Closed s a E →
    (L.state E u.1).value (a u.1) u.2 =
      (L.firstValue E first) * (L.secondValue s a E second) -
        (expansion.subtractions.map fun w => (L.state E w.1).value (a w.1) w.2).sum

private abbrev Coeff (L : RealisationLayout k M) (s : Schedule k)
    (a : Fin L.count → Addresses k M m) :=
  Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ

private def expansionDepth (u : L.Cell) : ℕ := k - ((L.round u.1).val + 1)

private theorem expansionDepth_lt {u : L.Cell} (ex : IndexedExpansion L s a u) {w : L.Cell}
    (hw : w ∈ ex.expansion.subtractions) : expansionDepth w < expansionDepth u := by
  have hround := ex.child_round w hw
  have hlt := (L.round w.1).isLt
  unfold expansionDepth
  omega

private def delta {I J : Type} [DecidableEq I] [DecidableEq J] (p : I) (q : J) : Matrix I J ℤ :=
  fun x y => if x = p ∧ y = q then 1 else 0

private def coefficients (expand : ∀ u : L.Cell, IndexedExpansion L s a u) (u : L.Cell) :
    Coeff L s a :=
  fun x y => delta (expand u).first (expand u).second x y -
    (((expand u).expansion.subtractions.attach).map fun w => coefficients expand w.val x y).sum
termination_by expansionDepth u
decreasing_by exact expansionDepth_lt (expand u) w.property

private theorem coefficients_apply (expand : ∀ u : L.Cell, IndexedExpansion L s a u)
    (u : L.Cell) (x : Fin (L.firstCount m)) (y : Fin (L.secondCount s a)) :
    coefficients expand u x y = delta (expand u).first (expand u).second x y -
      ((expand u).expansion.subtractions.map fun w => coefficients expand w x y).sum := by
  conv_lhs => rw [coefficients]
  exact congrArg (fun t : List ℤ => delta (expand u).first (expand u).second x y - t.sum)
    (List.attach_map_val (f := fun w => coefficients expand w x y))

private theorem coefficients_zero (expand : ∀ u : L.Cell, IndexedExpansion L s a u)
    (u : L.Cell) (j : Fin L.count) (x : Fin (L.firstCount m)) (y : Fin (L.secondCount s a))
    (hy : ((L.secondRecipes s a).get y).1 = L.constantKey j) :
    coefficients expand u x y = 0 := by
  have hneq : y ≠ (expand u).second := by
    intro e
    subst y
    exact (expand u).second_ne_const j ((expand u).second_eq.symm.trans hy)
  have hz : ((expand u).expansion.subtractions.map fun w => coefficients expand w x y).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact coefficients_zero expand w j x y hy
  rw [coefficients_apply, hz, delta]
  simp [hneq]
termination_by expansionDepth u
decreasing_by exact expansionDepth_lt (expand u) hw

private def bilinearHom {I J : Type} [Fintype I] [Fintype J]
    (left : I → ℤ) (right : J → ℤ) : Matrix I J ℤ →+ ℤ where
  toFun mat := bilinearValue left mat right
  map_zero' := by simp [bilinearValue]
  map_add' mat mat' := by simp [bilinearValue, Matrix.add_mulVec, dotProduct_add]

private theorem bilinear_delta {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (left : I → ℤ) (right : J → ℤ) (p : I) (q : J) :
    bilinearHom left right (delta p q) = left p * right q := by
  change bilinearValue left (delta p q) right = _
  have hvec : delta p q *ᵥ right = fun x => if x = p then right q else 0 := by
    funext x
    by_cases hx : x = p
    · subst x
      simp [Matrix.mulVec, dotProduct, delta, Finset.sum_ite_eq']
    · simp [Matrix.mulVec, dotProduct, delta, hx]
  rw [bilinearValue, hvec]
  simp only [dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem matrix_list_sum_apply {I J : Type} (xs : List (Matrix I J ℤ)) (x : I) (y : J) :
    xs.sum x y = (xs.map fun M => M x y).sum := by
  induction xs with
  | nil => rfl
  | cons M xs ih => simp [ih, Matrix.add_apply]

private theorem coefficients_asMatrix (expand : ∀ u : L.Cell, IndexedExpansion L s a u)
    (u : L.Cell) : coefficients expand u = delta (expand u).first (expand u).second -
      ((expand u).expansion.subtractions.map (coefficients expand)).sum := by
  ext x y
  rw [coefficients_apply, Matrix.sub_apply, matrix_list_sum_apply, List.map_map]
  rfl

private theorem coefficients_eval (expand : ∀ u : L.Cell, IndexedExpansion L s a u)
    (E : L.States m) (hE : L.Closed s a E) (u : L.Cell) :
    (L.state E u.1).value (a u.1) u.2 =
      bilinearValue (L.firstValue E) (coefficients expand u) (L.secondValue s a E) := by
  let h := bilinearHom (L.firstValue E) (L.secondValue s a E)
  change _ = h (coefficients expand u)
  rw [coefficients_asMatrix, map_sub, map_list_sum, List.map_map]
  have hdelta := bilinear_delta (L.firstValue E) (L.secondValue s a E) (expand u).first (expand u).second
  change h (delta (expand u).first (expand u).second) = _ at hdelta
  rw [hdelta, (expand u).evaluation E hE]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact coefficients_eval expand E hE w
termination_by expansionDepth u
decreasing_by exact expansionDepth_lt (expand u) hw

theorem realisation_from_local (expand : ∀ u : L.Cell, Nonempty (IndexedExpansion L s a u)) :
    ∃ P : RealisationPlan L s a, P.Valid ∧ ∀ E : L.States m, L.Closed s a E → P.Realises E := by
  let ex (u : L.Cell) := Classical.choice (expand u)
  let P : RealisationPlan L s a :=
    ⟨fun i c => coefficients ex ⟨i, c⟩, fun i c => expansionDepth ⟨i, c⟩⟩
  refine ⟨P, ?_, ?_⟩
  · intro i c
    let u : L.Cell := ⟨i, c⟩
    exact ⟨(ex u).expansion, (ex u).first, (ex u).second, (ex u).expansion_eq,
      (ex u).first_eq, (ex u).second_eq, (ex u).branches, le_rfl,
      fun w hw => ⟨(ex u).child_round w hw, expansionDepth_lt (ex u) hw⟩,
      coefficients_apply ex u, coefficients_zero ex u⟩
  · intro E hE i c
    exact coefficients_eval ex E hE ⟨i, c⟩

end Obfuscation.Bilinear

end
