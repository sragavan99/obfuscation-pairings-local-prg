module

public import Obfuscation.Statements.lem_triangular_mask
public import Obfuscation.Proofs.lem_formula_encoding

/-!
Outside Lean: `Mathlib.LinearAlgebra.Matrix.Block` (`Matrix.BlockTriangular.mul`),
`Mathlib.Data.Matrix.Mul` (`Matrix.mulVec_mulVec`, `Matrix.mulVec_add`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_eq_single`),
and `Cslib.Probability.PMF` (`PMF.uniformOfFintype_map_equiv`) support
the inherited mask-law proof.
-/

@[expose] public section

namespace Obfuscation

open scoped BigOperators Matrix

theorem formulaSystemLeft_augment {n : ℕ} (Λ : FormulaSquare n) (θ : FormulaVector n) :
    formulaSystemLeft (formulaAugment Λ θ) = Λ := by
  ext i j
  simp [formulaSystemLeft, formulaAugment]

theorem formulaSystemRight_augment {n : ℕ} (Λ : FormulaSquare n) (θ : FormulaVector n) :
    formulaSystemRight (formulaAugment Λ θ) = θ := by
  funext i
  simp [formulaSystemRight, formulaAugment]

/-- Right multiplication by the shift mask preserves the coefficient block and
adds its product with the shift to the last column. -/
theorem formulaSystem_mul_shiftMask {n : ℕ} (H : FormulaSystem n) (ζ : FormulaVector n) :
    H * triangularMaskV ζ = formulaAugment (formulaSystemLeft H)
      (formulaSystemLeft H *ᵥ ζ + formulaSystemRight H) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [triangularMaskV, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one,
      formulaAugment, formulaSystemLeft, formulaSystemRight, Matrix.mulVec, dotProduct,
      Pi.add_apply]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [triangularMaskV, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero,
      formulaAugment, formulaSystemLeft, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

/-- The masked system has coefficient block `UΛ` and right side `U(Λζ + θ)`. -/
theorem triangularMask_eq_augment {n : ℕ} (H : FormulaSystem n) (U : FormulaSquare n)
    (ζ : FormulaVector n) :
    triangularMask H U ζ = formulaAugment (U * formulaSystemLeft H)
      (U *ᵥ (formulaSystemLeft H *ᵥ ζ + formulaSystemRight H)) := by
  have left : formulaSystemLeft (U * H) = U * formulaSystemLeft H := rfl
  have right : formulaSystemRight (U * H) = U *ᵥ formulaSystemRight H := rfl
  rw [triangularMask, formulaSystem_mul_shiftMask, left, right,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]

/-- Products of upper unitriangular matrices are upper unitriangular. -/
theorem formulaUpperUnitriangular_mul {n : ℕ} {U Λ : FormulaSquare n}
    (hU : FormulaUpperUnitriangular U) (hΛ : FormulaUpperUnitriangular Λ) :
    FormulaUpperUnitriangular (U * Λ) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hU.1, hΛ.1, one_mul]
    · intro k _ ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [hU.2 lt, zero_mul]
      · rw [hΛ.2 gt, mul_zero]
    · simp
  · exact hU.2.mul hΛ.2

theorem triangularMaskU_unitriangular {n : ℕ} (u : FormulaUpperTape n) :
    FormulaUpperUnitriangular (triangularMaskU u) := by
  constructor
  · intro i
    simp [triangularMaskU]
  · intro i j lt
    change j < i at lt
    simp [triangularMaskU, not_lt_of_gt lt, ne_of_gt lt]

theorem triangularMask_left_unitriangular {n : ℕ} {H : FormulaSystem n} {U : FormulaSquare n}
    (ζ : FormulaVector n) (hH : FormulaUpperUnitriangular (formulaSystemLeft H))
    (hU : FormulaUpperUnitriangular U) :
    FormulaUpperUnitriangular (formulaSystemLeft (triangularMask H U ζ)) := by
  rw [triangularMask_eq_augment, formulaSystemLeft_augment]
  exact formulaUpperUnitriangular_mul hU hH

/-- Back substitution on the masked system adds the designated shift. -/
theorem triangularMask_solve {n : ℕ} {H : FormulaSystem n} {U : FormulaSquare n}
    (ζ : FormulaVector n) (hH : FormulaUpperUnitriangular (formulaSystemLeft H))
    (hU : FormulaUpperUnitriangular U) :
    formulaSolve (triangularMask H U ζ) = formulaSolve H + ζ := by
  have hSolved := (formulaSolve_unique H hH (formulaSolve H)).mpr rfl
  symm
  apply (formulaSolve_unique _ (triangularMask_left_unitriangular ζ hH hU) _).mp
  rw [triangularMask_eq_augment, formulaSystemLeft_augment, formulaSystemRight_augment,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, hSolved, add_comm (formulaSystemRight H)]

theorem triangularMask_solution_iff {n : ℕ} {H : FormulaSystem n} {U : FormulaSquare n}
    (ζ : FormulaVector n) (hH : FormulaUpperUnitriangular (formulaSystemLeft H))
    (hU : FormulaUpperUnitriangular U) (s : FormulaVector n) :
    formulaSystemLeft (triangularMask H U ζ) *ᵥ s =
      formulaSystemRight (triangularMask H U ζ) ↔ s = formulaSolve H + ζ := by
  rw [formulaSolve_unique _ (triangularMask_left_unitriangular ζ hH hU),
    triangularMask_solve ζ hH hU]

private theorem right_mul_unitriangular_injective {n : ℕ} {Λ : FormulaSquare n}
    (hΛ : FormulaUpperUnitriangular Λ) :
    Function.Injective (fun U : FormulaSquare n => U * Λ) := by
  intro U V h
  ext i j
  refine (measure (fun k : Fin (n + 1) => k.val)).wf.induction (C := fun k => U i k = V i k) j ?_
  intro j ih
  have equality := congrArg (fun W : FormulaSquare n => W i j) h
  simp only [Matrix.mul_apply] at equality
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun k => V i k * Λ k j) (Finset.mem_univ j),
    hΛ.1 j, mul_one, mul_one] at equality
  have rest : (∑ k ∈ Finset.univ.erase j, U i k * Λ k j) =
      ∑ k ∈ Finset.univ.erase j, V i k * Λ k j := by
    apply Finset.sum_congr rfl
    intro k hk
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt | hgt
    · rw [ih k hlt]
    · rw [hΛ.2 hgt, mul_zero, mul_zero]
  rw [rest] at equality
  exact add_right_cancel equality

/-- Right multiplication by a unitriangular matrix permutes the free upper entries. -/
noncomputable def triangularMaskUpperPerm {n : ℕ} (Λ : FormulaSquare n)
    (hΛ : FormulaUpperUnitriangular Λ) : Equiv.Perm (FormulaUpperTape n) :=
  Equiv.ofBijective (fun u ij => (triangularMaskU u * Λ) ij.val.1 ij.val.2) (by
    apply Function.Injective.bijective_of_finite
    intro u v h
    have hU := formulaUpperUnitriangular_mul (triangularMaskU_unitriangular u) hΛ
    have hV := formulaUpperUnitriangular_mul (triangularMaskU_unitriangular v) hΛ
    have products : triangularMaskU u * Λ = triangularMaskU v * Λ := by
      ext i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact congrFun h ⟨(i, j), hij⟩
      · rw [hU.1, hV.1]
      · rw [hU.2 hji, hV.2 hji]
    have masks := right_mul_unitriangular_injective hΛ products
    funext ⟨⟨i, j⟩, hij⟩
    simpa [triangularMaskU, hij] using congrArg (fun W : FormulaSquare n => W i j) masks)

theorem triangularMaskU_upperPerm {n : ℕ} {Λ : FormulaSquare n}
    (hΛ : FormulaUpperUnitriangular Λ) (u : FormulaUpperTape n) :
    triangularMaskU (triangularMaskUpperPerm Λ hΛ u) = triangularMaskU u * Λ := by
  have hU := formulaUpperUnitriangular_mul (triangularMaskU_unitriangular u) hΛ
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [triangularMaskU, hij, triangularMaskUpperPerm]
  · rw [(triangularMaskU_unitriangular _).1, hU.1]
  · rw [(triangularMaskU_unitriangular _).2 hji, hU.2 hji]

/-- A permutation of both tapes couples the real mask with the simulator. -/
theorem triangularMask_laws {n : ℕ} {H : FormulaSystem n}
    (hH : FormulaUpperUnitriangular (formulaSystemLeft H)) :
    triangularMaskJointLaw H = triangularMaskSimJointLaw n (formulaSolve H 0) ∧
      triangularMaskLaw H = triangularMaskSimLaw n (formulaSolve H 0) := by
  let Λ := formulaSystemLeft H
  let r := formulaSolve H
  let tapePerm : Equiv.Perm (FormulaUpperTape n × FormulaShiftTape n) :=
    Equiv.prodCongr (triangularMaskUpperPerm Λ hH) (Equiv.addLeft fun i => r i.succ)
  have law : (triangularMaskTapeLaw n).map tapePerm = triangularMaskTapeLaw n :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv tapePerm
  have left (u : FormulaUpperTape n) (z : FormulaShiftTape n) :
      formulaSystemLeft (triangularMask H (triangularMaskU u) (triangularMaskShift z)) =
        triangularMaskU (tapePerm (u, z)).1 := by
    rw [triangularMask_eq_augment, formulaSystemLeft_augment]
    exact (triangularMaskU_upperPerm hH u).symm
  have solution (u : FormulaUpperTape n) (z : FormulaShiftTape n) :
      formulaSolve (triangularMask H (triangularMaskU u) (triangularMaskShift z)) =
        Fin.cons (r 0) (tapePerm (u, z)).2 := by
    rw [triangularMask_solve _ hH (triangularMaskU_unitriangular u)]
    funext i
    cases i using Fin.cases <;> simp [triangularMaskShift, tapePerm, r]
  constructor
  · unfold triangularMaskJointLaw triangularMaskSimJointLaw
    conv_rhs => rw [← law, PMF.map_comp]
    congr 1
    funext ⟨u, z⟩
    exact Prod.ext (left u z) (solution u z)
  · unfold triangularMaskLaw triangularMaskSimLaw
    conv_rhs => rw [← law, PMF.map_comp]
    congr 1
    funext ⟨u, z⟩
    change triangularMask H (triangularMaskU u) (triangularMaskShift z) =
      triangularMaskSim (r 0) (tapePerm (u, z)).1 (tapePerm (u, z)).2
    let Z := triangularMask H (triangularMaskU u) (triangularMaskShift z)
    change Z = _
    have hZ := triangularMask_left_unitriangular (triangularMaskShift z) hH
      (triangularMaskU_unitriangular u)
    have rhs := (formulaSolve_unique Z hZ (formulaSolve Z)).mpr rfl
    rw [triangularMaskSim, ← left u z, ← solution u z]
    change Z = formulaAugment (formulaSystemLeft Z) (formulaSystemLeft Z *ᵥ formulaSolve Z)
    rw [rhs]
    ext i j
    cases j using Fin.lastCases <;> simp [formulaAugment, formulaSystemLeft, formulaSystemRight]

private theorem triangularMaskAt {N : ℕ} (φ : def_formula N) (n : ℕ)
    (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2) :
    TriangularMaskAt φ n fits X := by
  refine ⟨?_, ?_⟩
  · intro U ζ hU hFirst
    let H := def_formula_system φ n fits X
    have hH : FormulaUpperUnitriangular (formulaSystemLeft H) :=
      formulaSystem_upperUnitriangular φ n fits X
    refine ⟨triangularMask_eq_augment H U ζ, triangularMask_left_unitriangular ζ hH hU,
      triangularMask_solution_iff ζ hH hU, triangularMask_solve ζ hH hU, ?_⟩
    rw [triangularMask_solve ζ hH hU]
    change formulaSolve H 0 + ζ 0 = φ.eval X
    rw [hFirst, add_zero, formulaSolve_formulaSystem_first]
  · let H := def_formula_system φ n fits X
    have h := triangularMask_laws (H := H) (formulaSystem_upperUnitriangular φ n fits X)
    rw [show formulaSolve H 0 = φ.eval X from formulaSolve_formulaSystem_first φ n fits X] at h
    exact h

theorem lem_triangular_mask : Statements.lem_triangular_mask :=
  ⟨fun φ S₀ size_le =>
    let fits := (formulaPadding_fits φ S₀ size_le).1
    ⟨fits, triangularMaskAt φ (formulaPaddingIndex S₀) fits⟩,
    triangularMaskAt⟩

end Obfuscation

end
