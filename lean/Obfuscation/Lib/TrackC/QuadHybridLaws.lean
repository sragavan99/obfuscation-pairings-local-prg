module

public import Obfuscation.Lib.TrackC.QuadHybridAlgebra
import Obfuscation.Lib.TrackC.BilateralRank
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: Mathlib PMF bind/map laws, matrix linear equivalences and
determinant lemmas, cslib-frontier's uniform PMF equivalence lemmas, and
cslib's `advantage_bind_le_of_support`.
These proofs check the exact-field laws for the Wee20 Appendix A hybrid.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability
open scoped Matrix NNReal

private theorem quadBind_congr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x, f x = g x) : p.bind f = p.bind g :=
  congrArg p.bind (funext h)

private def quadSingleColumnEquiv (R : Type) (n : ℕ) :
    Matrix (Fin n) (Fin 1) R ≃ (Fin n → R) where
  toFun := fun A i => A i 0
  invFun := fun r i _ => r i
  left_inv A := by
    funext i j
    rw [Subsingleton.elim j 0]
  right_inv _ := rfl

/-- Reordering a column challenge into a matrix and a row preserves its sampling law. -/
theorem quadBind_mddhRows {α : Type} (P : def_pairing) (κ w : ℕ) (real : Bool)
    (f : (d : P.Desc κ) → Matrix (Fin 2) (Fin w) (P.Scalar κ d) →
      (Fin w → P.Scalar κ d) → PMF α) :
    (mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) real).bind
      (fun X => f X.desc X.matrix.transpose (fun j => X.response j 0)) =
    (P.setup κ).bind fun d => (quadRowSample (P.Scalar κ d) w real).bind
      (fun xy => f d xy.1 xy.2) := by
  simp only [mddhSample, uniformMDDHBase, quadRowSample, PMF.bind_bind, PMF.bind_map]
  refine quadBind_congr _ _ _ fun d => ?_
  let R := P.Scalar κ d
  let e := (Matrix.transposeLinearEquiv (Fin w) (Fin 2) R R).toEquiv
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  refine quadBind_congr _ _ _ fun A => ?_
  change (mddhResponse A 1 real).bind (fun B => f d A.transpose (fun j => B j 0)) = _
  cases real
  · simp only [mddhResponse, Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_apply]
    rw [← PMF.uniformOfFintype_map_equiv (quadSingleColumnEquiv R w), PMF.bind_map]
    rfl
  · simp only [mddhResponse, ↓reduceIte, PMF.bind_map, Function.comp_apply]
    rw [← PMF.uniformOfFintype_map_equiv (quadSingleColumnEquiv R 2), PMF.bind_map]
    refine quadBind_congr _ _ _ fun r => ?_
    have hej : (fun j => (A * r) j 0) = (fun j => r j 0) ᵥ* A.transpose := by
      funext j
      simp only [Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    change f d A.transpose (fun j => (A * r) j 0) =
      f d A.transpose ((fun j => r j 0) ᵥ* A.transpose)
    rw [hej]

/-- First comparison, with an encoded response that is supplied by the security game. -/
def quadResponseLaw {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type} (coins : PMF Ω)
    (aux : QuadAux P κ u v Q a c_aux Ω) (real : Bool) :
    BitLaw (quadInstanceLength P κ u v Q a) :=
  (P.setup κ).bind fun d => coins.bind fun ω =>
    let out := aux.output d ω
    (quadRowSample (P.Scalar κ d) 3 real).bind fun pair =>
      let a₀ := def_bracket P .one κ d pair.1
      let c₀ := bracketElement P .one κ d ∘ pair.2
      (PMF.uniformOfFintype _).bind fun a₁ =>
        (PMF.uniformOfFintype _).bind fun a₂ =>
          (PMF.uniformOfFintype _).bind fun w₀ =>
            (PMF.uniformOfFintype _).bind fun r₁ =>
              (PMF.uniformOfFintype _).map fun r₂ =>
                quadPrefixView out (quadResponseView out a₀ c₀ a₁ a₂ w₀ r₁ r₂)

set_option maxHeartbeats 1400000 in
theorem quadResponseLaw_true {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) :
    quadResponseLaw coins aux true = quadRealLaw coins aux := by
  simp only [quadResponseLaw, quadRealLaw, quadRowSample, ↓reduceIte, PMF.bind_bind,
    QuadScheme.encrypt, quadSetupTapeLaw, quadEncTapeLaw, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  refine quadBind_congr _ _ _ fun d => quadBind_congr _ _ _ fun ω =>
    quadBind_congr _ _ _ fun a₀ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin 2 → P.Scalar κ d))
    (PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) (P.Scalar κ d)))]
  refine quadBind_congr _ _ _ fun a₁ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin 2 → P.Scalar κ d))
    (PMF.uniformOfFintype (Matrix (Fin 2) (Fin v) (P.Scalar κ d)))]
  refine quadBind_congr _ _ _ fun a₂ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin 2 → P.Scalar κ d))
    (PMF.uniformOfFintype (Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d)))]
  refine quadBind_congr _ _ _ fun w₀ => quadBind_congr _ _ _ fun r₀ =>
    quadBind_congr _ _ _ fun r₁ => ?_
  congr 1
  funext r₂
  exact congrArg (quadPrefixView (aux.output d ω))
    (quadResponseView_real P κ d _ ⟨a₀, a₁, a₂, w₀⟩ ⟨r₀, r₁, r₂⟩)

theorem quadResponseView_eq_stack {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d)
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (w₀ : Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d)) (r₁ r₂ : Fin 2 → P.Scalar κ d)
    (hn : (quadSimStack a₀ c₀).det ≠ 0) :
    let y₁ := r₁ ᵥ* a₁ + out.z₁
    let y₂ := r₂ ᵥ* a₂ + out.z₂
    let cross := Sum.elim (quadTensor r₁ out.z₂) (quadTensor y₁ r₂)
    let y₀ := c₀ ᵥ* w₀ + cross
    quadResponseView out (def_bracket P .one κ d a₀) (bracketElement P .one κ d ∘ c₀)
      a₁ a₂ w₀ r₁ r₂ = quadViewWithStack out a₀ c₀ (a₀ * w₀) y₀ a₁ a₂ y₁ y₂ := by
  simp only [quadResponseView, quadViewWithStack, quadEncodedProduct_bracket]
  congr 1
  · funext q
    exact (quadSimKey_eq_original a₀ c₀ a₁ a₂ w₀ r₁ r₂ out.z₁ out.z₂ _ rfl rfl
      (out.forms q) hn).symm
  · congr 1
    funext i
    simp only [Function.comp_apply, bracketElement, ← mul_smul, ← Finset.sum_smul, ← add_smul,
      Pi.add_apply, Matrix.vecMul_apply_eq_sum]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Stack two matrix rows and one additional row into a three-row matrix. -/
def quadStackRowsEquiv (R ι : Type) :
    (Matrix (Fin 2) ι R × (ι → R)) ≃ Matrix (Fin 3) ι R where
  toFun p := fun i j => Fin.append (fun k => p.1 k j) (fun _ : Fin 1 => p.2 j) i
  invFun A := (fun i j => A (Fin.castAdd 1 i) j, fun j => A (Fin.natAdd 2 (0 : Fin 1)) j)
  left_inv := by
    rintro ⟨A, c⟩
    apply Prod.ext
    · funext i j
      simp
    · funext j
      exact Fin.append_right (fun k => A k j) (fun _ : Fin 1 => c j) 0
  right_inv := by
    intro A
    funext i j
    refine Fin.addCases (m := 2) (n := 1) (fun k => ?_) (fun k => ?_) i
    · simp
    · change Fin.append (fun h => A (Fin.castAdd 1 h) j)
        (fun _ : Fin 1 => A (Fin.natAdd 2 (0 : Fin 1)) j) (Fin.natAdd 2 k) = _
      rw [Fin.append_right, Subsingleton.elim k 0]

private def quadProductRowsEquiv {R ι : Type} [Field R]
    (a₀ : Matrix (Fin 2) (Fin 3) R) (c₀ : Fin 3 → R) (cross : ι → R)
    (hJ : (quadSimStack a₀ c₀).det ≠ 0) :
    Matrix (Fin 3) ι R ≃ (Matrix (Fin 2) ι R × (ι → R)) :=
  let J := quadSimStack a₀ c₀
  let offset := quadStackRowsEquiv R ι (0, cross)
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  let E : Equiv.Perm (Matrix (Fin 3) ι R) :=
    { toFun := fun W => J * W + offset
      invFun := fun W => J⁻¹ * (W - offset)
      left_inv := by
        intro W
        simp [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
      right_inv := by
        intro W
        simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit] }
  E.trans (quadStackRowsEquiv R ι).symm

private theorem quadProductRowsEquiv_apply {R ι : Type} [Field R]
    (a₀ : Matrix (Fin 2) (Fin 3) R) (c₀ : Fin 3 → R) (cross : ι → R)
    (hJ : (quadSimStack a₀ c₀).det ≠ 0) (W : Matrix (Fin 3) ι R) :
    quadProductRowsEquiv a₀ c₀ cross hJ W = (a₀ * W, c₀ ᵥ* W + cross) := by
  change (quadStackRowsEquiv R ι).symm (quadSimStack a₀ c₀ * W +
    quadStackRowsEquiv R ι (0, cross)) = _
  apply Prod.ext
  · funext i j
    let k := Fin.castAdd 1 i
    change (quadSimStack a₀ c₀ * W) k j +
      Fin.append (fun _ : Fin 2 => (0 : R)) (fun _ : Fin 1 => cross j) k = _
    simp only [k, Fin.append_left, add_zero, Matrix.mul_apply, quadSimStack]
  · funext j
    let k := Fin.natAdd 2 (0 : Fin 1)
    change (quadSimStack a₀ c₀ * W) k j +
      Fin.append (fun _ : Fin 2 => (0 : R)) (fun _ : Fin 1 => cross j) k = _
    simp only [k, Fin.append_right, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, quadSimStack, Pi.add_apply]

/-- The two products after replacing the square stack's row are independent and uniform
conditional on a fixed nonsingular stack and the other coins. -/
theorem quadProductRows_uniform {R ι : Type} [Field R] [Fintype R] [Fintype ι] [DecidableEq ι]
    (a₀ : Matrix (Fin 2) (Fin 3) R) (c₀ : Fin 3 → R) (cross : ι → R)
    (hJ : (quadSimStack a₀ c₀).det ≠ 0) :
    (PMF.uniformOfFintype (Matrix (Fin 3) ι R)).map
        (fun W => (a₀ * W, c₀ ᵥ* W + cross)) =
      PMF.uniformOfFintype (Matrix (Fin 2) ι R × (ι → R)) := by
  simp_rw [← quadProductRowsEquiv_apply a₀ c₀ cross hJ]
  exact PMF.uniformOfFintype_map_equiv _

private theorem quadBind_uniformPair {α β γ : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind (fun xy => f xy.1 xy.2) =
      (PMF.uniformOfFintype α).bind fun x => (PMF.uniformOfFintype β).bind (f x) := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

/-- Draw two rows and a third row by drawing one uniform square matrix. -/
theorem quadBind_stackUniform {α R : Type} [Fintype R] [Zero R]
    (f : Matrix (Fin 2) (Fin 3) R → (Fin 3 → R) → PMF α) :
    ((PMF.uniformOfFintype _).bind fun a₀ => (PMF.uniformOfFintype _).bind (f a₀)) =
      (PMF.uniformOfFintype (Matrix (Fin 3) (Fin 3) R)).bind fun J =>
        f ((quadStackRowsEquiv R (Fin 3)).symm J).1
          ((quadStackRowsEquiv R (Fin 3)).symm J).2 := by
  rw [← quadBind_uniformPair]
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (quadStackRowsEquiv R (Fin 3)).symm, PMF.bind_map]
  rfl

/-- The scalar row handed to a view is shifted by the chosen plaintext. A fresh row
remains uniform under this translation. -/
theorem quadBind_rowSample_shift {α R : Type} [Ring R] [Fintype R] {w : ℕ} (z : Fin w → R)
    (f : Matrix (Fin 2) (Fin w) R → (Fin w → R) → PMF α) (real : Bool) :
    (quadRowSample R w real).bind (fun p => f p.1 (p.2 + z)) =
      (PMF.uniformOfFintype _).bind fun A =>
        if real then (PMF.uniformOfFintype (Fin 2 → R)).bind fun r => f A (r ᵥ* A + z)
        else (PMF.uniformOfFintype _).bind (f A) := by
  cases real
  · simp only [quadRowSample, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    refine quadBind_congr _ _ _ fun A => ?_
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight z), PMF.bind_map]
    rfl
  · simp only [quadRowSample, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]

private def quadResponseGivenStack {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d) :
    BitLaw (quadViewLength P κ u v Q) :=
  (PMF.uniformOfFintype _).bind fun a₁ =>
    (PMF.uniformOfFintype _).bind fun a₂ =>
      (PMF.uniformOfFintype _).bind fun w₀ =>
        (PMF.uniformOfFintype _).bind fun r₁ =>
          (PMF.uniformOfFintype _).map fun r₂ =>
            quadResponseView out (def_bracket P .one κ d a₀) (bracketElement P .one κ d ∘ c₀)
              a₁ a₂ w₀ r₁ r₂

/-- The first two rows and the response are independent before the singularity test. -/
def quadHybridLaw {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) (firstReal secondReal : Bool) :
    BitLaw (quadInstanceLength P κ u v Q a) :=
  (P.setup κ).bind fun d => coins.bind fun ω =>
    let out := aux.output d ω
    (PMF.uniformOfFintype _).bind fun a₀ =>
      (PMF.uniformOfFintype _).bind fun c₀ =>
        (quadHybridGivenStack out a₀ c₀ firstReal secondReal).map (quadPrefixView out)

private theorem quadBind_uniformProductRows {R ι α : Type} [Field R] [Fintype R]
    [Fintype ι] [DecidableEq ι]
    (a₀ : Matrix (Fin 2) (Fin 3) R) (c₀ : Fin 3 → R) (cross : ι → R)
    (hJ : (quadSimStack a₀ c₀).det ≠ 0)
    (f : Matrix (Fin 2) ι R → (ι → R) → PMF α) :
    ((PMF.uniformOfFintype _).bind fun W => f (a₀ * W) (c₀ ᵥ* W + cross)) =
    (PMF.uniformOfFintype _).bind fun prod' => (PMF.uniformOfFintype _).bind (f prod') := by
  rw [← quadBind_uniformPair, ← quadProductRows_uniform a₀ c₀ cross hJ, PMF.bind_map]
  rfl

set_option maxHeartbeats 1400000 in
private theorem quadHybridGivenStack_true_true {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d)
    (hn : (quadSimStack a₀ c₀).det ≠ 0) :
    quadHybridGivenStack out a₀ c₀ true true = quadResponseGivenStack out a₀ c₀ := by
  simp only [quadHybridGivenStack, quadResponseGivenStack, hn, ↓reduceIte, quadRowSample,
    PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  let R := P.Scalar κ d
  let sb := PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) R)
  let sy := PMF.uniformOfFintype (QuadStackIndex u v → R)
  let s₁ := PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) R)
  let s₂ := PMF.uniformOfFintype (Matrix (Fin 2) (Fin v) R)
  let sr := PMF.uniformOfFintype (Fin 2 → R)
  let sw := PMF.uniformOfFintype (Matrix (Fin 3) (QuadStackIndex u v) R)
  let view := fun B y a₁ a₂ r₁ r₂ =>
    quadViewWithStack out a₀ c₀ B y a₁ a₂ (r₁ ᵥ* a₁ + out.z₁) (r₂ ᵥ* a₂ + out.z₂)
  let orig := fun a₁ a₂ W r₁ r₂ =>
    quadResponseView out (def_bracket P .one κ d a₀) (bracketElement P .one κ d ∘ c₀)
      a₁ a₂ W r₁ r₂
  change (sb.bind fun B => sy.bind fun y => s₁.bind fun a₁ => sr.bind fun r₁ =>
      s₂.bind fun a₂ => sr.map (view B y a₁ a₂ r₁)) =
    (s₁.bind fun a₁ => s₂.bind fun a₂ => sw.bind fun W => sr.bind fun r₁ => sr.map (orig a₁ a₂ W r₁))
  have hs₁ : (sb.bind fun B => sy.bind fun y => s₁.bind fun a₁ =>
      sr.bind fun r₁ => s₂.bind fun a₂ => sr.map (view B y a₁ a₂ r₁)) =
      s₁.bind (fun a₁ => sb.bind fun B => sy.bind fun y =>
        sr.bind fun r₁ => s₂.bind fun a₂ => sr.map (view B y a₁ a₂ r₁)) := by
    simp_rw [PMF.bind_comm sy s₁, PMF.bind_comm sb s₁]
  rw [hs₁]
  refine quadBind_congr _ _ _ fun a₁ => ?_
  simp_rw [PMF.bind_comm sr s₂, PMF.bind_comm sy s₂, PMF.bind_comm sb s₂]
  refine quadBind_congr _ _ _ fun a₂ => ?_
  simp_rw [PMF.bind_comm sy sr, PMF.bind_comm sb sr, PMF.bind_comm sw sr]
  refine quadBind_congr _ _ _ fun r₁ => ?_
  simp_rw [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_comm sy sr, PMF.bind_comm sb sr,
    PMF.bind_comm sw sr]
  refine quadBind_congr _ _ _ fun r₂ => ?_
  let cross := Sum.elim (quadTensor r₁ out.z₂) (quadTensor (r₁ ᵥ* a₁ + out.z₁) r₂)
  have hprod := quadBind_uniformProductRows a₀ c₀ cross hn
    (fun B y => PMF.pure (view B y a₁ a₂ r₁ r₂))
  change _ = sw.bind _
  rw [← hprod]
  refine quadBind_congr _ _ _ fun W => ?_
  exact congrArg PMF.pure (quadResponseView_eq_stack out a₀ c₀ a₁ a₂ W r₁ r₂ hn).symm

set_option maxHeartbeats 1400000 in
theorem quadHybridLaw_false_false {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) :
    quadHybridLaw coins aux false false = quadIdealLaw coins aux := by
  simp only [quadHybridLaw, quadIdealLaw, def_quad_sim, PMF.map_bind]
  refine quadBind_congr _ _ _ fun d => quadBind_congr _ _ _ fun ω =>
    quadBind_congr _ _ _ fun a₀ => quadBind_congr _ _ _ fun c₀ =>
      congrArg (PMF.map (quadPrefixView (aux.output d ω))) ?_
  simp only [quadHybridGivenStack, quadSimGivenStack]
  split
  · rfl
  · refine quadBind_congr _ _ _ fun prod' => quadBind_congr _ _ _ fun y₀ => ?_
    have hrew : ∀ pair₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d) × (Fin u → P.Scalar κ d), ((quadRowSample (P.Scalar κ d) v false).map fun pair₂ =>
        quadViewWithStack (aux.output d ω) a₀ c₀ prod' y₀ pair₁.1 pair₂.1
          (pair₁.2 + (aux.output d ω).z₁) (pair₂.2 + (aux.output d ω).z₂)) =
        (PMF.uniformOfFintype _).bind fun a₂ => (PMF.uniformOfFintype _).map fun y₂ =>
          quadViewWithStack (aux.output d ω) a₀ c₀ prod' y₀ pair₁.1 a₂
            (pair₁.2 + (aux.output d ω).z₁) y₂ := by
      intro pair₁
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      exact quadBind_rowSample_shift (aux.output d ω).z₂
        (fun A y => PMF.pure (quadViewWithStack (aux.output d ω) a₀ c₀ prod' y₀ pair₁.1 A
          (pair₁.2 + (aux.output d ω).z₁) y)) false
    simp_rw [hrew, ← PMF.bind_pure_comp, Function.comp_def]
    rw [quadBind_rowSample_shift (aux.output d ω).z₁
      (fun A y => (PMF.uniformOfFintype _).bind fun A' =>
        (PMF.uniformOfFintype _).bind fun y' =>
          PMF.pure (quadViewWithStack (aux.output d ω) a₀ c₀ prod' y₀ A A' y y')) false]
    refine quadBind_congr _ _ _ fun a₁ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [PMF.bind_comm]
    rfl

set_option maxHeartbeats 1400000 in
theorem quadResponse_abort_gap {P : def_pairing} {κ u v Q a c_aux t : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) :
    def_indist t (quadSingularSlack P κ) (quadResponseLaw coins aux false)
      (quadHybridLaw coins aux true true) := by
  intro D _
  simp only [def_adv, testGame, quadResponseLaw, quadHybridLaw, quadRowSample, PMF.bind_bind,
    Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp]
  apply Cslib.Crypto.Game.advantage_bind_le_of_support
  intro d hd
  apply Cslib.Crypto.Game.advantage_bind_le_of_support
  intro ω _
  rw [quadBind_stackUniform, quadBind_stackUniform]
  refine (uniformMatrixThree_advantage_le _ _ (fun J hJ => ?_)).trans
    (by rw [ZMod.card]; exact quadSingularSlack_ge_supported P κ hd)
  let p := (quadStackRowsEquiv (P.Scalar κ d) (Fin 3)).symm J
  have hp : quadSimStack p.1 p.2 = J := (quadStackRowsEquiv _ _).apply_symm_apply J
  have hn : (quadSimStack p.1 p.2).det ≠ 0 := hp.symm ▸ hJ
  have h := congrArg (PMF.map (fun view => evalCircuit D
    (quadPrefixView (aux.output d ω) view) 0))
    (quadHybridGivenStack_true_true (aux.output d ω) p.1 p.2 hn).symm
  simpa only [quadResponseGivenStack, PMF.map_bind, PMF.map_comp, Function.comp_def] using h

end Obfuscation

end
