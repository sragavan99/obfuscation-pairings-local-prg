module

public import Obfuscation.Defs.QuadHybrid
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib matrix multiplication and additive scalar multiplication
lemmas. These identities are for the Wee20 Appendix A quadratic hybrid.
-/

@[expose] public noncomputable section

namespace Obfuscation

open scoped Matrix

theorem quadRowProduct_bracket (P : def_pairing) (s : PairingSide) (κ : ℕ) (d : P.Desc κ)
    {ι ι' : Type} [Fintype ι] (z : ι → P.Scalar κ d) (A : Matrix ι ι' (P.Scalar κ d)) :
    quadGroupRowProduct z (def_bracket P s κ d A) = bracketElement P s κ d ∘ (z ᵥ* A) := by
  funext i
  simp [quadGroupRowProduct, def_bracket, bracketElement, Matrix.vecMul_apply_eq_sum,
    Finset.sum_smul, mul_smul]

theorem quadColumnProduct_bracket (P : def_pairing) (s : PairingSide) (κ : ℕ) (d : P.Desc κ)
    {ι ι' : Type} [Fintype ι'] (A : Matrix ι ι' (P.Scalar κ d)) (x : ι' → P.Scalar κ d) :
    quadMulGroupColumn A (bracketElement P s κ d ∘ x) =
      bracketElement P s κ d ∘ (A *ᵥ x) := by
  funext i
  simp [quadMulGroupColumn, bracketElement, Matrix.mulVec_apply_eq_sum,
    Finset.sum_smul, mul_smul]

theorem quadEncodedProduct_bracket (P : def_pairing) (κ : ℕ) (d : P.Desc κ) {u v : ℕ}
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d))
    (w₀ : Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d)) :
    quadEncodedProduct (def_bracket P .one κ d a₀) w₀ =
      def_bracket P .one κ d (a₀ * w₀) := by
  funext i j
  simp only [quadEncodedProduct, def_bracket, bracketElement, ← mul_smul, ← Finset.sum_smul,
    Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem quadTensor_cross {R : Type} [CommRing R] {u v : ℕ}
    (a₁ : Matrix (Fin 2) (Fin u) R) (a₂ : Matrix (Fin 2) (Fin v) R)
    (r₁ r₂ : Fin 2 → R) (z₁ : Fin u → R) (z₂ : Fin v → R) :
    let y₁ := r₁ ᵥ* a₁ + z₁
    let y₂ := r₂ ᵥ* a₂ + z₂
    let cross := Sum.elim (quadTensor r₁ z₂) (quadTensor y₁ r₂)
    cross ᵥ* quadH a₁ a₂ = quadTensor y₁ y₂ - quadTensor z₁ z₂ := by
  dsimp only
  have sum_split (y₁ : Fin u → R) :
      Matrix.vecMul (Sum.elim (quadTensor r₁ z₂) (quadTensor y₁ r₂)) (quadH a₁ a₂) =
        quadTensor (r₁ ᵥ* a₁) z₂ + quadTensor y₁ (r₂ ᵥ* a₂) := by
    funext ⟨i, j⟩
    simp only [Matrix.vecMul_apply_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Pi.add_apply, quadTensor, quadH, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  rw [sum_split]
  funext ⟨i, j⟩
  simp only [Pi.add_apply, Pi.sub_apply, quadTensor]
  ring

theorem quadResponseView_real (P : def_pairing) (κ : ℕ) (d : P.Desc κ) {u v Q a : ℕ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (s : QuadSetupTape (P.Scalar κ d) u v) (r : QuadEncTape (P.Scalar κ d)) :
    let scheme := def_quad_scheme P κ u v
    let msk := scheme.setupOnTape d s
    quadResponseView out msk.publicKey.a₀ (bracketElement P .one κ d ∘ (r.r₀ ᵥ* s.a₀))
        s.a₁ s.a₂ s.w₀ r.r₁ r.r₂ =
      quadEncodeView msk.publicKey (fun j => scheme.key msk (out.forms j))
        (scheme.encryptOnTape msk.publicKey out.z₁ out.z₂ r) := by
  dsimp only
  generalize hpk : quadPublicKey P κ d s = pk
  have pk_eq : pk = ⟨def_bracket P .one κ d s.a₀, def_bracket P .one κ d (s.a₀ * s.w₀),
      def_bracket P .one κ d s.a₁, def_bracket P .two κ d s.a₁, def_bracket P .two κ d s.a₂⟩ :=
    hpk.symm
  subst pk
  simp only [quadResponseView, def_quad_scheme, quadPublicKey, quadEncodedProduct_bracket]
  congr 1
  congr 1
  · exact (quadRowProduct_bracket P .one κ d r.r₀ s.a₀).symm
  · rw [quadRowProduct_bracket P .one κ d r.r₁ s.a₁]
    funext i
    change bracketElement P .one κ d ((r.r₁ ᵥ* s.a₁) i + out.z₁ i) =
      bracketElement P .one κ d ((r.r₁ ᵥ* s.a₁) i) + bracketElement P .one κ d (out.z₁ i)
    simp only [bracketElement, add_smul]
  · rw [quadRowProduct_bracket P .one κ d r.r₀ (s.a₀ * s.w₀),
      quadRowProduct_bracket P .one κ d r.r₁ s.a₁, ← Matrix.vecMul_vecMul]
    funext i
    simp only [Function.comp_apply]
    have hterm : (∑ j, s.w₀ j i • bracketElement P .one κ d ((r.r₀ ᵥ* s.a₀) j)) =
        bracketElement P .one κ d (((r.r₀ ᵥ* s.a₀) ᵥ* s.w₀) i) := by
      simp only [bracketElement, ← mul_smul, ← Finset.sum_smul, Matrix.vecMul_apply_eq_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hterm]
    rcases i with ⟨j, k⟩ | ⟨j, k⟩
    · rfl
    · simp only [Sum.elim_inr, quadTensor, bracketElement, Pi.add_apply, ← mul_smul, ← add_smul]
      congr 1
      ring
  · rw [quadRowProduct_bracket P .two κ d r.r₂ s.a₂]
    funext i
    change bracketElement P .two κ d ((r.r₂ ᵥ* s.a₂) i + out.z₂ i) =
      bracketElement P .two κ d ((r.r₂ ᵥ* s.a₂) i) + bracketElement P .two κ d (out.z₂ i)
    simp only [bracketElement, add_smul]

/-- Both later computational substitutions use the same numerical inverse and group products.
The tensor value is already an element of the second group. -/
def quadKeyWithTensor {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (J : Matrix (Fin 3) (Fin 3) (P.Scalar κ d)) (pk : QuadPublicKey P κ d u v)
    (prod' : Matrix (Fin 2) (QuadStackIndex u v) (P.Scalar κ d))
    (y₀ : QuadStackIndex u v → P.Scalar κ d) (f : QuadForm (P.Scalar κ d) u v)
    (tensor power : P.Carrier .two κ d) : QuadKeyColumn P κ d :=
  let hf := quadEncodedHF pk f
  quadMulGroupColumn J⁻¹ (Fin.append (quadMulGroupColumn prod' hf)
    (fun _ : Fin 1 => (∑ i, y₀ i • hf i) - tensor + power))

/-- The quadratic value when the first row is encoded in the second source group. -/
def quadValueWithFirstBrackets {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (y₁ : Fin u → P.Carrier .two κ d) (y₂ : Fin v → P.Scalar κ d)
    (f : QuadForm (P.Scalar κ d) u v) : P.Carrier .two κ d :=
  ∑ i, (y₂ i.2 * f i) • y₁ i.1

/-- The quadratic value when the second row is encoded in the second source group. -/
def quadValueWithSecondBrackets {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Carrier .two κ d)
    (f : QuadForm (P.Scalar κ d) u v) : P.Carrier .two κ d :=
  ∑ i, (y₁ i.1 * f i) • y₂ i.2

theorem quadValueWithFirstBrackets_correct {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Scalar κ d)
    (f : QuadForm (P.Scalar κ d) u v) :
    quadValueWithFirstBrackets (bracketElement P .two κ d ∘ y₁) y₂ f =
      bracketElement P .two κ d (quadValue y₁ y₂ f) := by
  simp only [quadValueWithFirstBrackets, quadValue, quadTensor, dotProduct, Function.comp_apply,
    bracketElement, ← mul_smul, ← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem quadValueWithSecondBrackets_correct {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Scalar κ d)
    (f : QuadForm (P.Scalar κ d) u v) :
    quadValueWithSecondBrackets y₁ (bracketElement P .two κ d ∘ y₂) f =
      bracketElement P .two κ d (quadValue y₁ y₂ f) := by
  simp only [quadValueWithSecondBrackets, quadValue, quadTensor, dotProduct, Function.comp_apply,
    bracketElement, ← mul_smul, ← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem quadHF_bracket {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (pk : QuadPublicKey P κ d u v) (h₁ : pk.a₁Two = def_bracket P .two κ d a₁)
    (h₂ : pk.a₂ = def_bracket P .two κ d a₂) (f : QuadForm (P.Scalar κ d) u v) :
    quadEncodedHF pk f = bracketElement P .two κ d ∘ (quadH a₁ a₂ *ᵥ f) := by
  have hH : ∀ i j, quadH pk.a₁Two pk.a₂ i j =
      bracketElement P .two κ d (quadH a₁ a₂ i j) := by
    intro i j
    rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp only [h₁, h₂, quadH] <;> split <;> simp [def_bracket, bracketElement]
  funext i
  simp only [quadEncodedHF, hH, Function.comp_apply, bracketElement, ← mul_smul,
    ← Finset.sum_smul, Matrix.mulVec_apply_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Solving the nonsingular stack after the change of variables gives every original key. -/
theorem quadSimKey_eq_original {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d)
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (w₀ : Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d))
    (r₁ r₂ : Fin 2 → P.Scalar κ d) (z₁ : Fin u → P.Scalar κ d) (z₂ : Fin v → P.Scalar κ d)
    (pk : QuadPublicKey P κ d u v) (h₁ : pk.a₁Two = def_bracket P .two κ d a₁)
    (h₂ : pk.a₂ = def_bracket P .two κ d a₂) (f : QuadForm (P.Scalar κ d) u v)
    (hn : (quadSimStack a₀ c₀).det ≠ 0) :
    let y₁ := r₁ ᵥ* a₁ + z₁
    let y₂ := r₂ ᵥ* a₂ + z₂
    let cross := Sum.elim (quadTensor r₁ z₂) (quadTensor y₁ r₂)
    let y₀ := c₀ ᵥ* w₀ + cross
    quadSimKey (quadSimStack a₀ c₀) pk (a₀ * w₀) y₀ y₁ y₂ f
      (bracketElement P .two κ d (quadValue z₁ z₂ f)) =
      quadMulGroupColumn w₀ (quadEncodedHF pk f) := by
  dsimp only
  let H := quadH a₁ a₂
  let F := H *ᵥ f
  let J := quadSimStack a₀ c₀
  let y₁ := r₁ ᵥ* a₁ + z₁
  let y₂ := r₂ ᵥ* a₂ + z₂
  let cross := Sum.elim (quadTensor r₁ z₂) (quadTensor y₁ r₂)
  let y₀ := c₀ ᵥ* w₀ + cross
  let B := bracketElement P .two κ d
  let : Fact (P.order κ d).Prime := inferInstance
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hn
  have hhf : quadEncodedHF pk f = B ∘ F := quadHF_bracket a₁ a₂ pk h₁ h₂ f
  have hcross : cross ᵥ* H = quadTensor y₁ y₂ - quadTensor z₁ z₂ :=
    quadTensor_cross a₁ a₂ r₁ r₂ z₁ z₂
  have hbottom : y₀ ⬝ᵥ F - quadValue y₁ y₂ f + quadValue z₁ z₂ f =
      (c₀ ᵥ* w₀) ⬝ᵥ F := by
    change ((c₀ ᵥ* w₀) + cross) ⬝ᵥ F - quadValue y₁ y₂ f + quadValue z₁ z₂ f = _
    rw [add_dotProduct]
    change _ + cross ⬝ᵥ (H *ᵥ f) - _ + _ = _
    rw [Matrix.dotProduct_mulVec cross, hcross, sub_dotProduct]
    unfold quadValue
    ring
  have hsplit : Fin.append ((a₀ * w₀) *ᵥ F) (fun _ : Fin 1 => (c₀ ᵥ* w₀) ⬝ᵥ F) =
      J *ᵥ (w₀ *ᵥ F) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, ← Matrix.mulVec_mulVec]
      exact (Matrix.mulVec_apply _ _ _).symm.trans (by simp [J, quadSimStack, Matrix.mulVec])
    · rw [Fin.append_right]
      change _ = dotProduct (fun k => Fin.append (fun j => a₀ j k)
        (fun _ : Fin 1 => c₀ k) (Fin.natAdd 2 j)) (w₀ *ᵥ F)
      simp only [Fin.append_right, ← Matrix.dotProduct_mulVec]
  change quadSimKey J pk (a₀ * w₀) y₀ y₁ y₂ f (B (quadValue z₁ z₂ f)) = _
  unfold quadSimKey
  rw [hhf]
  dsimp only
  rw [quadColumnProduct_bracket P .two κ d (a₀ * w₀) F,
    quadColumnProduct_bracket P .two κ d w₀ F]
  have hgroup : (∑ i, y₀ i • (B ∘ F) i) - B (quadValue y₁ y₂ f) + B (quadValue z₁ z₂ f) =
      B ((c₀ ᵥ* w₀) ⬝ᵥ F) := by
    simpa only [B, Function.comp_apply, bracketElement, ← mul_smul, ← Finset.sum_smul,
      ← sub_smul, ← add_smul, dotProduct] using congrArg B hbottom
  rw [hgroup]
  have happend : Fin.append (B ∘ ((a₀ * w₀) *ᵥ F)) (fun _ : Fin 1 => B ((c₀ ᵥ* w₀) ⬝ᵥ F)) =
      B ∘ (J *ᵥ (w₀ *ᵥ F)) := by
    rw [← hsplit]
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  rw [happend, quadColumnProduct_bracket P .two κ d J⁻¹ (J *ᵥ (w₀ *ᵥ F)),
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec]

end Obfuscation

end
