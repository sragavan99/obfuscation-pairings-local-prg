module

public import Obfuscation.Statements.lem_quad_correct
import Mathlib.Tactic.Ring

@[expose] public section

namespace Obfuscation

open scoped Matrix

private theorem quadBracketSum (P : def_pairing) (side : PairingSide) (κ : ℕ) (d : P.Desc κ)
    {ι : Type} [Fintype ι] (f : ι → P.Scalar κ d) :
    (∑ i, bracketElement P side κ d (f i)) = bracketElement P side κ d (∑ i, f i) := by
  simp only [bracketElement, Finset.sum_smul]

private theorem quadSmulBracket (P : def_pairing) (side : PairingSide) (κ : ℕ) (d : P.Desc κ)
    (a b : P.Scalar κ d) :
    a • bracketElement P side κ d b = bracketElement P side κ d (a * b) := by
  simp only [bracketElement, mul_smul]

private theorem quadAddBracket (P : def_pairing) (side : PairingSide) (κ : ℕ) (d : P.Desc κ)
    (a b : P.Scalar κ d) :
    bracketElement P side κ d a + bracketElement P side κ d b =
      bracketElement P side κ d (a + b) := by
  simp only [bracketElement, add_smul]

private theorem quadSubBracket (P : def_pairing) (side : PairingSide) (κ : ℕ) (d : P.Desc κ)
    (a b : P.Scalar κ d) :
    bracketElement P side κ d a - bracketElement P side κ d b =
      bracketElement P side κ d (a - b) := by
  simp only [bracketElement, sub_smul]

private theorem quadHBracket (P : def_pairing) (κ : ℕ) (d : P.Desc κ) {u v : ℕ}
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d)) (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (i : QuadStackIndex u v) (j : Fin u × Fin v) :
    quadH (def_bracket P .two κ d a₁) (def_bracket P .two κ d a₂) i j =
      bracketElement P .two κ d (quadH a₁ a₂ i j) := by
  rcases i with ⟨h, k⟩ | ⟨h, k⟩
  · by_cases heq : k = j.2 <;> simp [quadH, heq, def_bracket, bracketElement]
  · by_cases heq : h = j.1 <;> simp [quadH, heq, def_bracket, bracketElement]

private theorem quadHFBracket (P : def_pairing) (κ : ℕ) (d : P.Desc κ) {u v : ℕ}
    (s : QuadSetupTape (P.Scalar κ d) u v) (f : QuadForm (P.Scalar κ d) u v) :
    quadEncodedHF (quadPublicKey P κ d s) f =
      bracketElement P .two κ d ∘ (quadH s.a₁ s.a₂ *ᵥ f) := by
  funext i
  change (∑ j, f j • quadH (def_bracket P .two κ d s.a₁) (def_bracket P .two κ d s.a₂) i j) =
    bracketElement P .two κ d ((quadH s.a₁ s.a₂ *ᵥ f) i)
  simp_rw [quadHBracket P κ d s.a₁ s.a₂ i, quadSmulBracket P .two κ d]
  rw [quadBracketSum P .two κ d, Matrix.mulVec_apply_eq_sum]
  exact congrArg (bracketElement P .two κ d) (Finset.sum_congr rfl fun j _ => mul_comm _ _)

private theorem quadRowBracket (P : def_pairing) (side : PairingSide) (κ : ℕ) (d : P.Desc κ)
    {ι ι' : Type} [Fintype ι] (r : ι → P.Scalar κ d) (A : Matrix ι ι' (P.Scalar κ d)) :
    quadGroupRowProduct r (def_bracket P side κ d A) =
      bracketElement P side κ d ∘ (r ᵥ* A) := by
  funext i
  simp only [quadGroupRowProduct, def_bracket, quadSmulBracket, quadBracketSum, Function.comp_apply,
    Matrix.vecMul_apply_eq_sum]

private theorem quadColumnBracket (P : def_pairing) (side : PairingSide) (κ : ℕ) (d : P.Desc κ)
    {ι ι' : Type} [Fintype ι'] (A : Matrix ι ι' (P.Scalar κ d)) (x : ι' → P.Scalar κ d) :
    quadMulGroupColumn A (bracketElement P side κ d ∘ x) =
      bracketElement P side κ d ∘ (A *ᵥ x) := by
  funext i
  simp only [quadMulGroupColumn, Function.comp_apply, quadSmulBracket, quadBracketSum,
    Matrix.mulVec_apply_eq_sum]

/-- The identity factors retain one coordinate from each row tensor. -/
private theorem quadMulStack {R : Type} [CommRing R] {u v : ℕ}
    (a₁ : Matrix (Fin 2) (Fin u) R) (a₂ : Matrix (Fin 2) (Fin v) R)
    (r₁ r₂ : Fin 2 → R) (y₁ : Fin u → R) (z₂ : Fin v → R) :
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

/-- Removing the two encryption cross terms leaves the product of the plaintext rows. -/
private theorem quadCrossTerms {R : Type} [CommRing R] {u v : ℕ}
    (a₁ : Matrix (Fin 2) (Fin u) R) (a₂ : Matrix (Fin 2) (Fin v) R)
    (r₁ r₂ : Fin 2 → R) (z₁ : Fin u → R) (z₂ : Fin v → R) :
    let y₁ := r₁ ᵥ* a₁ + z₁
    let y₂ := r₂ ᵥ* a₂ + z₂
    let ξ := Sum.elim (quadTensor r₁ z₂) (quadTensor y₁ r₂)
    ξ ᵥ* quadH a₁ a₂ = quadTensor y₁ y₂ - quadTensor z₁ z₂ := by
  dsimp only
  rw [quadMulStack]
  funext ⟨i, j⟩
  simp only [Pi.add_apply, Pi.sub_apply, quadTensor]
  ring

theorem lem_quad_correct : Statements.lem_quad_correct := by
  intro P κ u v d s r z₁ z₂ f
  let scheme := def_quad_scheme P κ u v
  let pk := quadPublicKey P κ d s
  let ct := scheme.encryptOnTape pk z₁ z₂ r
  let H := quadH s.a₁ s.a₂
  let c₀ := r.r₀ ᵥ* s.a₀
  let y₁ := r.r₁ ᵥ* s.a₁ + z₁
  let y₂ := r.r₂ ᵥ* s.a₂ + z₂
  let ξ := Sum.elim (quadTensor r.r₁ z₂) (quadTensor y₁ r.r₂)
  let y₀ := c₀ ᵥ* s.w₀ + ξ
  have hc₀ : ct.c₀ = bracketElement P .one κ d ∘ c₀ :=
    quadRowBracket P .one κ d r.r₀ s.a₀
  have hy₁ : ct.y₁ = bracketElement P .one κ d ∘ y₁ := by
    change (fun i => quadGroupRowProduct r.r₁ (def_bracket P .one κ d s.a₁) i +
      bracketElement P .one κ d (z₁ i)) = _
    rw [quadRowBracket]
    funext i
    exact quadAddBracket P .one κ d _ _
  have hy₂ : ct.y₂ = bracketElement P .two κ d ∘ y₂ := by
    change (fun i => quadGroupRowProduct r.r₂ (def_bracket P .two κ d s.a₂) i +
      bracketElement P .two κ d (z₂ i)) = _
    rw [quadRowBracket]
    funext i
    exact quadAddBracket P .two κ d _ _
  have hy₀ : ct.y₀ = bracketElement P .one κ d ∘ y₀ := by
    change (fun i => quadGroupRowProduct r.r₀ (def_bracket P .one κ d (s.a₀ * s.w₀)) i +
      match i with
      | .inl (j, k) => bracketElement P .one κ d (r.r₁ j * z₂ k)
      | .inr (j, k) => r.r₂ k • ct.y₁ j) = _
    rw [quadRowBracket, hy₁, ← Matrix.vecMul_vecMul]
    funext i
    rcases i with ⟨j, k⟩ | ⟨j, k⟩
    · exact quadAddBracket P .one κ d _ _
    · simp only [Function.comp_apply]
      rw [quadSmulBracket P .one κ d, quadAddBracket P .one κ d]
      exact congrArg (bracketElement P .one κ d)
        (congrArg (((c₀ ᵥ* s.w₀) (.inr (j, k))) + ·) (mul_comm _ _))
  have hHF : quadEncodedHF pk f = bracketElement P .two κ d ∘ (H *ᵥ f) :=
    quadHFBracket P κ d s f
  have hKey : scheme.key (scheme.setupOnTape d s) f =
      bracketElement P .two κ d ∘ (s.w₀ *ᵥ (H *ᵥ f)) := by
    change quadMulGroupColumn s.w₀ (quadEncodedHF pk f) = _
    rw [hHF, quadColumnBracket]
  change scheme.decrypt pk f (scheme.key (scheme.setupOnTape d s) f) ct = _
  rw [hKey]
  change (∑ ij, f ij • P.pairing κ d (ct.y₁ ij.1) (ct.y₂ ij.2)) +
    (∑ i, P.pairing κ d (ct.c₀ i) (bracketElement P .two κ d ((s.w₀ *ᵥ (H *ᵥ f)) i))) -
    (∑ i, P.pairing κ d (ct.y₀ i) (quadEncodedHF pk f i)) = _
  rw [hc₀, hy₁, hy₂, hy₀, hHF]
  simp only [Function.comp_apply, pair_bracketElement, quadSmulBracket P .target κ d,
    quadBracketSum P .target κ d, quadAddBracket P .target κ d, quadSubBracket P .target κ d]
  apply congrArg (bracketElement P .target κ d)
  change (∑ ij, f ij * (y₁ ij.1 * y₂ ij.2)) + c₀ ⬝ᵥ (s.w₀ *ᵥ (H *ᵥ f)) -
    y₀ ⬝ᵥ (H *ᵥ f) = quadValue z₁ z₂ f
  have hTensor : (∑ ij, f ij * (y₁ ij.1 * y₂ ij.2)) = quadValue y₁ y₂ f := by
    exact Finset.sum_congr rfl fun ij _ => mul_comm _ _
  have hξ : ξ ᵥ* H = quadTensor y₁ y₂ - quadTensor z₁ z₂ :=
    quadCrossTerms s.a₁ s.a₂ r.r₁ r.r₂ z₁ z₂
  rw [hTensor, Matrix.dotProduct_mulVec c₀]
  change quadValue y₁ y₂ f + (c₀ ᵥ* s.w₀) ⬝ᵥ (H *ᵥ f) -
    ((c₀ ᵥ* s.w₀) + ξ) ⬝ᵥ (H *ᵥ f) = quadValue z₁ z₂ f
  rw [add_dotProduct, Matrix.dotProduct_mulVec ξ, hξ, sub_dotProduct]
  unfold quadValue
  ring

end Obfuscation

end
