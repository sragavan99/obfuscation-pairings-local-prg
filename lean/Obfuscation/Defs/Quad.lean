module

public import Obfuscation.Defs.MDDH
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability

/-- The consecutive `2v` and `2u` indices of the stack in the quadratic scheme. -/
abbrev QuadStackIndex (u v : ℕ) := (Fin 2 × Fin v) ⊕ (Fin u × Fin 2)

/-- Row-major order in each of the two blocks, with the `2v` indices first. -/
def quadStackIndexEquiv (u v : ℕ) : QuadStackIndex u v ≃ Fin (2 * v + 2 * u) :=
  ((finProdFinEquiv (m := 2) (n := v)).sumCongr
    ((finProdFinEquiv (m := u) (n := 2)).trans (finCongr (Nat.mul_comm u 2)))).trans
    finSumFinEquiv

/-- A column of public coefficients indexed in tensor order. -/
abbrev QuadForm (R : Type) (u v : ℕ) := Fin u × Fin v → R

/-- The tensor of two rows, with the left index outermost. -/
def quadTensor {ι ι' R : Type} [Mul R] (a : ι → R) (b : ι' → R) : ι × ι' → R :=
  fun ij => a ij.1 * b ij.2

/-- The stack `(A₁ ⊗ I_v ; I_u ⊗ A₂)`. Zero entries in each identity block give
zero also when the entries carry group elements. -/
def quadH {R : Type} [Zero R] {u v : ℕ}
    (A₁ : Matrix (Fin 2) (Fin u) R) (A₂ : Matrix (Fin 2) (Fin v) R) :
    Matrix (QuadStackIndex u v) (Fin u × Fin v) R :=
  fun row col => match row with
    | .inl (i, j) => if j = col.2 then A₁ i col.1 else 0
    | .inr (i, j) => if i = col.1 then A₂ j col.2 else 0

/-- Apply a numeric matrix to a group-valued column by linear operations. -/
def quadMulGroupColumn {ι ι' R E : Type} [Fintype ι'] [SMul R E] [AddCommMonoid E]
    (A : Matrix ι ι' R) (b : ι' → E) : ι → E :=
  fun i => ∑ j, A i j • b j

/-- Apply known coefficients to an encoded matrix, summing along its rows. -/
def quadGroupRowProduct {ι ι' R E : Type} [Fintype ι] [SMul R E] [AddCommMonoid E]
    (z : ι → R) (A : Matrix ι ι' E) : ι' → E :=
  fun j => ∑ i, z i • A i j

/-- The four setup matrices on an exact scalar tape. -/
structure QuadSetupTape (R : Type) (u v : ℕ) where
  a₀ : Matrix (Fin 2) (Fin 3) R
  a₁ : Matrix (Fin 2) (Fin u) R
  a₂ : Matrix (Fin 2) (Fin v) R
  w₀ : Matrix (Fin 3) (QuadStackIndex u v) R

/-- The three length-two encryption rows on an exact scalar tape. -/
structure QuadEncTape (R : Type) where
  r₀ : Fin 2 → R
  r₁ : Fin 2 → R
  r₂ : Fin 2 → R

/-- Group elements in the public key, at the public description `d`. -/
structure QuadPublicKey (P : def_pairing) (κ : ℕ) (d : P.Desc κ) (u v : ℕ) where
  a₀ : Matrix (Fin 2) (Fin 3) (P.Carrier .one κ d)
  a₀w₀ : Matrix (Fin 2) (QuadStackIndex u v) (P.Carrier .one κ d)
  a₁One : Matrix (Fin 2) (Fin u) (P.Carrier .one κ d)
  a₁Two : Matrix (Fin 2) (Fin u) (P.Carrier .two κ d)
  a₂ : Matrix (Fin 2) (Fin v) (P.Carrier .two κ d)

/-- The master secret retains the public key and the numerical `W₀`. -/
structure QuadMasterKey (P : def_pairing) (κ : ℕ) (d : P.Desc κ) (u v : ℕ) where
  publicKey : QuadPublicKey P κ d u v
  w₀ : Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d)

/-- The encoded ciphertext `( [c₀,y₁,y₀]₁, [y₂]₂ )`. -/
structure QuadCiphertext (P : def_pairing) (κ : ℕ) (d : P.Desc κ) (u v : ℕ) where
  c₀ : Fin 3 → P.Carrier .one κ d
  y₁ : Fin u → P.Carrier .one κ d
  y₀ : QuadStackIndex u v → P.Carrier .one κ d
  y₂ : Fin v → P.Carrier .two κ d

/-- The three entries of the secret key column for one public form. -/
abbrev QuadKeyColumn (P : def_pairing) (κ : ℕ) (d : P.Desc κ) :=
  Fin 3 → P.Carrier .two κ d

/-- The evaluated scalar exponent `μ_F`. -/
def quadValue {R : Type} [Semiring R] {u v : ℕ} (z₁ : Fin u → R) (z₂ : Fin v → R)
    (f : QuadForm R u v) : R :=
  quadTensor z₁ z₂ ⬝ᵥ f

/-- Form a public key from the scalar matrices sampled in setup. -/
def quadPublicKey (P : def_pairing) (κ : ℕ) (d : P.Desc κ) {u v : ℕ}
    (s : QuadSetupTape (P.Scalar κ d) u v) : QuadPublicKey P κ d u v where
  a₀ := def_bracket P .one κ d s.a₀
  a₀w₀ := def_bracket P .one κ d (s.a₀ * s.w₀)
  a₁One := def_bracket P .one κ d s.a₁
  a₁Two := def_bracket P .two κ d s.a₁
  a₂ := def_bracket P .two κ d s.a₂

/-- Compute `[H F]₂` directly from public group elements. -/
def quadEncodedHF {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (pk : QuadPublicKey P κ d u v) (f : QuadForm (P.Scalar κ d) u v) :
    QuadStackIndex u v → P.Carrier .two κ d :=
  fun i => ∑ j, f j • quadH pk.a₁Two pk.a₂ i j

/-- Algorithms with their scalar tapes made explicit. -/
structure QuadScheme (P : def_pairing) (κ u v : ℕ) where
  setupOnTape : ∀ (d : P.Desc κ), QuadSetupTape (P.Scalar κ d) u v → QuadMasterKey P κ d u v
  key : ∀ {d : P.Desc κ}, QuadMasterKey P κ d u v →
    QuadForm (P.Scalar κ d) u v → QuadKeyColumn P κ d
  encryptOnTape : ∀ {d : P.Desc κ}, QuadPublicKey P κ d u v →
    (Fin u → P.Scalar κ d) → (Fin v → P.Scalar κ d) →
    QuadEncTape (P.Scalar κ d) → QuadCiphertext P κ d u v
  decrypt : ∀ {d : P.Desc κ}, QuadPublicKey P κ d u v → QuadForm (P.Scalar κ d) u v →
    QuadKeyColumn P κ d → QuadCiphertext P κ d u v → P.Carrier .target κ d

/-- `def:quad-scheme` uses [Wee20] Appendix A at `k = k′ = 2`, with target-group output. Encryption uses the public key's group elements and the scalar tape. -/
def def_quad_scheme (P : def_pairing) (κ u v : ℕ) : QuadScheme P κ u v where
  setupOnTape := fun d s => ⟨quadPublicKey P κ d s, s.w₀⟩
  key := fun msk f => quadMulGroupColumn msk.w₀ (quadEncodedHF msk.publicKey f)
  encryptOnTape := fun {d} pk z₁ z₂ r =>
    let y₁ := fun i => quadGroupRowProduct r.r₁ pk.a₁One i + bracketElement P .one κ d (z₁ i)
    { c₀ := quadGroupRowProduct r.r₀ pk.a₀
      y₁ := y₁
      y₂ := fun i => quadGroupRowProduct r.r₂ pk.a₂ i + bracketElement P .two κ d (z₂ i)
      y₀ := fun i => quadGroupRowProduct r.r₀ pk.a₀w₀ i +
        match i with
        | .inl (j, k) => bracketElement P .one κ d (r.r₁ j * z₂ k)
        | .inr (j, k) => r.r₂ k • y₁ j }
  decrypt := fun {d} pk f key ct =>
    (∑ ij, f ij • P.pairing κ d (ct.y₁ ij.1) (ct.y₂ ij.2)) +
      (∑ i, P.pairing κ d (ct.c₀ i) (key i)) -
      (∑ i, P.pairing κ d (ct.y₀ i) (quadEncodedHF pk f i))

/-- Conditional on the description, all four matrices are independent and uniform. -/
def quadSetupTapeLaw (P : def_pairing) (κ : ℕ) (d : P.Desc κ) (u v : ℕ) :
    PMF (QuadSetupTape (P.Scalar κ d) u v) :=
  (PMF.uniformOfFintype _).bind fun a₀ =>
    (PMF.uniformOfFintype _).bind fun a₁ =>
      (PMF.uniformOfFintype _).bind fun a₂ =>
        (PMF.uniformOfFintype _).map fun w₀ => ⟨a₀, a₁, a₂, w₀⟩

/-- Conditional on the description, all three encryption rows are independent and uniform. -/
def quadEncTapeLaw (P : def_pairing) (κ : ℕ) (d : P.Desc κ) :
    PMF (QuadEncTape (P.Scalar κ d)) :=
  (PMF.uniformOfFintype _).bind fun r₀ =>
    (PMF.uniformOfFintype _).bind fun r₁ =>
      (PMF.uniformOfFintype _).map fun r₂ => ⟨r₀, r₁, r₂⟩

/-- Setup outputs the description and the master secret, which contains the public key. -/
def QuadScheme.setup {P : def_pairing} {κ u v : ℕ} (scheme : QuadScheme P κ u v) :
    PMF (Σ d, QuadMasterKey P κ d u v) :=
  (P.setup κ).bind fun d =>
    (quadSetupTapeLaw P κ d u v).map fun s => ⟨d, scheme.setupOnTape d s⟩

/-- Encrypt with exact uniform scalar draws over the field of the public description. -/
def QuadScheme.encrypt {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (scheme : QuadScheme P κ u v) (pk : QuadPublicKey P κ d u v)
    (z₁ : Fin u → P.Scalar κ d) (z₂ : Fin v → P.Scalar κ d) : PMF (QuadCiphertext P κ d u v) :=
  (quadEncTapeLaw P κ d).map (scheme.encryptOnTape pk z₁ z₂)

end Obfuscation

end
