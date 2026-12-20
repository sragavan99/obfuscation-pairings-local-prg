module

public import Obfuscation.Defs.Quad
public import Obfuscation.Defs.QuadBilateral

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability
open scoped NNReal

/-- Serialize fixed-width fields in increasing vector order. -/
def quadEncodeVector {E : Type} {n b : ℕ} (encode : E → def_bits b) (x : Fin n → E) :
    def_bits (n * b) :=
  fun k =>
    let (i, j) := finProdFinEquiv.symm k
    encode (x i) j

abbrev quadPublicKeyLength (P : def_pairing) (κ u v : ℕ) : ℕ :=
  P.descriptionLength κ +
    (groupMatrixLength P κ .one 2 3 +
      (groupMatrixLength P κ .one 2 (2 * v + 2 * u) +
        (groupMatrixLength P κ .one 2 u +
          (groupMatrixLength P κ .two 2 u + groupMatrixLength P κ .two 2 v))))

abbrev quadCiphertextLength (P : def_pairing) (κ u v : ℕ) : ℕ :=
  3 * P.elementLength .one κ +
    (u * P.elementLength .one κ +
      ((2 * v + 2 * u) * P.elementLength .one κ + v * P.elementLength .two κ))

abbrev quadViewLength (P : def_pairing) (κ u v Q : ℕ) : ℕ :=
  quadPublicKeyLength P κ u v +
    (groupMatrixLength P κ .two Q 3 + quadCiphertextLength P κ u v)

/-- The description and the five public arrays, in source order. -/
def quadEncodePublicKey {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (pk : QuadPublicKey P κ d u v) : def_bits (quadPublicKeyLength P κ u v) :=
  bitsAppend (P.encodeDesc κ d) (bitsAppend
    (encodeGroupMatrix P κ .one d pk.a₀) (bitsAppend
      (encodeGroupMatrix P κ .one d (fun i j => pk.a₀w₀ i ((quadStackIndexEquiv u v).symm j)))
      (bitsAppend (encodeGroupMatrix P κ .one d pk.a₁One) (bitsAppend
        (encodeGroupMatrix P κ .two d pk.a₁Two) (encodeGroupMatrix P κ .two d pk.a₂)))))

/-- The four ciphertext vectors, in source order. -/
def quadEncodeCiphertext {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (ct : QuadCiphertext P κ d u v) : def_bits (quadCiphertextLength P κ u v) :=
  bitsAppend (quadEncodeVector (P.encode .one κ d) ct.c₀) (bitsAppend
    (quadEncodeVector (P.encode .one κ d) ct.y₁) (bitsAppend
      (quadEncodeVector (P.encode .one κ d) (ct.y₀ ∘ (quadStackIndexEquiv u v).symm))
      (quadEncodeVector (P.encode .two κ d) ct.y₂)))

/-- The encoded public key, the list of `Q` three-entry columns, and the ciphertext. -/
def quadEncodeView {P : def_pairing} {κ u v Q : ℕ} {d : P.Desc κ}
    (pk : QuadPublicKey P κ d u v) (keys : Fin Q → QuadKeyColumn P κ d)
    (ct : QuadCiphertext P κ d u v) : def_bits (quadViewLength P κ u v Q) :=
  bitsAppend (quadEncodePublicKey pk)
    (bitsAppend (encodeGroupMatrix P κ .two d keys) (quadEncodeCiphertext ct))

/-- The designated dummy word for the simulator at the declared dimensions. -/
def quadDummyView (P : def_pairing) (κ u v Q : ℕ) : def_bits (quadViewLength P κ u v Q) :=
  fun _ => false

/-- The three-row stack used for the singularity test. -/
def quadSimStack {R : Type} (a₀ : Matrix (Fin 2) (Fin 3) R) (c₀ : Fin 3 → R) :
    Matrix (Fin 3) (Fin 3) R :=
  fun i j => Fin.append (fun k => a₀ k j) (fun _ : Fin 1 => c₀ j) i

/-- The key column with `h = [μ_F]₂` supplied as a group element. -/
def quadSimKey {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (J : Matrix (Fin 3) (Fin 3) (P.Scalar κ d)) (pk : QuadPublicKey P κ d u v)
    (prod' : Matrix (Fin 2) (QuadStackIndex u v) (P.Scalar κ d))
    (y₀ : QuadStackIndex u v → P.Scalar κ d) (y₁ : Fin u → P.Scalar κ d)
    (y₂ : Fin v → P.Scalar κ d) (f : QuadForm (P.Scalar κ d) u v)
    (h : P.Carrier .two κ d) : QuadKeyColumn P κ d :=
  let hf := quadEncodedHF pk f
  let top := quadMulGroupColumn prod' hf
  let bottom := (∑ i, y₀ i • hf i) - bracketElement P .two κ d (quadValue y₁ y₂ f) + h
  quadMulGroupColumn J⁻¹ (Fin.append top (fun _ : Fin 1 => bottom))

/-- Simulator conditional on the first three rows. Its singular branch is a fixed word. -/
def quadSimGivenStack (P : def_pairing) (κ u v Q : ℕ) (d : P.Desc κ)
    (forms : Fin Q → QuadForm (P.Scalar κ d) u v) (powers : Fin Q → P.Carrier .two κ d)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d) :
    BitLaw (quadViewLength P κ u v Q) :=
  let J := quadSimStack a₀ c₀
  if J.det = 0 then PMF.pure (quadDummyView P κ u v Q)
  else
    (PMF.uniformOfFintype _).bind fun prod' =>
      (PMF.uniformOfFintype _).bind fun y₀ =>
        (PMF.uniformOfFintype _).bind fun a₁ =>
          (PMF.uniformOfFintype _).bind fun a₂ =>
            (PMF.uniformOfFintype _).bind fun y₁ =>
              (PMF.uniformOfFintype _).map fun y₂ =>
                let pk : QuadPublicKey P κ d u v :=
                  ⟨def_bracket P .one κ d a₀, def_bracket P .one κ d prod',
                    def_bracket P .one κ d a₁, def_bracket P .two κ d a₁,
                    def_bracket P .two κ d a₂⟩
                let keys := fun j => quadSimKey J pk prod' y₀ y₁ y₂ (forms j) (powers j)
                let ct : QuadCiphertext P κ d u v :=
                  ⟨bracketElement P .one κ d ∘ c₀, bracketElement P .one κ d ∘ y₁,
                    bracketElement P .one κ d ∘ y₀, bracketElement P .two κ d ∘ y₂⟩
                quadEncodeView pk keys ct

/-- `def:quad-sim` samples the public key, all key columns, and the ciphertext from the
public description, the forms, and one power in the second source group per form. -/
def def_quad_sim (P : def_pairing) (κ u v Q : ℕ) (d : P.Desc κ)
    (forms : Fin Q → QuadForm (P.Scalar κ d) u v) (powers : Fin Q → P.Carrier .two κ d) :
    BitLaw (quadViewLength P κ u v Q) :=
  (PMF.uniformOfFintype _).bind fun a₀ =>
    (PMF.uniformOfFintype _).bind fun c₀ => quadSimGivenStack P κ u v Q d forms powers a₀ c₀

/-- Auxiliary output before the quadratic instance is sampled. -/
structure QuadAuxData (R : Type) (u v Q a : ℕ) where
  data : def_bits a
  z₁ : Fin u → R
  z₂ : Fin v → R
  forms : Fin Q → QuadForm R u v

abbrev quadFormsLength (P : def_pairing) (κ u v Q : ℕ) : ℕ :=
  (Q * (u * v)) * P.scalarLength κ

abbrev quadAuxLength (P : def_pairing) (κ u v Q a : ℕ) : ℕ :=
  a + (u * P.scalarLength κ + (v * P.scalarLength κ + quadFormsLength P κ u v Q))

/-- Serialize the numeric coefficients in increasing form and tensor order. -/
def quadEncodeForms (P : def_pairing) (κ u v Q : ℕ) (d : P.Desc κ)
    (forms : Fin Q → QuadForm (P.Scalar κ d) u v) : def_bits (quadFormsLength P κ u v Q) :=
  quadEncodeVector (P.encodeScalar κ d) fun i =>
    let (q, ij) := finProdFinEquiv.symm i
    forms q (finProdFinEquiv.symm ij)

/-- Encoding of the auxiliary output, including the private rows and the public forms. -/
def quadEncodeAuxData {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a) : def_bits (quadAuxLength P κ u v Q a) :=
  bitsAppend out.data (bitsAppend (quadEncodeVector (P.encodeScalar κ d) out.z₁)
    (bitsAppend (quadEncodeVector (P.encodeScalar κ d) out.z₂)
      (quadEncodeForms P κ u v Q d out.forms)))

/-- For each fixed auxiliary coin, the output is generated from the group description by a
Boolean circuit of circuit size at most `c_aux`. The law of the coin is supplied separately. -/
structure QuadAux (P : def_pairing) (κ u v Q a c_aux : ℕ) (Ω : Type) where
  output : (d : P.Desc κ) → Ω → QuadAuxData (P.Scalar κ d) u v Q a
  circuit : Ω → def_circuit (P.descriptionLength κ) (quadAuxLength P κ u v Q a)
  correct : ∀ d ∈ (P.setup κ).support, ∀ ω,
    evalCircuit (circuit ω) (P.encodeDesc κ d) = quadEncodeAuxData (output d ω)
  size_le : ∀ ω, circuitSize (circuit ω) ≤ c_aux

abbrev quadInstanceLength (P : def_pairing) (κ u v Q a : ℕ) : ℕ :=
  P.descriptionLength κ + (a + (quadFormsLength P κ u v Q + quadViewLength P κ u v Q))

/-- The public description, auxiliary word and forms prefix the instance view in both games. -/
def quadPrefixView {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a) (view : def_bits (quadViewLength P κ u v Q)) :
    def_bits (quadInstanceLength P κ u v Q a) :=
  bitsAppend (P.encodeDesc κ d) (bitsAppend out.data
    (bitsAppend (quadEncodeForms P κ u v Q d out.forms) view))

/-- Joint distribution of public auxiliary data, the forms, and the honest instance. -/
def quadRealLaw {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) :
    BitLaw (quadInstanceLength P κ u v Q a) :=
  (P.setup κ).bind fun d => coins.bind fun ω =>
    let out := aux.output d ω
    let scheme := def_quad_scheme P κ u v
    (quadSetupTapeLaw P κ d u v).bind fun s =>
      let msk := scheme.setupOnTape d s
      let keys := fun j => scheme.key msk (out.forms j)
      (scheme.encrypt msk.publicKey out.z₁ out.z₂).map fun ct =>
        quadPrefixView out (quadEncodeView msk.publicKey keys ct)

/-- Joint ideal law. Only the powers of the bilinear evaluations reach the simulator. -/
def quadIdealLaw {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) :
    BitLaw (quadInstanceLength P κ u v Q a) :=
  (P.setup κ).bind fun d => coins.bind fun ω =>
    let out := aux.output d ω
    let powers := fun j => bracketElement P .two κ d (quadValue out.z₁ out.z₂ (out.forms j))
    (def_quad_sim P κ u v Q d out.forms powers).map (quadPrefixView out)

/-- The least prime order on the support of setup at the chosen index. -/
def quadMinOrder (P : def_pairing) (κ : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ q, ∃ d ∈ (P.setup κ).support, P.order κ d = q from by
    obtain ⟨d, hd⟩ := (P.setup κ).support_nonempty
    exact ⟨P.order κ d, d, hd, rfl⟩)

/-- The single singular-stack charge of tape1 §5.1, step 2. -/
def quadSingularSlack (P : def_pairing) (κ : ℕ) : ℝ≥0 :=
  1 / ((quadMinOrder P κ : ℝ≥0) - 1)

/-- The two rank-event charges of one width change. -/
def quadWidthSlack (P : def_pairing) (κ : ℕ) : ℝ≥0 :=
  2 / ((quadMinOrder P κ : ℝ≥0) - 1)

/-- The three comparisons in order, including the abort and the two width changes. -/
def quadInstanceGap (P : def_pairing) (κ : ℕ) (eps₁ eps₂ eps₃ : ℝ≥0) : ℝ≥0 :=
  eps₁ + quadSingularSlack P κ + (eps₂ + quadWidthSlack P κ) + (eps₃ + quadWidthSlack P κ)

/-- Circuit-size overhead per substitution of the quadratic instance. Covers field
arithmetic (including the inverse of the numerical three-by-three stack), group
operations, fixed-coin draws over the order read from `Γ`, and serialization. -/
def c_quad (P : def_pairing) (κ u v Q : ℕ) : ℕ :=
  P.descriptionLength κ + quadFormsLength P κ u v Q + quadViewLength P κ u v Q +
    bilateralRowLength P κ (max 3 (max u v)) +
    1024 * (Q + 1) * (u + v + 1) ^ 3 * (P.gateBound κ + 1024 * (P.scalarLength κ + 1) ^ 4)

/-- The overhead allowance for obtaining all three premises from the width-three row game,
in addition to the instance processing and auxiliary circuits. -/
def c_quad_bilateral (P : def_pairing) (κ u v : ℕ) : ℕ :=
  max (c_bilateral_width P κ u) (c_bilateral_width P κ v) + c_bilateral_projection P κ 3

end Obfuscation

end
