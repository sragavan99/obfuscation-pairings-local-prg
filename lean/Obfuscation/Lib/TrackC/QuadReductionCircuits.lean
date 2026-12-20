module

public import Obfuscation.Lib.TrackC.QuadViewCircuits
public import Obfuscation.Lib.TrackC.QuadHybridLaws
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Obfuscation

open scoped Matrix

/-- Gate allowance per view computation before converting to circuit size. -/
def quadViewGateBound (P : def_pairing) (κ u v Q : ℕ) : ℕ :=
  200 * (Q + 1) * (u + v + 1) ^ 3 * quadProcessorUnit P κ

private theorem quadStackIndex_card (u v : ℕ) : Fintype.card (QuadStackIndex u v) = 2 * v + 2 * u := by
  simp
  omega

private theorem quadWidthProduct_le (u v : ℕ) : u * v ≤ (u + v + 1) ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The auxiliary sampler has supplied the two private rows and forms in scalar encoding. -/
structure QuadPrivateWires {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ} {src : α → def_bits n}
    (K : QuadProcessor P κ src) (u v Q a : ℕ) where
  out : (x : α) → QuadAuxData (K.Scalar x) u v Q a
  z₁ : ∀ i, K.ScalarComputes (fun x => (out x).z₁ i) 0
  z₂ : ∀ j, K.ScalarComputes (fun x => (out x).z₂ j) 0
  form : ∀ q i, K.ScalarComputes (fun x => (out x).forms q i) 0

namespace QuadProcessor

variable {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ} {src : α → def_bits n}
    (K : QuadProcessor P κ src) {u v Q a : ℕ} (F : QuadPrivateWires K u v Q a)

/-- The unshifted matrix-response relation is a two-term scalar dot product. -/
theorem scalarEncryptionRow {w : ℕ} {A : (x : α) → Matrix (Fin 2) (Fin w) (K.Scalar x)}
    {r : (x : α) → Fin 2 → K.Scalar x} {z : (x : α) → Fin w → K.Scalar x}
    (hA : ∀ i j, K.ScalarComputes (fun x => A x i j) (quadProcessorUnit P κ))
    (hr : ∀ i, K.ScalarComputes (fun x => r x i) (quadProcessorUnit P κ))
    (hz : ∀ j, K.ScalarComputes (fun x => z x j) 0) (j : Fin w) :
    K.ScalarComputes (fun x => ((r x ᵥ* A x) + z x) j) (9 * (quadProcessorUnit P κ)) := by
  have h := K.scalarAdd (K.scalarDot hr (fun i => hA i j)) (hz j)
  have he := h.eq_output (f' := fun x => P.encodeScalar κ (K.desc x) (((r x ᵥ* A x) + z x) j))
    (fun x => by simp only [Matrix.vecMul_apply_eq_sum, Pi.add_apply])
  exact he.budget (by simp only [Fintype.card_fin]; omega)

/-- Encode the identity-tensor stack times a public form, summing each group column. -/
theorem encodedFormProduct {pk : (x : α) → QuadPublicKey P κ (K.desc x) u v}
    {g : ℕ} (hg : (quadProcessorUnit P κ) ≤ g)
    (h₁ : ∀ i j, K.GroupComputes .two (fun x => (pk x).a₁Two i j) g)
    (h₂ : ∀ i j, K.GroupComputes .two (fun x => (pk x).a₂ i j) g)
    (q : Fin Q) (j : QuadStackIndex u v) :
    K.GroupComputes .two (fun x => quadEncodedHF (pk x) ((F.out x).forms q) j)
      (u * v * (g + 2 * (quadProcessorUnit P κ)) + (quadProcessorUnit P κ)) := by
  have hH (i : Fin u × Fin v) :
      K.GroupComputes .two (fun x => quadH (pk x).a₁Two (pk x).a₂ j i) g := by
    cases j with
    | inl j =>
      by_cases h : j.2 = i.2
      · simpa only [quadH, h, ↓reduceIte] using h₁ j.1 i.1
      · simpa only [quadH, h, ↓reduceIte] using (K.groupZero .two).budget hg
    | inr j =>
      by_cases h : j.1 = i.1
      · simpa only [quadH, h, ↓reduceIte] using h₂ j.2 i.2
      · simpa only [quadH, h, ↓reduceIte] using (K.groupZero .two).budget hg
  simpa only [quadEncodedHF, Fintype.card_prod, Fintype.card_fin, Nat.zero_add] using
    K.groupDot (F.form q) hH

/-- Bilinear evaluation with both rows available numerically, followed by bracketing. -/
theorem scalarPower (q : Fin Q) :
    K.GroupComputes .two
      (fun x => bracketElement P .two κ (K.desc x)
        (quadValue (F.out x).z₁ (F.out x).z₂ ((F.out x).forms q))) ((3 * (u * v) + 2) * (quadProcessorUnit P κ)) := by
  have h := K.bracket .two (K.scalarDot (fun i : Fin u × Fin v =>
    K.scalarMul (F.z₁ i.1) (F.z₂ i.2)) (F.form q))
  have h' := h.eq_output (f' := fun x => P.encode .two κ (K.desc x)
    (bracketElement P .two κ (K.desc x) (quadValue (F.out x).z₁ (F.out x).z₂ ((F.out x).forms q)))) 
    (fun x => rfl)
  refine h'.budget ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

end QuadProcessor

/-- The challenge fields and numerical coins for the first computational comparison. -/
structure QuadResponseWires {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ} {src : α → def_bits n}
    (K : QuadProcessor P κ src) (u v : ℕ) where
  a₀ : (x : α) → Matrix (Fin 2) (Fin 3) (K.Group .one x)
  c₀ : (x : α) → Fin 3 → K.Group .one x
  a₁ : (x : α) → Matrix (Fin 2) (Fin u) (K.Scalar x)
  a₂ : (x : α) → Matrix (Fin 2) (Fin v) (K.Scalar x)
  w₀ : (x : α) → Matrix (Fin 3) (QuadStackIndex u v) (K.Scalar x)
  r₁ : (x : α) → Fin 2 → K.Scalar x
  r₂ : (x : α) → Fin 2 → K.Scalar x
  readA₀ : ∀ i j, K.GroupComputes .one (fun x => a₀ x i j) 0
  readC₀ : ∀ i, K.GroupComputes .one (fun x => c₀ x i) 0
  drawA₁ : ∀ i j, K.ScalarComputes (fun x => a₁ x i j) (quadProcessorUnit P κ)
  drawA₂ : ∀ i j, K.ScalarComputes (fun x => a₂ x i j) (quadProcessorUnit P κ)
  drawW₀ : ∀ i j, K.ScalarComputes (fun x => w₀ x i j) (quadProcessorUnit P κ)
  drawR₁ : ∀ i, K.ScalarComputes (fun x => r₁ x i) (quadProcessorUnit P κ)
  drawR₂ : ∀ i, K.ScalarComputes (fun x => r₂ x i) (quadProcessorUnit P κ)

private theorem responseBudget (P : def_pairing) (κ u v Q : ℕ) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    (6 + 8 * u + 6 * v) * (16 * quadProcessorUnit P κ) +
      (Q * 3 * (((2 * v + 2 * u) * (5 * (u * v) + 4) + 1) * quadProcessorUnit P κ) +
        (3 + 3 * u + 3 * v) * (32 * quadProcessorUnit P κ)) ≤ quadViewGateBound P κ u v Q := by
  let M := u + v + 1
  let K := quadProcessorUnit P κ
  have hM : 7 ≤ M := by omega
  have hm : u * v ≤ M ^ 2 := quadWidthProduct_le u v
  have hWidth : 2 * v + 2 * u ≤ 2 * M := by omega
  have hkey : (2 * v + 2 * u) * (5 * (u * v) + 4) + 1 ≤ 11 * M ^ 3 := by
    calc
      _ ≤ (2 * M) * (5 * M ^ 2 + 4) + 1 := by gcongr
      _ ≤ 11 * M ^ 3 := by nlinarith
  have hpub : 6 + 8 * u + 6 * v ≤ 8 * M := by omega
  have hct : 3 + 3 * u + 3 * v = 3 * M := by omega
  change _ ≤ 200 * (Q + 1) * M ^ 3 * K
  rw [hct]
  calc
    _ ≤ (8 * M) * (16 * K) + (Q * 3 * ((11 * M ^ 3) * K) + (3 * M) * (32 * K)) := by gcongr
    _ = (224 * M + 33 * Q * M ^ 3) * K := by ring
    _ ≤ _ := by
      gcongr
      have hMd : 7 * M ≤ M ^ 3 := (Nat.mul_le_mul_right M hM).trans
        (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))
      calc
        _ ≤ 32 * M ^ 3 + 200 * Q * M ^ 3 :=
          Nat.add_le_add (show 224 * M ≤ 32 * M ^ 3 from by
            simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 32 hMd)
            (by gcongr; decide)
        _ ≤ _ := by ring_nf; omega

set_option maxHeartbeats 1400000 in
theorem quadResponseView_computes {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ}
    {src : α → def_bits n} (K : QuadProcessor P κ src) {u v Q a : ℕ}
    (F : QuadPrivateWires K u v Q a) (W : QuadResponseWires K u v)
    (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes src (fun x => quadResponseView (F.out x) (W.a₀ x) (W.c₀ x)
      (W.a₁ x) (W.a₂ x) (W.w₀ x) (W.r₁ x) (W.r₂ x)) (quadViewGateBound P κ u v Q) := by
  let U := quadProcessorUnit P κ
  let y₁ := fun x => W.r₁ x ᵥ* W.a₁ x + (F.out x).z₁
  let y₂ := fun x => W.r₂ x ᵥ* W.a₂ x + (F.out x).z₂
  let cross := fun x => Sum.elim (quadTensor (W.r₁ x) (F.out x).z₂) (quadTensor (y₁ x) (W.r₂ x))
  let pk : (x : α) → QuadPublicKey P κ (K.desc x) u v := fun x =>
    ⟨W.a₀ x, quadEncodedProduct (W.a₀ x) (W.w₀ x), def_bracket P .one κ (K.desc x) (W.a₁ x),
      def_bracket P .two κ (K.desc x) (W.a₁ x), def_bracket P .two κ (K.desc x) (W.a₂ x)⟩
  let ct : (x : α) → QuadCiphertext P κ (K.desc x) u v := fun x =>
    ⟨W.c₀ x, bracketElement P .one κ (K.desc x) ∘ y₁ x,
      fun i => (∑ j, W.w₀ x j i • W.c₀ x j) + bracketElement P .one κ (K.desc x) (cross x i),
      bracketElement P .two κ (K.desc x) ∘ y₂ x⟩
  let keys : (x : α) → Fin Q → QuadKeyColumn P κ (K.desc x) := fun x q =>
    quadMulGroupColumn (W.w₀ x) (quadEncodedHF (pk x) ((F.out x).forms q))
  have h1 (side : PairingSide) (i : Fin 2) (j : Fin u) :
      K.GroupComputes side (fun x => def_bracket P side κ (K.desc x) (W.a₁ x) i j) (3 * U) :=
    (K.bracket side (W.drawA₁ i j)).budget (by omega)
  have h2 (i : Fin 2) (j : Fin v) :
      K.GroupComputes .two (fun x => (pk x).a₂ i j) (3 * U) :=
    (K.bracket .two (W.drawA₂ i j)).budget (by omega)
  have hp : QuadComputes src (fun x => quadEncodePublicKey (pk x))
      ((6 + 8 * u + 6 * v) * (16 * U)) := by
    apply K.encodePublicKey
    · intro i j
      exact (W.readA₀ i j).budget (Nat.zero_le _)
    · intro i j
      dsimp only [pk, quadEncodedProduct]
      exact (K.groupDot (fun k => W.drawW₀ k j) (W.readA₀ i)).budget
        (by simp only [Fintype.card_fin]; omega)
    · exact fun i j => (h1 .one i j).budget (by omega)
    · exact fun i j => (h1 .two i j).budget (by omega)
    · exact fun i j => (h2 i j).budget (by omega)
  have hy1 := K.scalarEncryptionRow W.drawA₁ W.drawR₁ F.z₁
  have hy2 := K.scalarEncryptionRow W.drawA₂ W.drawR₂ F.z₂
  have hx (i : QuadStackIndex u v) : K.ScalarComputes (fun x => cross x i) (11 * U) := by
    rcases i with ⟨i, j⟩ | ⟨i, j⟩
    · exact (K.scalarMul (W.drawR₁ i) (F.z₂ j)).budget (by omega)
    · exact (K.scalarMul (hy1 i) (W.drawR₂ j)).budget (by omega)
  have ht : QuadComputes src (fun x => quadEncodeCiphertext (ct x))
      ((3 + 3 * u + 3 * v) * (32 * U)) := by
    apply K.encodeCiphertext
    · exact fun i => (W.readC₀ i).budget (Nat.zero_le _)
    · exact fun i => (K.bracket .one (hy1 i)).budget (by omega)
    · intro i
      have h := K.groupDot (fun j => W.drawW₀ j i) W.readC₀
      exact (K.groupAdd h (K.bracket .one (hx i))).budget (by simp only [Fintype.card_fin]; omega)
    · exact fun i => (K.bracket .two (hy2 i)).budget (by omega)
  have hk (q : Fin Q) (i : Fin 3) :
      K.GroupComputes .two (fun x => keys x q i) (((2 * v + 2 * u) * (5 * (u * v) + 4) + 1) * U) := by
    have hf := K.encodedFormProduct F (pk := pk) (g := 3 * U) (by omega) (h1 .two) h2 q
    have h := K.groupDot (W.drawW₀ i) hf
    refine h.budget ?_
    rw [quadStackIndex_card]
    dsimp only [U]
    ring_nf
    omega
  exact (K.encodeView hp hk ht).budget (responseBudget P κ u v Q hu hv)

/-- Common numerical arrays sampled after the first comparison. -/
structure QuadStackWires {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ} {src : α → def_bits n}
    (K : QuadProcessor P κ src) (u v : ℕ) where
  a₀ : (x : α) → Matrix (Fin 2) (Fin 3) (K.Scalar x)
  c₀ : (x : α) → Fin 3 → K.Scalar x
  prod' : (x : α) → Matrix (Fin 2) (QuadStackIndex u v) (K.Scalar x)
  y₀ : (x : α) → QuadStackIndex u v → K.Scalar x
  drawA₀ : ∀ i j, K.ScalarComputes (fun x => a₀ x i j) (quadProcessorUnit P κ)
  drawC₀ : ∀ i, K.ScalarComputes (fun x => c₀ x i) (quadProcessorUnit P κ)
  drawProd : ∀ i j, K.ScalarComputes (fun x => prod' x i j) (quadProcessorUnit P κ)
  drawY₀ : ∀ i, K.ScalarComputes (fun x => y₀ x i) (quadProcessorUnit P κ)

/-- Evaluate the simulator's key computation given its numerical rows and the encoded
inputs. The tensor product and the private scalar power are elements of the second group. -/
def quadHybridGroupView {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d)
    (prod' : Matrix (Fin 2) (QuadStackIndex u v) (P.Scalar κ d))
    (y₀ : QuadStackIndex u v → P.Scalar κ d)
    (a₁One : Matrix (Fin 2) (Fin u) (P.Carrier .one κ d))
    (a₁Two : Matrix (Fin 2) (Fin u) (P.Carrier .two κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Carrier .two κ d))
    (y₁ : Fin u → P.Carrier .one κ d) (y₂ : Fin v → P.Carrier .two κ d)
    (tensorValue : Fin Q → P.Carrier .two κ d) : def_bits (quadViewLength P κ u v Q) :=
  let J := quadSimStack a₀ c₀
  if J.det = 0 then quadDummyView P κ u v Q else
    let pk : QuadPublicKey P κ d u v :=
      ⟨def_bracket P .one κ d a₀, def_bracket P .one κ d prod', a₁One, a₁Two, a₂⟩
    let ct : QuadCiphertext P κ d u v :=
      ⟨bracketElement P .one κ d ∘ c₀, y₁, bracketElement P .one κ d ∘ y₀, y₂⟩
    let key := fun q => quadKeyWithTensor J pk prod' y₀ (out.forms q) (tensorValue q)
      (bracketElement P .two κ d (quadValue out.z₁ out.z₂ (out.forms q)))
    quadEncodeView pk key ct

private theorem quadViewLength_le (P : def_pairing) (κ u v Q : ℕ) :
    quadViewLength P κ u v Q ≤ (11 * (u + v + 1) + 3 * Q) * quadProcessorUnit P κ := by
  let g := P.gateBound κ
  have hl (s : PairingSide) := (ports_le_circuitSize (P.operations κ s).zero).trans
    (P.operations κ s).zeroSize
  have hd : P.descriptionLength κ ≤ g := (Nat.le_add_right _ _).trans (hl .one)
  have h₁ : P.elementLength .one κ ≤ g := (Nat.le_add_left _ _).trans (hl .one)
  have h₂ : P.elementLength .two κ ≤ g := (Nat.le_add_left _ _).trans (hl .two)
  calc
    _ ≤ g + (((2 * 3) * g) + ((2 * (2 * v + 2 * u)) * g) + ((2 * u) * g) +
      ((2 * u) * g) + ((2 * v) * g)) +
      (((Q * 3) * g) + (3 * g + (u * g + ((2 * v + 2 * u) * g + v * g)))) := by
        simp only [quadViewLength, quadPublicKeyLength, quadCiphertextLength, groupMatrixLength]
        have hdesc := Nat.add_le_add hd (Nat.add_le_add (Nat.mul_le_mul_left (2 * 3) h₁)
          (Nat.add_le_add (Nat.mul_le_mul_left (2 * (2 * v + 2 * u)) h₁)
            (Nat.add_le_add (Nat.mul_le_mul_left (2 * u) h₁)
              (Nat.add_le_add (Nat.mul_le_mul_left (2 * u) h₂) (Nat.mul_le_mul_left (2 * v) h₂)))))
        have hrest := Nat.add_le_add (Nat.mul_le_mul_left (Q * 3) h₂)
          (Nat.add_le_add (Nat.mul_le_mul_left 3 h₁) (Nat.add_le_add (Nat.mul_le_mul_left u h₁)
            (Nat.add_le_add (Nat.mul_le_mul_left (2 * v + 2 * u) h₁) (Nat.mul_le_mul_left v h₂))))
        exact (Nat.add_le_add hdesc hrest).trans_eq (by ring)
    _ = (10 + 11 * u + 9 * v + 3 * Q) * g := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)

private theorem hybridViewBudget (P : def_pairing) (κ u v Q : ℕ) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    31 * quadProcessorUnit P κ +
      ((6 + 8 * u + 6 * v) * (3 * quadProcessorUnit P κ) +
        (Q * 3 * ((3 * ((2 * v + 2 * u) * (5 * (u * v) + 4)) + 60 * (u * v) + 250) *
          quadProcessorUnit P κ) + (3 + 3 * u + 3 * v) * (11 * quadProcessorUnit P κ))) +
      4 * quadViewLength P κ u v Q ≤ quadViewGateBound P κ u v Q := by
  let M := u + v + 1
  let U := quadProcessorUnit P κ
  have hM : 7 ≤ M := by omega
  have hm : u * v ≤ M ^ 2 := quadWidthProduct_le u v
  have hw : 2 * v + 2 * u ≤ 2 * M := by omega
  have he : 6 + 8 * u + 6 * v ≤ 8 * M := by omega
  have hc : 3 + 3 * u + 3 * v = 3 * M := by omega
  have key : 3 * ((2 * v + 2 * u) * (5 * (u * v) + 4)) + 60 * (u * v) + 250 ≤ 42 * M ^ 3 := by
    calc
      _ ≤ 3 * ((2 * M) * (5 * M ^ 2 + 4)) + 60 * M ^ 2 + 250 := by gcongr
      _ ≤ _ := by nlinarith
  have hpow : 7 * M ≤ M ^ 3 := (Nat.mul_le_mul_right M hM).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have hpos : 1 ≤ M ^ 3 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  change _ ≤ 200 * (Q + 1) * M ^ 3 * U
  rw [hc]
  calc
    _ ≤ 31 * U +
      ((8 * M) * (3 * U) + (Q * 3 * (42 * M ^ 3 * U) + (3 * M) * (11 * U))) +
        4 * ((11 * M + 3 * Q) * U) := by gcongr; exact quadViewLength_le P κ u v Q
    _ = (31 + 101 * M + 126 * Q * M ^ 3 + 12 * Q) * U := by ring
    _ ≤ _ := by
      gcongr
      have hQ : Q ≤ Q * M ^ 3 := by simpa using Nat.mul_le_mul_left Q hpos
      have hb : 101 * M ≤ 15 * M ^ 3 := by omega
      have hh : 12 * Q ≤ 12 * (Q * M ^ 3) := Nat.mul_le_mul_left _ hQ
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega

set_option maxHeartbeats 1400000 in
theorem quadHybridGroupView_computes {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ}
    {src : α → def_bits n} (K : QuadProcessor P κ src) {u v Q a : ℕ}
    (F : QuadPrivateWires K u v Q a) (W : QuadStackWires K u v) (hu : 3 ≤ u) (hv : 3 ≤ v)
    {a₁One : (x : α) → Matrix (Fin 2) (Fin u) (K.Group .one x)}
    {a₁Two : (x : α) → Matrix (Fin 2) (Fin u) (K.Group .two x)}
    {a₂ : (x : α) → Matrix (Fin 2) (Fin v) (K.Group .two x)}
    {y₁ : (x : α) → Fin u → K.Group .one x} {y₂ : (x : α) → Fin v → K.Group .two x}
    {tensor : (x : α) → Fin Q → K.Group .two x}
    (h₁One : ∀ i j, K.GroupComputes .one (fun x => a₁One x i j) (3 * quadProcessorUnit P κ))
    (h₁Two : ∀ i j, K.GroupComputes .two (fun x => a₁Two x i j) (3 * quadProcessorUnit P κ))
    (h₂ : ∀ i j, K.GroupComputes .two (fun x => a₂ x i j) (3 * quadProcessorUnit P κ))
    (hY₁ : ∀ i, K.GroupComputes .one (fun x => y₁ x i) (11 * quadProcessorUnit P κ))
    (hY₂ : ∀ i, K.GroupComputes .two (fun x => y₂ x i) (11 * quadProcessorUnit P κ))
    (hTensor : ∀ q, K.GroupComputes .two (fun x => tensor x q) ((16 * (u * v) + 1) * quadProcessorUnit P κ)) :
    QuadComputes src (fun x => quadHybridGroupView (F.out x) (W.a₀ x) (W.c₀ x) (W.prod' x) (W.y₀ x)
      (a₁One x) (a₁Two x) (a₂ x) (y₁ x) (y₂ x) (tensor x)) (quadViewGateBound P κ u v Q) := by
  let U := quadProcessorUnit P κ
  let J := fun x => quadSimStack (W.a₀ x) (W.c₀ x)
  let pk : (x : α) → QuadPublicKey P κ (K.desc x) u v := fun x =>
    ⟨def_bracket P .one κ (K.desc x) (W.a₀ x), def_bracket P .one κ (K.desc x) (W.prod' x),
      a₁One x, a₁Two x, a₂ x⟩
  let ct : (x : α) → QuadCiphertext P κ (K.desc x) u v := fun x =>
    ⟨bracketElement P .one κ (K.desc x) ∘ W.c₀ x, y₁ x,
      bracketElement P .one κ (K.desc x) ∘ W.y₀ x, y₂ x⟩
  let keys : (x : α) → Fin Q → QuadKeyColumn P κ (K.desc x) := fun x q =>
    quadKeyWithTensor (J x) (pk x) (W.prod' x) (W.y₀ x) ((F.out x).forms q) (tensor x q)
      (bracketElement P .two κ (K.desc x) (quadValue (F.out x).z₁ (F.out x).z₂ ((F.out x).forms q)))
  have hJ (i j : Fin 3) : K.ScalarComputes (fun x => J x i j) U := by
    refine Fin.addCases (m := 2) (n := 1) (fun k => ?_) (fun k => ?_) i
    · simpa only [J, quadSimStack, Fin.append_left] using W.drawA₀ k j
    · simpa only [J, quadSimStack, Fin.append_right] using W.drawC₀ j
  have hSing : QuadComputes src (fun x (_ : Fin 1) => decide ((J x).det = 0)) (31 * U) :=
    (K.isZero (K.determinant hJ)).budget (by omega)
  have hp : QuadComputes src (fun x => quadEncodePublicKey (pk x))
      ((6 + 8 * u + 6 * v) * (3 * U)) := by
    exact K.encodePublicKey (fun i j => (K.bracket .one (W.drawA₀ i j)).budget (by omega))
      (fun i j => (K.bracket .one (W.drawProd i j)).budget (by omega)) h₁One h₁Two h₂
  have ht : QuadComputes src (fun x => quadEncodeCiphertext (ct x))
      ((3 + 3 * u + 3 * v) * (11 * U)) := by
    exact K.encodeCiphertext (fun i => (K.bracket .one (W.drawC₀ i)).budget (by omega))
      hY₁ (fun i => (K.bracket .one (W.drawY₀ i)).budget (by omega)) hY₂
  have hk (q : Fin Q) (i : Fin 3) : K.GroupComputes .two (fun x => keys x q i)
      ((3 * ((2 * v + 2 * u) * (5 * (u * v) + 4)) + 60 * (u * v) + 250) * U) := by
    let hf := fun x => quadEncodedHF (pk x) ((F.out x).forms q)
    let top := fun x => quadMulGroupColumn (W.prod' x) (hf x)
    let power := fun x => bracketElement P .two κ (K.desc x)
      (quadValue (F.out x).z₁ (F.out x).z₂ ((F.out x).forms q))
    let bottom := fun x => (∑ i, W.y₀ x i • hf x i) - tensor x q + power x
    have hF (j : QuadStackIndex u v) :
        K.GroupComputes .two (fun x => hf x j) ((5 * (u * v) + 1) * U) := by
      refine (K.encodedFormProduct F (pk := pk) (g := 3 * U) (by omega) h₁Two h₂ q j).budget ?_
      dsimp only [U]
      ring_nf
      omega
    let dotCost := ((2 * v + 2 * u) * (5 * (u * v) + 4) + 1) * U
    have htop (j : Fin 2) : K.GroupComputes .two (fun x => top x j) dotCost := by
      refine (K.groupDot (W.drawProd j) hF).budget ?_
      rw [quadStackIndex_card]
      dsimp only [dotCost, U]
      ring_nf
      omega
    have hbefore : K.GroupComputes .two (fun x => ∑ j, W.y₀ x j • hf x j) dotCost := by
      refine (K.groupDot W.drawY₀ hF).budget ?_
      rw [quadStackIndex_card]
      dsimp only [dotCost, U]
      ring_nf
      omega
    let rowCost := ((2 * v + 2 * u) * (5 * (u * v) + 4) + 20 * (u * v) + 10) * U
    have hbot : K.GroupComputes .two bottom rowCost := by
      have h := K.groupAdd (K.groupAdd hbefore (K.groupNeg (hTensor q))) (K.scalarPower F q)
      have he := h.eq_output (f' := fun x => P.encode .two κ (K.desc x) (bottom x))
        (fun x => by simp only [bottom, power, sub_eq_add_neg])
      refine he.budget ?_
      dsimp only [rowCost, dotCost, U]
      ring_nf
      omega
    have hcolumn (j : Fin 3) : K.GroupComputes .two
        (fun x => Fin.append (top x) (fun _ : Fin 1 => bottom x) j) rowCost := by
      refine Fin.addCases (m := 2) (n := 1) (fun k => ?_) (fun k => ?_) j
      · simp only [Fin.append_left]
        exact (htop k).budget (by dsimp only [rowCost, dotCost]; gcongr <;> omega)
      · simpa only [Fin.append_right] using hbot
    have hcoeff (j : Fin 3) : K.ScalarComputes (fun x => (J x)⁻¹ i j) (71 * U) :=
      (K.matrixInverse hJ i j).budget (by omega)
    have h := K.groupDot hcoeff hcolumn
    refine h.budget ?_
    simp only [Fintype.card_fin]
    dsimp only [rowCost, U]
    ring_nf
    omega
  have hview := K.encodeView hp hk ht
  have h := hSing.mux (QuadComputes.zero (src := src)) hview
  have he := h.eq_output (f' := fun x => quadHybridGroupView (F.out x) (W.a₀ x) (W.c₀ x)
      (W.prod' x) (W.y₀ x) (a₁One x) (a₁Two x) (a₂ x) (y₁ x) (y₂ x) (tensor x))
    (fun x => by simp only [quadHybridGroupView, J, decide_eq_true_eq]; rfl)
  simpa only [Nat.add_zero] using he.budget
    (by simpa only [Nat.add_zero] using hybridViewBudget P κ u v Q hu hv)

end Obfuscation

end
