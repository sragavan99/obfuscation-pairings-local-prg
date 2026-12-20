module

public import Obfuscation.Lib.TrackC.QuadProcessor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Obfuscation

open scoped Matrix

namespace QuadProcessor

variable {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ} {src : α → def_bits n}
    (K : QuadProcessor P κ src)

theorem groupVector {s : PairingSide} {m c : ℕ} {V : (x : α) → Fin m → K.Group s x}
    (hV : ∀ i, K.GroupComputes s (fun x => V x i) c) :
    QuadComputes src (fun x => quadEncodeVector (P.encode s κ (K.desc x)) (V x)) (m * c) := by
  change QuadComputes src
    (fun x j => P.encode s κ (K.desc x) (V x (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2)
    (m * c)
  simpa only [Fintype.card_fin] using QuadComputes.family_uniform
    (fun i x => P.encode s κ (K.desc x) (V x i)) finProdFinEquiv.symm hV

theorem groupMatrix {s : PairingSide} {l m c : ℕ}
    {A : (x : α) → Matrix (Fin l) (Fin m) (K.Group s x)}
    (hA : ∀ i j, K.GroupComputes s (fun x => A x i j) c) :
    QuadComputes src (fun x => encodeGroupMatrix P κ s (K.desc x) (A x)) (l * m * c) := by
  change QuadComputes src
    (fun x j => P.encode s κ (K.desc x)
      (A x (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2)
      (finProdFinEquiv.symm j).2) (l * m * c)
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    QuadComputes.family_uniform (fun ij : Fin l × Fin m => fun x => P.encode s κ (K.desc x)
      (A x ij.1 ij.2))
      (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2))
      (fun ij => hA ij.1 ij.2)

theorem groupDot {ι : Type} [Fintype ι] {s : PairingSide} {cA cB : ℕ}
    {A : (x : α) → ι → K.Scalar x} {B : (x : α) → ι → K.Group s x}
    (hA : ∀ i, K.ScalarComputes (fun x => A x i) cA)
    (hB : ∀ i, K.GroupComputes s (fun x => B x i) cB) :
    K.GroupComputes s (fun x => ∑ i, A x i • B x i)
      (Fintype.card ι * (cA + cB + 2 * quadProcessorUnit P κ) + quadProcessorUnit P κ) := by
  simpa only [Nat.add_assoc, two_mul] using
    K.groupSum (fun i => K.groupSmul (hA i) (hB i))

theorem scalarDot {ι : Type} [Fintype ι] {cA cB : ℕ}
    {A B : (x : α) → ι → K.Scalar x}
    (hA : ∀ i, K.ScalarComputes (fun x => A x i) cA)
    (hB : ∀ i, K.ScalarComputes (fun x => B x i) cB) :
    K.ScalarComputes (fun x => ∑ i, A x i * B x i)
      (Fintype.card ι * (cA + cB + 2 * quadProcessorUnit P κ)) := by
  simpa only [Nat.add_assoc, two_mul] using K.scalarSum (fun i => K.scalarMul (hA i) (hB i))

theorem encodePublicKey {u v c : ℕ} {pk : (x : α) → QuadPublicKey P κ (K.desc x) u v}
    (h₀ : ∀ i j, K.GroupComputes .one (fun x => (pk x).a₀ i j) c)
    (hprod : ∀ i j, K.GroupComputes .one (fun x => (pk x).a₀w₀ i j) c)
    (h₁ : ∀ i j, K.GroupComputes .one (fun x => (pk x).a₁One i j) c)
    (h₁' : ∀ i j, K.GroupComputes .two (fun x => (pk x).a₁Two i j) c)
    (h₂ : ∀ i j, K.GroupComputes .two (fun x => (pk x).a₂ i j) c) :
    QuadComputes src (fun x => quadEncodePublicKey (pk x)) ((6 + 8 * u + 6 * v) * c) := by
  have hp := K.groupMatrix (fun i j => hprod i ((quadStackIndexEquiv u v).symm j))
  have h := K.readDesc.append ((K.groupMatrix h₀).append
    (hp.append ((K.groupMatrix h₁).append ((K.groupMatrix h₁').append (K.groupMatrix h₂)))))
  convert h using 1
  · rfl
  · ring

theorem encodeCiphertext {u v c : ℕ} {ct : (x : α) → QuadCiphertext P κ (K.desc x) u v}
    (h₀ : ∀ i, K.GroupComputes .one (fun x => (ct x).c₀ i) c)
    (h₁ : ∀ i, K.GroupComputes .one (fun x => (ct x).y₁ i) c)
    (hy : ∀ i, K.GroupComputes .one (fun x => (ct x).y₀ i) c)
    (h₂ : ∀ i, K.GroupComputes .two (fun x => (ct x).y₂ i) c) :
    QuadComputes src (fun x => quadEncodeCiphertext (ct x)) ((3 + 3 * u + 3 * v) * c) := by
  have h := (K.groupVector h₀).append ((K.groupVector h₁).append
    ((K.groupVector (fun i => hy ((quadStackIndexEquiv u v).symm i))).append (K.groupVector h₂)))
  convert h using 1
  · rfl
  · ring

theorem encodeView {u v Q publicCost keyCost ciphertextCost : ℕ}
    {pk : (x : α) → QuadPublicKey P κ (K.desc x) u v}
    {ct : (x : α) → QuadCiphertext P κ (K.desc x) u v}
    {keys : (x : α) → Fin Q → QuadKeyColumn P κ (K.desc x)}
    (hp : QuadComputes src (fun x => quadEncodePublicKey (pk x)) publicCost)
    (hk : ∀ i j, K.GroupComputes .two (fun x => keys x i j) keyCost)
    (ht : QuadComputes src (fun x => quadEncodeCiphertext (ct x)) ciphertextCost) :
    QuadComputes src (fun x => quadEncodeView (pk x) (keys x) (ct x))
      (publicCost + (Q * 3 * keyCost + ciphertextCost)) :=
  hp.append ((K.groupMatrix hk).append ht)

theorem encodePrefix {u v Q a c : ℕ} {out : (x : α) → QuadAuxData (K.Scalar x) u v Q a}
    {view : α → def_bits (quadViewLength P κ u v Q)}
    (hd : QuadComputes src (fun x => (out x).data) 0)
    (hf : QuadComputes src (fun x => quadEncodeForms P κ u v Q (K.desc x) (out x).forms) 0)
    (hv : QuadComputes src view c) : QuadComputes src (fun x => quadPrefixView (out x) (view x)) c := by
  change QuadComputes src (fun x =>
    bitsAppend (P.encodeDesc κ (K.desc x)) (bitsAppend (out x).data
      (bitsAppend (quadEncodeForms P κ u v Q (K.desc x) (out x).forms) (view x)))) c
  simpa only [Nat.zero_add] using K.readDesc.append (hd.append (hf.append hv))

/-- A numerical matrix entry of the adjugate uses the cyclic row and column order. -/
private def cyclicMinor {R : Type} [Ring R] (J : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) : R :=
  J (j + 1) (i + 1) * J (j + 2) (i + 2) - J (j + 1) (i + 2) * J (j + 2) (i + 1)

private theorem cyclicMinor_eq {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    cyclicMinor J i j = J.adjugate i j := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [cyclicMinor, Fin.reduceAdd] <;> ring

theorem adjugate {c : ℕ} {J : (x : α) → Matrix (Fin 3) (Fin 3) (K.Scalar x)}
    (hJ : ∀ i j, K.ScalarComputes (fun x => J x i j) c) (i j : Fin 3) :
    K.ScalarComputes (fun x => (J x).adjugate i j) (4 * c + 3 * quadProcessorUnit P κ) := by
  have h := K.scalarSub
    (K.scalarMul (hJ (j + 1) (i + 1)) (hJ (j + 2) (i + 2)))
    (K.scalarMul (hJ (j + 1) (i + 2)) (hJ (j + 2) (i + 1)))
  have heq := h.eq_output (fun x => congrArg (P.encodeScalar κ (K.desc x)) (cyclicMinor_eq (J x) i j))
  exact heq.budget (by omega)

private theorem det_expansion {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) :
    (∑ i, J 0 i * J.adjugate i 0) = J.det := by
  rw [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.adjugate_fin_three]
  simp
  ring

theorem determinant {c : ℕ} {J : (x : α) → Matrix (Fin 3) (Fin 3) (K.Scalar x)}
    (hJ : ∀ i j, K.ScalarComputes (fun x => J x i j) c) :
    K.ScalarComputes (fun x => (J x).det) (15 * c + 15 * quadProcessorUnit P κ) := by
  have h := K.scalarDot (hJ 0) (fun i => K.adjugate hJ i 0)
  have heq := h.eq_output (fun x => congrArg (P.encodeScalar κ (K.desc x)) (det_expansion (J x)))
  exact heq.budget (by simp only [Fintype.card_fin]; omega)

private theorem inv_eq_det_inv {R : Type} [Field R] (J : Matrix (Fin 3) (Fin 3) R) :
    J⁻¹ = J.det⁻¹ • J.adjugate := by
  by_cases h : J.det = 0
  · rw [h, inv_zero, zero_smul, Matrix.nonsing_inv_apply_not_isUnit]
    simp [h]
  · let u : IsUnit J.det := isUnit_iff_ne_zero.mpr h
    rw [Matrix.nonsing_inv_apply _ u]
    have heq : (↑u.unit⁻¹ : R) = J.det⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc
        (↑u.unit⁻¹ : R) * J.det = (↑u.unit⁻¹ : R) * (↑u.unit : R) :=
          congrArg ((↑u.unit⁻¹ : R) * ·) u.unit_spec.symm
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [heq]

theorem matrixInverse {c : ℕ} {J : (x : α) → Matrix (Fin 3) (Fin 3) (K.Scalar x)}
    (hJ : ∀ i j, K.ScalarComputes (fun x => J x i j) c) (i j : Fin 3) :
    K.ScalarComputes (fun x => (J x)⁻¹ i j) (34 * c + 37 * quadProcessorUnit P κ) := by
  have h := K.scalarMul (K.scalarInv (K.determinant hJ)) (K.adjugate hJ i j)
  have heq := h.eq_output (fun x => congrArg (P.encodeScalar κ (K.desc x))
    (show (J x).det⁻¹ * (J x).adjugate i j = (J x)⁻¹ i j by rw [inv_eq_det_inv, Matrix.smul_apply, smul_eq_mul]))
  exact heq.budget (by omega)

end QuadProcessor

end Obfuscation

end
