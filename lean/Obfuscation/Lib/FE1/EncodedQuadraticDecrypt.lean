module

public import Obfuscation.Lib.FE1.EncodedEvaluation

/-!
Outside Lean: Mathlib's `Finset.sum_ite_eq`, `Finset.sum_comm`, `Fintype.sum_prod_type`,
`Equiv.sum_comp`, `smul_ite`, `smul_zero`, `map_intCast`, and the list sum laws.
Checks that the encoded decryptor implements the quadratic decryptor of Wee20
Appendix A with integer coefficients mapped to the current scalar field.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ u v : ℕ} {d : F.Desc κ}

private theorem encodedHF_left (pk : QuadPublicKey F κ d u v)
    (f : QuadForm (F.Scalar κ d) u v) (i : Fin 2) (j : Fin v) :
    quadEncodedHF pk f (.inl (i, j)) = ∑ a : Fin u, f (a, j) • pk.a₁Two i a := by
  simp only [quadEncodedHF, Fintype.sum_prod_type, quadH, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem encodedHF_right (pk : QuadPublicKey F κ d u v)
    (f : QuadForm (F.Scalar κ d) u v) (j : Fin u) (i : Fin 2) :
    quadEncodedHF pk f (.inr (j, i)) = ∑ b : Fin v, f (j, b) • pk.a₂ i b := by
  simp only [quadEncodedHF, Fintype.sum_prod_type, quadH, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem flat_fin_sum {A : Type} [AddCommMonoid A] {u v : ℕ} (x : Fin u → Fin v → A) :
    ((List.finRange u).flatMap fun i => (List.finRange v).map fun j => x i j).sum = ∑ i, ∑ j, x i j := by
  simp only [Fin.sum_univ_def]
  generalize List.finRange u = rows
  induction rows with
  | nil => simp
  | cons i rows ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Evaluating a quadratic column on actual group words agrees with the typed algorithm. -/
theorem quadDecryptWord_encode (pk : QuadPublicKey F κ d u v) (f : QuadForm ℤ u v)
    (key : QuadKeyColumn F κ d) (ct : QuadCiphertext F κ d u v) :
    quadDecryptWord (quadPublicKeyWords pk) f (fun i => F.encode .two κ d (key i))
      (quadSplitCiphertext (quadEncodeCiphertext ct)) =
    F.encode .target κ d ((def_quad_scheme F κ u v).decrypt pk (fun ij => (f ij : F.Scalar κ d)) key ct) := by
  let G := EncodedGroup.ofDescription F κ d
  let hWord : QuadStackIndex u v → G.Word .two := fun row =>
    match row with
    | .inl (i, j) => G.sum .two ((List.finRange u).map fun a =>
      G.smul .two (f (a, j)) (F.encode .two κ d (pk.a₁Two i a)))
    | .inr (j, i) => G.sum .two ((List.finRange v).map fun b =>
      G.smul .two (f (j, b)) (F.encode .two κ d (pk.a₂ i b)))
  let hf := quadEncodedHF pk (fun ij => (f ij : F.Scalar κ d))
  have hH (row : QuadStackIndex u v) : hWord row = F.encode .two κ d (hf row) := by
    rcases row with ⟨i, j⟩ | ⟨j, i⟩
    · simp only [hWord, G, EncodedGroup.ofDescription_smul, map_intCast,
        EncodedGroup.ofDescription_sum_fin, hf, encodedHF_left]
    · simp only [hWord, G, EncodedGroup.ofDescription_smul, map_intCast,
        EncodedGroup.ofDescription_sum_fin, hf, encodedHF_right]
  rw [quadSplitCiphertext_encode]
  let q : Fin u → Fin v → F.Carrier .target κ d := fun i j =>
    (f (i, j) : F.Scalar κ d) • F.pairing κ d (ct.y₁ i) (ct.y₂ j)
  let stacked : QuadStackIndex u v → F.Carrier .target κ d :=
    fun i => F.pairing κ d (ct.y₀ i) (hf i)
  change G.add .target (G.add .target
      (G.sum .target ((List.finRange u).flatMap fun i => (List.finRange v).map fun j =>
        G.smul .target (f (i, j)) (G.pair (F.encode .one κ d (ct.y₁ i)) (F.encode .two κ d (ct.y₂ j)))))
      (G.sum .target ((List.finRange 3).map fun i => G.pair (F.encode .one κ d (ct.c₀ i)) (F.encode .two κ d (key i)))))
      (G.neg .target (G.sum .target ((List.finRange (2 * v + 2 * u)).map fun i =>
        let row := (quadStackIndexEquiv u v).symm i
        G.pair (F.encode .one κ d (ct.y₀ row)) (hWord row)))) = _
  simp only [G, hH, EncodedGroup.ofDescription_pair, EncodedGroup.ofDescription_smul, map_intCast]
  have hlist : ((List.finRange u).flatMap fun i => (List.finRange v).map fun j => F.encode .target κ d (q i j)) =
      ((List.finRange u).flatMap fun i => (List.finRange v).map fun j => q i j).map (F.encode .target κ d) := by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [hlist, EncodedGroup.ofDescription_sum, flat_fin_sum]
  simp only [EncodedGroup.ofDescription_sum_fin, EncodedGroup.ofDescription_add,
    EncodedGroup.ofDescription_neg, def_quad_scheme, Fintype.sum_prod_type, sub_eq_add_neg, q]
  rw [show (∑ i, stacked ((quadStackIndexEquiv u v).symm i)) = ∑ j, stacked j from
    Equiv.sum_comp (quadStackIndexEquiv u v).symm stacked]

end Obfuscation.FE1

end
