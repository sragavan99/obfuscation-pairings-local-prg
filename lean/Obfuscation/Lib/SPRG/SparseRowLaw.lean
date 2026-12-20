module

public import Obfuscation.Defs.Theorem.SparseLPNInstance
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Combination
public import CslibFrontier.Foundations.Data.List.OfFnPositions
public import CslibFrontier.Probability.PMF.Map
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance.UniformMod

/-!
Outside Lean: `CslibFrontier.Probability.StatisticalDistance.UniformMod`
(`toReal_map_natCast_apply`), `CslibFrontier.Probability.PMF.Map`
(`map_equiv_apply`), `CslibFrontier.Probability.Product` (`pi_map`,
`pi_apply`, `pi_uniformOfFintype`), and `Cslib.Probability.PMF`
(`uniformOfFintype_apply`, `uniformOfFintype_map_equiv`). The row bijection uses
`CslibFrontier.Foundations.Data.BitString.Combination` (`subsetEquiv`,
`coe_subsetEquiv_symm`), the binary codec (`equivFin`,
`binaryValue_reverse_ofFn`), `reverse_ofFn` in `List.OfFnPositions`,
`ZMod.finEquiv` and `ZMod.val_natCast`.
`CslibFrontier.Computability.Circuit.Replication` supplies `eval_replicate_apply`.
Mathlib supplies `Nat.choose_le_two_pow`, `Nat.div_add_mod`, `ENNReal.toReal_prod`
and finite real product bounds.

The proof uses the least probability of a residue under a uniform 2n-bit tape.
It transports the bound by the unranking bijection and multiplies over the
independent rows. This gives pointwise domination in the exact row-major sampler law.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits
open Cslib.Probability.PMF (pi pi_apply pi_map pi_uniformOfFintype map_equiv_apply
  uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv toReal_map_natCast_apply)

private def tapeRank (width : ℕ) : def_bits width ≃ Fin (2 ^ width) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (BitString.equivFin width)

private theorem tapeRank_val {width : ℕ} (tape : def_bits width) :
    (tapeRank width tape).val = BitString.binaryValue (List.ofFn tape) := by
  change (BitString.equivFin width (fun i => tape i.rev)).val = _
  rw [← BitString.binaryValue_reverse_ofFn, Cslib.ForMathlib.List.reverse_ofFn]
  simp only [Fin.rev_rev]

private def sparseSupportEquiv (n k : ℕ) :
    SparseRow n k ≃ { S : Finset (Fin n) // S.card = k } where
  toFun row := ⟨sparseRowSupport row.val, row.property⟩
  invFun S := ⟨fun i => decide (i ∈ S.val), by
    have h : sparseRowSupport (fun i => decide (i ∈ S.val)) = S.val := by
      ext i
      simp [sparseRowSupport]
    rw [h]
    exact S.property⟩
  left_inv row := by
    apply Subtype.ext
    funext i
    simp [sparseRowSupport]
  right_inv S := by
    apply Subtype.ext
    ext i
    simp [sparseRowSupport]

private def residueRow (n k : ℕ) [NeZero (n.choose k)] : ZMod (n.choose k) ≃ SparseRow n k :=
  (ZMod.finEquiv (n.choose k)).symm.toEquiv.trans
    ((BitString.subsetEquiv n k).symm.trans (sparseSupportEquiv n k).symm)

private theorem finEquiv_symm_val {q : ℕ} [NeZero q] (r : ZMod q) :
    ((ZMod.finEquiv q).symm r).val = r.val := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rfl

private theorem residueRow_apply {n k : ℕ} [NeZero (n.choose k)]
    (r : ZMod (n.choose k)) (i : Fin n) :
    (residueRow n k r).val i = (BitString.unrankCombination n k r.val).getD i.val false := by
  change decide (i ∈ ((BitString.subsetEquiv n k).symm ((ZMod.finEquiv _).symm r)).val) = _
  simp only [BitString.coe_subsetEquiv_symm, BitString.mem_supportOfList, finEquiv_symm_val,
    Bool.decide_coe]

private theorem residueLower {n k : ℕ} [NeZero (n.choose k)] (r : ZMod (n.choose k)) :
    (1 - ((2 : ℝ) ^ n)⁻¹) * ((uniformOfFintype (ZMod (n.choose k))) r).toReal ≤
      (((uniformOfFintype (Fin (2 ^ (2 * n)))).map
        fun x => (x.val : ZMod (n.choose k))) r).toReal := by
  let N := 2 ^ (2 * n)
  let q := n.choose k
  let base : ℝ := 2 ^ n
  have hbase : 0 < base := by dsimp [base]; positivity
  have hN : (N : ℝ) = base ^ 2 := by
    simp only [N, base, two_mul, pow_add, pow_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hNPos : (0 : ℝ) < N := by
    rw [hN]
    positivity
  have hqPos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos (n.choose k))
  have hqBound : (q : ℝ) ≤ base := by
    change (↑(n.choose k) : ℝ) ≤ (2 : ℝ) ^ n
    exact_mod_cast Nat.choose_le_two_pow n k
  have hrBound : (↑(N % q) : ℝ) ≤ base :=
    (Nat.cast_le.mpr (Nat.mod_lt N (NeZero.pos (n.choose k))).le).trans hqBound
  have hf : (↑(N / q) : ℝ) * (q : ℝ) + (↑(N % q) : ℝ) = (N : ℝ) := by
    have hDiv : N / q * q + N % q = N := by
      rw [Nat.mul_comm (N / q)]
      exact Nat.div_add_mod N q
    exact_mod_cast hDiv
  have hCancel : base⁻¹ * base ^ 2 = base := by
    field_simp
  let : NeZero N := ⟨(Nat.two_pow_pos _).ne'⟩
  change (1 - base⁻¹) * ((uniformOfFintype (ZMod q)) r).toReal ≤
    (((uniformOfFintype (Fin N)).map fun x => (x.val : ZMod q)) r).toReal
  rw [uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_map_natCast_apply]
  calc
    _ ≤ (↑(N / q) : ℝ) / N := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hqPos hNPos, sub_mul, one_mul, hN, hCancel]
      linarith
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hNPos.le
      exact_mod_cast Nat.le_add_right (N / q) _

/-- Independent copies of the bounded modular row sampler give the exact encoded matrix
law, with every point mass at least `rowDominationMass` times its uniform mass. -/
theorem strictSparseMatrixLaw {n m k : ℕ} (_hn : 0 < n) (hkn : k ≤ n)
    (C : def_circuit (2 * n) n)
    (hC : ∀ (tape : def_bits (2 * n)) (i : Fin n),
      evalCircuit C tape i =
        (BitString.unrankCombination n k
          (BitString.binaryValue (List.ofFn tape) % n.choose k)).getD i.val false) :
    ∃ Λ : PMF (SparseMat n m k),
      (uniformBits (m * (2 * n))).map (evalCircuit (C.replicate m)) = Λ.map sparseMatEncode ∧
      ∀ A, rowDominationMass n m * ((sparseUniform hkn) A).toReal ≤ (Λ A).toReal := by
  classical
  let q := n.choose k
  let : NeZero q := ⟨(Nat.choose_pos hkn).ne'⟩
  let decode := residueRow n k
  let : Nonempty (SparseRow n k) := ⟨decode 0⟩
  let residues : PMF (ZMod q) :=
    (uniformOfFintype (Fin (2 ^ (2 * n)))).map fun x => (x.val : ZMod q)
  let row := residues.map decode
  let draw : def_bits (2 * n) → SparseRow n k :=
    fun tape => decode ((tapeRank _ tape).val : ZMod q)
  have hDraw : (uniformBits (2 * n)).map draw = row := by
    have hRank : (uniformBits (2 * n)).map (tapeRank (2 * n)) =
        uniformOfFintype (Fin (2 ^ (2 * n))) :=
      uniformOfFintype_map_equiv _
    dsimp only [draw, row, residues]
    rw [← hRank, _root_.PMF.map_comp, _root_.PMF.map_comp]
    rfl
  have hRead (tape : def_bits (2 * n)) (i : Fin n) :
      evalCircuit C tape i = (draw tape).val i := by
    simpa only [draw, decode, residueRow_apply, ZMod.val_natCast, tapeRank_val] using hC tape i
  let blocks : def_bits (m * (2 * n)) ≃ (Fin m → def_bits (2 * n)) := BitString.blocksEquiv
  have hBlocks : (uniformBits (m * (2 * n))).map blocks = pi (fun _ : Fin m => uniformBits (2 * n)) := by
    rw [uniformBits, uniformOfFintype_map_equiv]
    exact pi_uniformOfFintype.symm
  let Λ := pi fun _ : Fin m => row
  refine ⟨Λ, ?_, ?_⟩
  · have hEval (tape : def_bits (m * (2 * n))) :
        evalCircuit (C.replicate m) tape = sparseMatEncode (fun j => draw (blocks tape j)) := by
      funext a
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective a
      change evalCircuit (C.replicate m) tape (finProdFinEquiv (j, i)) =
        BitString.block (sparseMatEncode (fun r => draw (blocks tape r))) j i
      have hOut := congrFun (congrFun (BitString.block_blocksEquiv_symm
        (fun r : Fin m => (draw (blocks tape r)).val)) j) i
      exact (Circuit.eval_replicate_apply C m Boolean.interpretation tape j i).trans
        ((hRead (BitString.block tape j) i).trans hOut.symm)
    have hPi := pi_map (fun _ : Fin m => uniformBits (2 * n)) (fun _ => draw)
    simp only [hDraw] at hPi
    dsimp only [Λ]
    rw [hPi, ← hBlocks, _root_.PMF.map_comp, _root_.PMF.map_comp]
    congr 1
    exact funext hEval
  · have hUniform : (uniformOfFintype (ZMod q)).map decode =
        uniformOfFintype (SparseRow n k) :=
      uniformOfFintype_map_equiv _
    have hRow (a : SparseRow n k) :
        (1 - ((2 : ℝ) ^ n)⁻¹) * ((uniformOfFintype (SparseRow n k)) a).toReal ≤
          (row a).toReal := by
      obtain ⟨r, rfl⟩ := decode.surjective a
      dsimp only [row]
      rw [← hUniform, map_equiv_apply, map_equiv_apply, Equiv.symm_apply_apply]
      exact residueLower r
    have hFactor : 0 ≤ 1 - ((2 : ℝ) ^ n)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    intro A
    change rowDominationMass n m * (pi (fun _ : Fin m =>
      uniformOfFintype (SparseRow n k)) A).toReal ≤ (Λ A).toReal
    simp only [Λ, pi_apply, ENNReal.toReal_prod, rowDominationMass]
    calc
      _ = ∏ j : Fin m, (1 - ((2 : ℝ) ^ n)⁻¹) *
          ((uniformOfFintype (SparseRow n k)) (A j)).toReal := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hFactor ENNReal.toReal_nonneg)
        (fun j _ => hRow (A j))

end Obfuscation.Theorem

end
