module

public import Obfuscation.Defs.Bilinear.PartitionEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
(`ComputableInO.fstAfterFrame`, `ComputableInO.takeAfterFrame`),
CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
(`ComputableInPolyTime.exists_computableInO`), the cslib-frontier polynomial-time and charged
composition rules (`unary_mul`, `prod`, `comp`, `of_encIn_eq`, `of_enc_eq`), and
Cslib.Foundations.Data.Nat.PolynomialBound (`polynomiallyBounded_iff_le`).

Checks the cap normalization for (P4) of lem:matching-partition, including resource bounds in the
side even when the cap has an arbitrarily long unary encoding.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib Cslib.Encoding

/-- The side followed by the cap truncated to the number of grid cells. -/
def normalizePartitionCap (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, min p.2 (p.1 ^ 2))

theorem normalizePartitionCap_inO :
    ∃ T S : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded S ∧
      ComputableInO normalizePartitionCap (encProd encUnary encUnary) (encProd encUnary encUnary)
        (fun p => T p.1) (fun p => S p.1) := by
  have hSquare : ComputableInPolyTime (fun B : ℕ => B ^ 2) encUnary encUnary := by
    rw [show (fun B : ℕ => B ^ 2) = (fun p : ℕ × ℕ => p.1 * p.2) ∘ fun B => (B, B) by
      funext B; simp [pow_two]]
    exact
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.id' (encIn := encUnary)).prod
        ComputableInPolyTime.id')
  obtain ⟨T, S, hT, hS, hSquareO⟩ := hSquare.exists_computableInO
  obtain ⟨c, e, hc⟩ := hT.exists_le
  obtain ⟨d, f, hd⟩ := hS.exists_le
  have hCopy := hSquareO.takeAfterFrame
  have hBoth := (ComputableInO.fstAfterFrame encUnary Turing.MultiTapeTM.encBits).prod hCopy
  have hWord := hBoth.of_encIn_eq (encD := encProd encUnary encUnary)
    (fun p : ℕ × ℕ => (p.1, encUnary p.2)) (fun _ => rfl)
  have hNorm := hWord.of_enc_eq (encC := encProd encUnary encUnary)
    (g := normalizePartitionCap) fun p => by
      simp only [Function.comp_apply, normalizePartitionCap, Cslib.Encoding.encProd_apply, Turing.MultiTapeTM.encBits_apply,
        encUnary_apply, List.take_replicate, Nat.min_comm]
  refine ⟨fun B => 2 * B + c * (B + 1) ^ e, fun B => 2 * B + d * (B + 1) ^ f,
    by fun_prop, by fun_prop, hNorm.mono_le ?_ ?_⟩
  · intro p
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate, two_mul, Nat.add_assoc]
      using Nat.add_le_add_left (hc p.1) (p.1 + p.1)
  · intro p
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate, two_mul, Nat.add_assoc]
      using Nat.add_le_add_left (hd p.1) (p.1 + p.1)

/-- A compiler with a polynomial bound in the encoded pair therefore has bounds in the original
side alone after the cap has been normalized. -/
theorem partitionPolynomialTime_of_raw {run : ℕ × ℕ → PartitionDescription}
    (hRun : ComputableInPolyTime run (encProd encUnary encUnary) partitionOutputEncoding)
    (hRunEq : ∀ B r, run (B, r) = partitionDescription (partition B r)) :
    PartitionPolynomialTime := by
  obtain ⟨T, S, hT, hS, hNorm⟩ := normalizePartitionCap_inO
  obtain ⟨T', S', hT', hS', hRunO⟩ := hRun.exists_computableInO
  obtain ⟨c, e, hc⟩ := hT'.exists_le
  obtain ⟨d, f, hd⟩ := hS'.exists_le
  have hEq (p : PartitionInput) :
      partitionProcedure p = (run ∘ normalizePartitionCap) p.val := by
    dsimp [partitionProcedure, normalizePartitionCap]
    rw [hRunEq, ← partition_cap_normalization]
  have hLength (p : ℕ × ℕ) :
      ((encProd encUnary encUnary) (normalizePartitionCap p)).length ≤
        2 * p.1 + 1 + p.1 ^ 2 := by
    simp only [length_encProd, normalizePartitionCap, encUnary_apply, List.length_replicate]
    exact Nat.add_le_add_left (Nat.min_le_right _ _) _
  have hBoth := (hRunO.comp hNorm).of_encIn_eq (encD := partitionInputEncoding) (fun p : PartitionInput => p.val) (fun _ => rfl)
  have hCorrect := hBoth.of_enc_eq (encC := partitionOutputEncoding)
    (g := partitionProcedure) (fun p => congrArg partitionOutputEncoding (hEq p))
  let time B := T B + c * (2 * B + 1 + B ^ 2 + 1) ^ e
  let space B := S B + d * (2 * B + 1 + B ^ 2 + 1) ^ f
  have hBounds : ComputableInO partitionProcedure partitionInputEncoding partitionOutputEncoding
      (fun p => time p.val.1) (fun p => space p.val.1) :=
    hCorrect.mono_le
      (fun p => Nat.add_le_add_left ((hc _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hLength p.val) 1) _))) _)
      (fun p => Nat.add_le_add_left ((hd _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hLength p.val) 1) _))) _)
  have hTime : PolynomiallyBounded time := by dsimp [time]; fun_prop
  have hSpace : PolynomiallyBounded space := by dsimp [space]; fun_prop
  have hSide (p : PartitionInput) : p.val.1 ≤ (partitionInputEncoding p).length := by
    change p.val.1 ≤ ((encProd encUnary encUnary) p.val).length
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hPolynomial {u : ℕ → ℕ} (hu : PolynomiallyBounded u) :
      PolyBounded (fun p : PartitionInput => (partitionInputEncoding p).length)
        (fun p => u p.val.1) := by
    obtain ⟨k, n, hk⟩ := polynomiallyBounded_iff_le.mp hu
    exact ⟨fun t => k * (t + 1) ^ n, by fun_prop, fun p => (hk _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hSide p) 1) _))⟩
  refine ⟨hBounds.computableInPolyTime (hPolynomial hTime) (hPolynomial hSpace), ?_⟩
  obtain ⟨K, h, _⟩ := hBounds
  exact ⟨fun B => K * (time B + 1), fun B => K * (space B + 1),
    by fun_prop, by fun_prop, h⟩

end Obfuscation.Bilinear

end
