module

public import Obfuscation.Lib.FE1.PaddedCircuitUniform
import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.FE1.SymmetricUniform

/-!
Checks a common polynomial in the inner scale for the public parameters
and input and output widths of the padded selective-view processor.
Outside Lean: cslib-frontier's polynomial bound for a unary machine,
and Mathlib's polynomial composition and natural-power monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

theorem exists_paddedViewDimensionBound (C : Configuration) (valid : C.Valid)
    (A : ℕ) (key nativeWidth : Polynomial ℕ) :
    ∃ B : Polynomial ℕ, ∀ (I : Instance), C.ValidInstance I → ∀ (o : ℕ),
      Nonempty (BoundedCircuit I.functionCap I.messageWidth o) →
      let p := (I.security, I.messageWidth, I.functionCap, o)
      let Y := I.innerY C.generator C.compression C.constants
      I.security + I.messageWidth + I.functionCap + o + key.eval (paddedJointScale p) +
        nativeWidth.eval Y + ((paddedWidth C A p + paddedKeyWidth key p) + paddedWidth C A p) ≤ B.eval Y := by
  let p := id' (encIn := feParameterEncoding)
  have shape : ComputableInPolyTime (fun p : FEParameters => (p.1, p.2.1, p.2.2.1))
      feParameterEncoding shapeEncoding :=
    p.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.fst')
  have Y := (computable_innerY C).comp shape
  have width := paddedWidth_polyTime C valid A
  have hKey := paddedKeyWidth_polyTime key
  have widths := unary_add' (unary_add' width hKey) width
  have keyBound := (computable_natPolynomial key).comp paddedJointScale_polyTime
  have native := (computable_natPolynomial nativeWidth).comp Y
  have res := unary_add' (unary_add' (unary_add' (unary_add' paddedJointScale_polyTime p.snd'.snd'.snd') keyBound)
    native) widths
  obtain ⟨q, hq⟩ := (ComputableInPolyTime.polyBounded res).exists_polynomial
  let degree := C.constants.functionRootDegree
  let D : Polynomial ℕ := 4 * Polynomial.X + 3 * Polynomial.X ^ (2 * degree) + 3
  refine ⟨q.comp D, ?_⟩
  intro I shape o ⟨f⟩ p Y
  have cap : I.functionCap ≤ Y ^ (2 * degree) := by
    rw [Nat.mul_comm 2, pow_mul]
    exact (publicWork_cap_le C I shape).trans (Nat.pow_le_pow_left (publicWork_matrixSide_le C I shape) 2)
  have oLe : o ≤ I.functionCap :=
    (Nat.le_add_left o I.messageWidth).trans ((ports_le_circuitSize f.val).trans f.property)
  have widthLe := publicWork_message_security_le C I
  have length : (feParameterEncoding p).length ≤ D.eval Y := by
    rw [feParameterEncoding_length]
    simp only [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    dsimp only [p, paddedJointScale]
    omega
  have hY : (instanceOfShape (I.security, I.messageWidth, I.functionCap)).innerY
      C.generator C.compression C.constants = Y := by cases I; rfl
  have bound := hq p
  change I.security + I.messageWidth + I.functionCap + o + key.eval (paddedJointScale p) +
    nativeWidth.eval ((instanceOfShape (I.security, I.messageWidth, I.functionCap)).innerY
      C.generator C.compression C.constants) +
    ((paddedWidth C A p + paddedKeyWidth key p) + paddedWidth C A p) ≤ (q.eval (feParameterEncoding p).length) at bound
  rw [hY] at bound
  rw [Polynomial.eval_comp]
  exact bound.trans (evalNatPolynomial_monotone q length)

end Obfuscation.FE1

end
