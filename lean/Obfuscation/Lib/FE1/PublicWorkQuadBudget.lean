module

public import Obfuscation.Lib.FE1.PublicWorkQuadCost
public import Obfuscation.Lib.FE1.PublicWorkQuadCodes
import Obfuscation.Lib.FE1.PublicWorkUnits

/-!
Outside Lean: Mathlib's monotonicity of natural products and powers
(`Nat.mul_le_mul_left`, `Nat.mul_le_mul_right`, `Nat.pow_le_pow_left`).
Checks the per-level quadratic register and gate bounds at the public work
unit and the scalar multiplication used by the uniformly printed level jobs.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.Quadratic.Input

open Cslib.Circuits
open ScalarArithmetic

variable {C : Configuration} {I : Instance} {u v n m : ℕ}
variable (Q : Input C.pairing (C.groupIndex I) u v n)

theorem eval_quadMultiply (M : ScalarFamily)
    (hMul : ∀ (p : Parameters) (x : def_bits p.1) (y : def_bits p.2.1),
      evalCircuit (M p) (bitsAppend x y) = pairingNatWord (outputWidth p)
        (Operation.mul.residue (modulus p) (Cslib.BitString.equivFin _ x).val (Cslib.BitString.equivFin _ y).val))
    (hOrder : 0 < Q.key.group.order)
    (code : Q.mul = M (quadMultiplyParameters Q.key.group))
    (a b : Q.key.group.Scalar) : evalCircuit Q.mul (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a * b) := by
  rw [code]
  refine (hMul (quadMultiplyParameters Q.key.group) (scalarWord a) (scalarWord b)).trans ?_
  have : NeZero Q.key.group.order := ⟨ne_of_gt hOrder⟩
  have ha : a.val < 2 ^ C.pairing.scalarLength (C.groupIndex I) := a.val_lt.trans Q.key.group.order_fits
  have hb : b.val < 2 ^ C.pairing.scalarLength (C.groupIndex I) := b.val_lt.trans Q.key.group.order_fits
  rw [val_pairingNatWord ha, val_pairingNatWord hb]
  change pairingNatWord _ (Operation.mul.residue Q.key.group.order a.val b.val) = _
  rw [Operation.residue_eq_val .mul hOrder]
  unfold Operation.apply
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rfl

/-- The quadratic step uses a polynomial in the work unit per row or list
coordinate, including the circuits retained for the outgoing selectors. -/
theorem gateCost_network_publicWork (valid : C.Valid) (M : ScalarFamily)
    {K degree : ℕ} (hSize : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (M a) ≤ K * (2 * (inputWidth a + outputWidth a) + w + 4) ^ degree)
    (code : Q.mul = M (quadMultiplyParameters Q.key.group)) (N : Network m n) :
    let U := publicWorkUnit C I
    (Q.network N).gateCost ≤ N.gateCost + (3 + 3 * u + 6 * v) * (21 * U + K * (11 * U) ^ degree) := by
  let U := publicWorkUnit C I
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have resource : C.implementation.resources.eval (C.groupIndex I + 1) ≤ U :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  have pairing := valid.2.1.2.2.2.2.2.2.1 (C.groupIndex I)
  have scalar := pairing.2.2.2.1.trans resource
  have gate := pairing.2.1.trans resource
  have hMul := hSize (quadMultiplyParameters Q.key.group) _ Q.key.group.order_fits
  change circuitSize (M (quadMultiplyParameters Q.key.group)) ≤
    K * (2 * (C.pairing.scalarLength (C.groupIndex I) + C.pairing.scalarLength (C.groupIndex I) +
      C.pairing.scalarLength (C.groupIndex I)) + C.pairing.scalarLength (C.groupIndex I) + 4) ^ degree at hMul
  have hMul' : circuitGateCost Q.mul ≤ K * (11 * U) ^ degree := by
    rw [code]
    exact (circuitGateCost_le_circuitSize _).trans (hMul.trans
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) degree)))
  have cap : Q.localGateCap ≤ 21 * U + K * (11 * U) ^ degree := by
    unfold localGateCap
    omega
  exact (Q.gateCost_network_le N).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)

theorem registerWidth_publicWork (valid : C.Valid) :
    Q.width ≤ n + (3 + 3 * u + 6 * v) * (2 * publicWorkUnit C I) := by
  have resource : C.implementation.resources.eval (C.groupIndex I + 1) ≤ publicWorkUnit C I :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  have pairing := valid.2.1.2.2.2.2.2.2.1 (C.groupIndex I)
  have hOne := (pairing.2.2.2.2 .one).trans resource
  have hTwo := (pairing.2.2.2.2 .two).trans resource
  exact Q.registerWidth_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end Obfuscation.FE1.PublicWorkNetwork.Quadratic.Input

end
