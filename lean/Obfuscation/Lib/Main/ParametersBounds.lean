module

public import Obfuscation.Defs.Theorem.MainConstruction
import Obfuscation.Lib.CompilerProof.HardnessScale

/-!
Outside Lean: Mathlib.Data.Nat.Log (`Nat.clog_pos`, `Nat.pow_pred_clog_lt_self`),
and Mathlib.Algebra.Polynomial.Eval.Defs (`Polynomial.eval_C`, `Polynomial.eval_X`,
`Polynomial.eval_pow`, `Polynomial.eval_mul` and `Polynomial.eval_add`).

Checks the polynomial width bound on the FE dimension for the overhead clauses of Theorem 1.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainProof

private theorem nextPowerOfTwo_le_twice {x : ℕ} (hx : 1 < x) :
    nextPowerOfTwo x ≤ 2 * x := by
  have logPos := Nat.clog_pos (b := 2) (by decide) hx
  have lower := Nat.pow_pred_clog_lt_self 2 hx
  unfold nextPowerOfTwo
  rw [← Nat.sub_add_cancel (show 1 ≤ Nat.clog 2 x by omega), pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.le_of_lt lower)

/-- The tier's inner dimension is bounded by a polynomial in public width. -/
theorem exists_innerY_bound (C : MainConstruction) (B : SPRG.Family) (c : ℚ)
    (rootPos : 0 < C.functionRootDegree) :
    ∃ bound : Polynomial ℕ, ∀ (s : PublicShape) (i : ℕ), i ≤ s.inputs →
      C.innerY s B c i ≤ bound.eval (C.width s) := by
  let D := max C.scale.dimensionExponent (max C.scale.securityExponent C.scale.seedExponent)
  let offset := C.capacityFloor + 32 + depthCount B + powerDenominator c + stretchDenominator B + 1
  refine ⟨Polynomial.C (2 * offset) + Polynomial.C 8 * Polynomial.X ^ D, ?_⟩
  intro s i hi
  let d := C.dimensions s
  let w := C.width s
  have hw : 32 ≤ w := by
    change 32 ≤ C.scale.width s.security s.inputs s.size s.outputs
    unfold CompilerScale.width
    omega
  have hwPos : 0 < w := by omega
  have hiw : i ≤ w := by
    refine hi.trans ?_
    change s.inputs ≤ C.scale.width s.security s.inputs s.size s.outputs
    unfold CompilerScale.width
    omega
  have hDimPos : 0 < C.scale.dimensionExponent := by
    unfold CompilerScale.dimensionExponent
    omega
  have hDPos : 0 < D := hDimPos.trans_le (le_max_left _ _)
  have hPow : i ≤ w ^ D := hiw.trans (Nat.le_pow hDPos)
  have hMu : d.mu ≤ w ^ D :=
    Nat.pow_le_pow_right hwPos ((le_max_left _ _).trans (le_max_right _ _))
  have hd : d.d ≤ w ^ D :=
    Nat.pow_le_pow_right hwPos ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨_, _, _, hT⟩ :
      _ ∧ _ ∧ _ ∧ d.T ≤ w ^ C.scale.dimensionExponent :=
    compilerDimensions_circuitCaps C.scale s.security s.inputs s.size s.outputs
  have hRoot : compilerRootCeil C.functionRootDegree d.T ≤ d.T := by
    apply (Compiler.rootCeil_le_iff rootPos.ne').mpr
    exact Nat.le_pow rootPos
  have hRootBound : compilerRootCeil C.functionRootDegree d.T ≤ w ^ D :=
    hRoot.trans (hT.trans (Nat.pow_le_pow_right hwPos (le_max_left _ _)))
  let x := C.capacityFloor + d.mu + d.messageWidth i + 32 + depthCount B +
    powerDenominator c + stretchDenominator B + compilerRootCeil C.functionRootDegree d.T
  have hx : x ≤ offset + 4 * w ^ D := by
    dsimp only [x, CompilerDimensions.messageWidth, offset]
    omega
  change nextPowerOfTwo x ≤
    (Polynomial.C (2 * offset) + Polynomial.C 8 * Polynomial.X ^ D).eval w
  calc
    _ ≤ 2 * x := nextPowerOfTwo_le_twice (by dsimp only [x]; omega)
    _ ≤ 2 * (offset + 4 * w ^ D) := Nat.mul_le_mul_left 2 hx
    _ = _ := by
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      omega

end Obfuscation.Theorem.MainProof

end
