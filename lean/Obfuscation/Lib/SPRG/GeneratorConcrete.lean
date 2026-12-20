module

public import Obfuscation.Lib.SPRG.TapePrefixCircuits
public import Obfuscation.Lib.SPRG.GeneratorPrefixSecurity

/-!
Outside Lean: `Mathlib.Algebra.Polynomial.Eval.Defs` (`Polynomial.eval_C`, `Polynomial.eval_X`,
`Polynomial.eval_add`, `Polynomial.eval_mul`, `Polynomial.eval_pow`), and Mathlib's
`Nat.clog_le_of_le_pow`, `Nat.lt_two_pow_self`, and monotonicity of natural addition,
multiplication, and powers.

This file checks the concrete generator supply of `rem:prg-from-hypothesis`.
The one-node comparison uses independent prefixes and first-good averaging.
The source cap is weakened to the comparison's cap. The prefix compiler has one polynomial bound in the native
length, component count, and stretch factor.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Obfuscation.Theorem
open scoped NNReal

/-- The concrete XOR step supplies one prefix compiler and its unweighted gap. -/
theorem TapePrefixCircuits.concreteXorSupply {B : Family} {e : ℕ}
    (C : TapePrefixCircuits B e) (hId : B.IdUniform) :
    ∃ compilationBound : Polynomial ℕ,
      ∀ (m h r : ℕ), 0 < m → 0 < h → 0 < r → 2 ≤ r * h →
      let q := tapeLength m e
      let A := B.atLength m
      let ell := r * h * q
      ∀ (hq : A.seedSampler.coins ≤ q) (hL : ell ≤ outputLength m B.stretch),
        ∃ compile : def_circuit A.indexWidth (tapeWiringLength m B.arity e ell),
          (∀ I ∈ A.indexLaw.support, evalCircuit compile I = A.tapeWiring B.arity e I hL) ∧
          circuitSize compile ≤ compilationBound.eval (m + h + r + 1) ∧
          ∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ (t : ℕ) (eps : ℝ≥0), A.Secure theta
              (t + circuitSize compile + outputLength m B.stretch + 3 * ell) eps →
            def_indist t
              (Real.toNNReal (Trees.geometricWeight h theta) * eps +
                MainConstruction.badMass theta h)
              (xorReal A (h := h) hq hL) (xorIdeal A h ell) := by
  obtain ⟨coefficient, degree, hCompile⟩ := C.compile_sizeBound hId
  let xPoly : Polynomial ℕ := Polynomial.X
  let bound := Polynomial.C coefficient * (xPoly + xPoly * xPoly * (xPoly * xPoly ^ e) + 1) ^ degree
  refine ⟨bound, ?_⟩
  intro m h r hm hh hr _
  dsimp only
  intro hq hL
  let ell := r * h * tapeLength m e
  let x := m + h + r + 1
  refine ⟨C.compile m ell, C.compileCorrect m ell hm hL, ?_, ?_⟩
  · have hmX : m ≤ x := by unfold x; omega
    have hhX : h ≤ x := by unfold x; omega
    have hrX : r ≤ x := by unfold x; omega
    have hlog : logLength m ≤ x :=
      (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m + 2)).le).trans
        (show m + 2 ≤ x by unfold x; omega)
    have hqX : tapeLength m e ≤ x * x ^ e :=
      Nat.mul_le_mul hmX (Nat.pow_le_pow_left hlog e)
    have hEll : ell ≤ x * x * (x * x ^ e) := Nat.mul_le_mul (Nat.mul_le_mul hrX hhX) hqX
    have hArg : m + ell + 1 ≤ x + x * x * (x * x ^ e) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hmX hEll) 1
    change circuitSize (C.compile m ell) ≤ bound.eval x
    simp only [bound, xPoly, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
    exact (hCompile m ell).trans (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left hArg degree))
  · intro theta _ t eps hSecure
    obtain ⟨g, hMass, hControls⟩ := hSecure
    apply xorPrefix_security (B.atLength m) hq hL theta t eps
    refine ⟨g, hMass, ?_⟩
    intro D hD
    apply hControls D
    unfold def_test at hD ⊢
    have hCap : t + outputLength m B.stretch + 2 * ell ≤
        t + circuitSize (C.compile m ell) + outputLength m B.stretch + 3 * ell := by omega
    exact hD.trans hCap

end Obfuscation.SPRG

end
