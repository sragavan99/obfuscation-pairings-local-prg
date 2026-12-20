module

public import Obfuscation.Defs.Formula

/-!
Provenance: standard — `lem:triangular-mask`.

For a formula bit padded to order `l = 2*S₀`, write its augmented matrix as
`H₀ = [Λ | ϑ]`. Let `Z₀ = U₀ H₀ V₀`, with unit upper triangular `U₀` and
`V₀ = [I | ζ; 0 | 1]`, where `ζ₁ = 0`. On every tape the new left block is
`U₀Λ`, its solution is the old solution plus `ζ`, and the first bit is unchanged.
Independent fair free entries make the new left block uniform and independent
of the new solution, which is uniform given its first bit. Lean also states
the resulting equality of full matrix laws via multiplication for the last column.
The same conclusions also hold at every fitting padding width.
The paper credits [IK00] for this type of encoding.
-/

@[expose] public section

namespace Obfuscation

open scoped Matrix

/-- The deterministic mask identities and both laws at a given fitting width. -/
def TriangularMaskAt {N : ℕ} (φ : def_formula N) (n : ℕ)
    (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2) : Prop :=
  let H := def_formula_system φ n fits X
  let Λ := formulaSystemLeft H
  let θ := formulaSystemRight H
  let r := formulaSolve H
  (∀ (U : FormulaSquare n) (ζ : FormulaVector n),
    FormulaUpperUnitriangular U → ζ 0 = 0 →
    let Z := triangularMask H U ζ
    Z = formulaAugment (U * Λ) (U *ᵥ (Λ *ᵥ ζ + θ)) ∧
    FormulaUpperUnitriangular (formulaSystemLeft Z) ∧
    (∀ s : FormulaVector n, formulaSystemLeft Z *ᵥ s = formulaSystemRight Z ↔ s = r + ζ) ∧
    formulaSolve Z = r + ζ ∧ formulaSolve Z 0 = φ.eval X) ∧
  triangularMaskJointLaw H = triangularMaskSimJointLaw n (φ.eval X) ∧
  triangularMaskLaw H = triangularMaskSimLaw n (φ.eval X)

namespace Statements

/-- `lem:triangular-mask` at the exact order `2*S₀` and at every fitting width. -/
def lem_triangular_mask : Prop :=
  (∀ {N : ℕ} (φ : def_formula N) (S₀ : ℕ), φ.size ≤ S₀ →
    let n := formulaPaddingIndex S₀
    ∃ fits : φ.vertexCount ≤ n + 2, ∀ X, TriangularMaskAt φ n fits X) ∧
  ∀ {N : ℕ} (φ : def_formula N) (n : ℕ) (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2),
    TriangularMaskAt φ n fits X

end Statements

end Obfuscation

end
