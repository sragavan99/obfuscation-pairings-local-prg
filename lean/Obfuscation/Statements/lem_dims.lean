module

public import Obfuscation.Defs.FE1.Parameters

/-!
Provenance: new-here — `lem:dims`.

The two roots in the parameter definitions are ceiling roots.
The polynomial stretch uses the floor. Lean allows real positive τ,
any Y₀ ≥ 32 and any H ≥ H_min. The parameter j̄ is the denominator bound for
c̄, and k = 6d determines both Y and γ. The inequalities apply in both
branches of the descents. At the compiler tuple the FE1 dimensions
agree by `FE1.compiler_dimensions`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `lem:dims` gives the scale, native length and matrix-width inequalities. -/
def lem_dims : Prop :=
  ∀ (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance), I.Valid B c C →
    let Y := I.innerY B c C
    let M := I.matrixWidth B c C
    let nG := I.nativeLength B c C
    let b := stretchDenominator B
    let j := powerDenominator c
    let cap : ℝ := I.functionCap
    let J₀ := 2 / gamma B
    4 * Real.sqrt cap ≤ (M : ℝ) ∧
    (M : ℝ) ≤ (2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1)) * Real.sqrt cap ∧
    M ≤ Y ^ C.functionRootDegree ∧
    (nG : ℝ) = (M : ℝ) ^ (1 - alpha B) ∧
    M ≤ SPRG.outputLength nG B.stretch ∧
    (M : ℝ) * nG ≤ (M : ℝ) ^ (2 - gamma B) ∧
    (M : ℝ) ^ (2 - gamma B) ≤
      (2 : ℝ) ^ (2 * b + 6) * (Y : ℝ) ^ (8 * j * (b + 1)) * cap ^ (1 - 1 / J₀)

end Obfuscation.Statements

end
