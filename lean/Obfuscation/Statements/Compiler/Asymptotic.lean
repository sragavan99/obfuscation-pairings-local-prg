module

public import Obfuscation.Statements.thm_compiler
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- Choose the outer security and seed exponents from the assumed hardness powers. -/
noncomputable def compilerHardnessScale (A B B_G B_U denOffset : ℕ) (cF cG : ℝ) : CompilerScale :=
  { securityExponent := 4 * Nat.ceil (1 / cF)
    seedExponent := 4 * Nat.ceil (1 / cG)
    succinctExponent := A
    efficiencyExponent := B
    generatorExponent := B_G
    universalExponent := B_U
    savingDenominatorOffset := denOffset }

/-- The largest integer test size bounded by the given sub-exponential size. -/
noncomputable def subexponentialTestSize (k : ℕ) (c : ℝ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ ((k : ℝ) ^ c))

/-- The sub-exponential gap with a rate that may depend on the test size polynomial. -/
noncomputable def subexponentialGap (k : ℕ) (c rate : ℝ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ (-(rate * (k : ℝ) ^ c))

end Obfuscation.Statements

end
