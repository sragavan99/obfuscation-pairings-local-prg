module

public import Obfuscation.Defs.Compiler
public import Obfuscation.Statements.thm_univ

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- The FE and generator resources, and the exponent budget for the named universal construction. -/
def CompilerResources (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily) : Prop :=
  0 < a.securityExponent ∧ 0 < a.seedExponent ∧
    1 ≤ a.generatorExponent ∧ universalProgramCompilerExponent ≤ a.universalExponent ∧
    0 < delta ∧ delta ≤ 1 ∧ (a.savingDenominator : ℝ)⁻¹ ≤ delta ∧
    (∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
      FECorrect (E mu N tau o) ∧ FESuccinct (E mu N tau o) a.succinctExponent delta ∧
        FEEfficient (E mu N tau o) a.efficiencyExponent) ∧
    ∀ lambda s n o, 2 ≤ n →
      let d := compilerDimensions a lambda n s o
      GenBounded (G d.d) a.generatorExponent

/-- The polynomial in the security parameter and the combined circuit shape giving `w^K`. -/
noncomputable def compilerSizePolynomial (a : CompilerScale) : Polynomial (Polynomial ℕ) :=
  (Polynomial.X + Polynomial.C (Polynomial.X + Polynomial.C (a.width 0 0 0 0))) ^
    a.workExponent

/-- The gap from the FE and generator comparisons in the concrete security clause (d) of
`thm_compiler`. -/
noncomputable def compilerGap (d : CompilerDimensions) (n : ℕ) (epsF epsG : ℝ≥0) : ℝ≥0 :=
  (compilerFECount n : ℝ≥0) * epsF + (d.stepLoss : ℝ≥0) * (compilerTreeCount n : ℝ≥0) * epsG

/-- `thm:compiler` states all-tape totality, correctness, size and concrete security of the
named compiler. Its concrete security clause allows any two equivalent circuits at the cap. -/
def thm_compiler : Prop :=
  ∀ (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily),
    CompilerResources a delta E G →
    ∀ lambda s n o, 0 < o →
      let d := compilerDimensions a lambda n s o
      let I := compilerInput a lambda s n o E G
      let O := def_compiler_io a E G lambda s n o
      let q := a.reductionOverhead d.w
      -- (a) Every tape succeeds in the checked construction.
      (∀ (C : BoundedCircuit s n o) r, ∃ result, def_compiler a lambda s n o E G C r = some result) ∧
      -- (b) Every tape gives an equivalent circuit.
      IOCorrect O ∧
      -- (c) The same public polynomial bounds the output cap and the number of coin bits.
      (IOSize O (compilerSizePolynomial a) ∧ O.coins ≤ d.w ^ a.workExponent) ∧
      -- (d) Each reduction uses one of the primitive comparisons at size t + q.
      (∀ (t : ℕ) (epsF epsG : ℝ≥0),
        (∀ i, 2 ≤ i → i ≤ n → FESelective (I.feAt i) (t + q) epsF) →
        def_gen_secure I.generator (t + q) epsG →
        let eps := compilerGap d n epsF epsG
        eps ≤ (compilerHybridLoss n : ℝ≥0) * (epsF + (d.stepLoss : ℝ≥0) * epsG) ∧
          ∀ C₀ C₁ : BoundedCircuit s n o, (∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) →
            def_indist t eps (IOView O C₀) (IOView O C₁)) ∧
      (n ≤ 1 → ∀ C₀ C₁ : BoundedCircuit s n o,
        (∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) → IOView O C₀ = IOView O C₁)

end Obfuscation.Statements

end
