module

public import Obfuscation.Statements.thm_fe_1key
public import Obfuscation.Lib.FE1.CompilerBridge
public import Obfuscation.Lib.FE1.Dimensions
import Mathlib.Tactic.Linarith

/-! Projections of the padded FE theorem at a fixed shape and into the compiler interface. -/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem

example (complete : Statements.thm_fe_1key) (B : SPRG.Family) (c : ℚ) (e : ℕ)
    {F : def_pairing} (P : PairingImplementation F)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (he : B.costExponent ≤ e) :
    ∃ (C : Configuration) (AStar : ℕ) (data : PaddedFEData C AStar),
      let E := paddedFEFamily C AStar data 2 3 8 1
      let budget := FEBudget 2 3 8 AStar (saving B)
      E.pkLen = Nat.floor budget ∧ E.ctLen = Nat.floor budget ∧ E.enc.coins = Nat.floor budget ∧
      E.encSizeCap = Nat.floor (5 * budget) ∧
      E.keyLen = paddedFunctionalKeyWidth (data.keyBound.eval 13) ∧
      ∀ (f : BoundedCircuit 8 3 1) tape,
        circuitSize (E.compileEnc (FEJoint E f tape).1) = Nat.floor (5 * budget) := by
  obtain ⟨E₁, coefficient, _, data, _, _, atInstance, _, _, _, _, _⟩ :=
    complete B c 32 e P 6 hB hP hc (by decide) (by decide) he
  let C : Configuration := ⟨B, F, P, c, 6, ⟨32, feRootDegree B c E₁, e⟩⟩
  let AStar := feAbsorptionExponent (feWorkExponent B c E₁) (feEnlargedCoefficient B coefficient)
    (feCapacityEnvelope B c 32)
  let I : Instance := ⟨2, 3, 8⟩
  have hI : C.ValidInstance I :=
    ⟨by decide, by decide, by decide, hB.1, hB.2.1, hc, le_rfl, le_max_left _ _⟩
  obtain ⟨_, ⟨_, pk, ct, coins, cap, printed⟩, implementation⟩ := atInstance I hI 1
  exact ⟨C, AStar, data, pk, ct, coins, cap, implementation.1, fun f tape => (printed f tape).1⟩

example (complete : Statements.thm_fe_1key) (B : SPRG.Family) (c : ℚ) (e : ℕ)
    {F : def_pairing} (P : PairingImplementation F)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (he : B.costExponent ≤ e) :
    ∃ (C : Configuration) (AStar : ℕ) (data : PaddedFEData C AStar) (efficiencyExponent : ℕ),
      let family := paddedFEFamily C AStar data
      FEUniform family ∧
      ∀ (a : CompilerScale) (G : GenFamily),
        a.succinctExponent = AStar + 3 → a.efficiencyExponent = efficiencyExponent →
        0 < a.securityExponent → 0 < a.seedExponent → 1 ≤ a.generatorExponent →
        Statements.universalProgramCompilerExponent ≤ a.universalExponent →
        (a.savingDenominator : ℝ)⁻¹ ≤ succinctnessSaving B →
        (∀ lambda s n o, 2 ≤ n →
          let dimensions := compilerDimensions a lambda n s o
          GenBounded (G dimensions.d) a.generatorExponent) →
        Statements.CompilerResources a (succinctnessSaving B) family G := by
  obtain ⟨E₁, coefficient, _, data, _, efficiencyExponent, _, _, uniform, resources, _, _⟩ :=
    complete B c 32 e P 6 hB hP hc (by decide) (by decide) he
  let C : Configuration := ⟨B, F, P, c, 6, ⟨32, feRootDegree B c E₁, e⟩⟩
  let EStar := feWorkExponent B c E₁
  let C_H := feEnlargedCoefficient B coefficient
  let YBar₀ := feCapacityEnvelope B c 32
  let AStar := feAbsorptionExponent EStar C_H YBar₀
  refine ⟨C, AStar, data, efficiencyExponent, uniform, ?_⟩
  intro a G succinct efficient security seed generator universal denominator hGen
  obtain ⟨gammaPos, gammaLe, alphaLt⟩ := gamma_bounds B hB.1
  have savingPos : 0 < saving B := by
    change 0 < gamma B / 4
    linarith
  have savingLe : saving B ≤ 1 := by
    change gamma B / 4 ≤ 1
    linarith
  apply compilerResources_of_w124 a B (paddedFEFamily C AStar data) G EStar C_H YBar₀
    succinct security seed generator universal savingPos savingLe denominator _ hGen
  rw [efficient]
  exact resources

end Obfuscation.FE1

end
