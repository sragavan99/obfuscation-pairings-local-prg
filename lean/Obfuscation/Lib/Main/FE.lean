module

public import Obfuscation.Statements.thm_fe_1key
public import Obfuscation.Lib.FE1.CompilerBridge
import Obfuscation.Lib.FE1.Dimensions
import Mathlib.Tactic.NormNum

/-!
Outside Lean: Mathlib.Data.Nat.Log (`Nat.clog_pos`), Mathlib.Algebra.Order.Floor.Semiring
(`Nat.le_ceil`), Mathlib.Algebra.Order.GroupWithZero.Basic (`div_pos`, `inv_le_of_inv_le₀`),
Mathlib.Algebra.Order.Field.Basic (`div_le_self`), Mathlib.Data.Nat.Cast.Order.Basic
(`Nat.cast_le`), and Mathlib.Tactic.NormNum.

Theorem 1 uses the padded FE family of `thm:fe-1key` in the [BV15] compiler.
This file checks the common resource exponent A_* + 3, the public configuration
and FE data used by the scheme, and the validity of every compiler tier for
the FE results.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainProof

open FE1

def mainFEConfiguration (B : SPRG.Family) {F : def_pairing} (P : PairingImplementation F)
    (c : ℚ) (jP floor tape E₁ : ℕ) : Configuration :=
  ⟨B, F, P, c, jP, ⟨floor, feRootDegree B c E₁, tape⟩⟩

def mainFEAbsorptionExponent (B : SPRG.Family) (c : ℚ) (floor E₁ : ℕ)
    (coefficient : ℝ) : ℕ :=
  feAbsorptionExponent (feWorkExponent B c E₁) (feEnlargedCoefficient B coefficient)
    (feCapacityEnvelope B c floor)

/-- The data and guarantees of thm:fe-1key used by the main construction. -/
structure MainFEData (B : SPRG.Family) {F : def_pairing} (P : PairingImplementation F)
    (c : ℚ) (jP floor tape : ℕ) where
  publicWorkExponent : ℕ
  coefficient : ℝ
  coefficient_pos : 0 < coefficient
  data : PaddedFEData (mainFEConfiguration B P c jP floor tape publicWorkExponent)
    (mainFEAbsorptionExponent B c floor publicWorkExponent coefficient)
  reductionReserve : Polynomial ℕ
  efficiencyExponent : ℕ
  uniform : FEUniform (paddedFEFamily _ _ data)
  resources : ∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
    let E := paddedFEFamily _ _ data mu N tau o
    FECorrect E ∧
    FESuccinct E (mainFEAbsorptionExponent B c floor publicWorkExponent coefficient + 3)
      (succinctnessSaving B) ∧ FEEfficient E efficiencyExponent
  selective : ∀ valid : (mainFEConfiguration B P c jP floor tape publicWorkExponent).Valid,
    PaddedSelectiveGuarantee _ valid (paddedFEFamily _ _ data) reductionReserve
      SecurityCounts.commonError

namespace MainFEData

variable {B : SPRG.Family} {F : def_pairing} {P : PairingImplementation F} {c : ℚ}
    {jP floor tape : ℕ} (W : MainFEData B P c jP floor tape)

def scheme : Configuration := mainFEConfiguration B P c jP floor tape W.publicWorkExponent

def absorptionExponent : ℕ := mainFEAbsorptionExponent B c floor W.publicWorkExponent W.coefficient

def family : FEFamily := paddedFEFamily W.scheme W.absorptionExponent W.data

end MainFEData

theorem mainFEData_nonempty (hFE : Statements.thm_fe_1key) (B : SPRG.Family)
    {F : def_pairing} (P : PairingImplementation F) (c : ℚ) (jP floor tape : ℕ)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (hFloor : 32 ≤ floor)
    (hjP : 6 ≤ jP) (hTape : B.costExponent ≤ tape) :
    Nonempty (MainFEData B P c jP floor tape) := by
  obtain ⟨E₁, coefficient, positive, data, reserve, efficiency, _, _, uniform, resources, _, common⟩ :=
    hFE B c floor tape P jP hB hP hc hFloor hjP hTape
  exact ⟨⟨E₁, coefficient, positive, data, reserve, efficiency, uniform, resources, fun _ => common⟩⟩

/-- The compiler uses the fixed public exponents and an integer reciprocal-saving bound. -/
def mainCompilerScale (B : SPRG.Family) (AStar efficiencyExponent seedExponent generatorExponent : ℕ) :
    CompilerScale where
  securityExponent := 16
  seedExponent := seedExponent
  succinctExponent := AStar + 3
  efficiencyExponent := efficiencyExponent
  generatorExponent := generatorExponent
  universalExponent := Statements.universalProgramCompilerExponent
  savingDenominatorOffset := Nat.ceil ((succinctnessSaving B)⁻¹)

theorem mainFECompilerResources {B : SPRG.Family} {F : def_pairing} {P : PairingImplementation F}
    {c : ℚ} {jP floor tape : ℕ} (W : MainFEData B P c jP floor tape) (G : GenFamily)
    (seedExponent generatorExponent : ℕ) (hB : B.Valid) (hSeed : 0 < seedExponent)
    (hGenerator : 1 ≤ generatorExponent)
    (hBounded : ∀ lambda s n o, 2 ≤ n →
      let a := mainCompilerScale B W.absorptionExponent W.efficiencyExponent seedExponent generatorExponent
      let d := compilerDimensions a lambda n s o
      GenBounded (G d.d) generatorExponent) :
    let a := mainCompilerScale B W.absorptionExponent W.efficiencyExponent seedExponent generatorExponent
    Statements.CompilerResources a (succinctnessSaving B) W.family G := by
  let a := mainCompilerScale B W.absorptionExponent W.efficiencyExponent seedExponent generatorExponent
  have ⟨hGamma, hGammaAlpha, hAlpha⟩ := gamma_bounds B hB.1
  have hSavingPos : 0 < saving B := div_pos hGamma (by norm_num)
  have hSavingLe : saving B ≤ 1 :=
    (div_le_self hGamma.le (by norm_num)).trans (hGammaAlpha.trans hAlpha.le)
  have hDenominator : (a.savingDenominator : ℝ)⁻¹ ≤ saving B := by
    apply inv_le_of_inv_le₀ hSavingPos
    exact (Nat.le_ceil ((saving B)⁻¹)).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  exact compilerResources_of_w124 a B W.family G
    (feWorkExponent B c W.publicWorkExponent) (feEnlargedCoefficient B W.coefficient)
    (feCapacityEnvelope B c floor) rfl (show 0 < (16 : ℕ) by decide) hSeed hGenerator le_rfl
    hSavingPos hSavingLe hDenominator W.resources hBounded

/-- Every tier passed to the padded FE family is an admitted inner instance. -/
theorem compiler_tier_valid (C : MainConstruction) (B : SPRG.Family) {F : def_pairing}
    (P : PairingImplementation F) (c : ℚ) (jP : ℕ) (hB : B.Valid) (hc : 0 < c)
    (hFloor : 32 ≤ C.capacityFloor)
    (hRoot : C.functionRootDegree = feRootDegree B c C.publicWorkExponent)
    (s : PublicShape) (i : ℕ) :
    (⟨B, F, P, c, jP, Constants.ofMain C⟩ : Configuration).ValidInstance
      (Instance.ofCompiler (C.dimensions s) i) := by
  have hw : 0 < C.scale.width s.security s.inputs s.size s.outputs := by
    unfold CompilerScale.width
    omega
  refine ⟨?_, ?_, ?_, hB.1, hB.2.1, hc, hFloor, ?_⟩
  · change 0 < (C.scale.width s.security s.inputs s.size s.outputs) ^ C.scale.securityExponent
    exact Nat.pow_pos hw
  · change 0 < i + ((C.dimensions s).d + 1)
    omega
  · change 0 < (C.scale.width s.security s.inputs s.size s.outputs) ^ (C.scale.gateExponent + 10) *
      (2 ^ 20 * (C.scale.width s.security s.inputs s.size s.outputs) ^ C.scale.circuitExponent *
        Nat.clog 2 ((C.scale.width s.security s.inputs s.size s.outputs) ^ C.scale.circuitExponent + 2))
    have hS : 0 < (C.scale.width s.security s.inputs s.size s.outputs) ^ C.scale.circuitExponent :=
      Nat.pow_pos hw
    exact Nat.mul_pos (Nat.pow_pos hw)
      (Nat.mul_pos (Nat.mul_pos (by decide) hS) (Nat.clog_pos (by decide) (by omega)))
  · change feMinimumRootDegree B c ≤ C.functionRootDegree
    rw [hRoot]
    exact le_max_left _ _

end Obfuscation.Theorem.MainProof

end
