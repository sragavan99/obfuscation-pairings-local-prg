module

public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Defs.FE1.Padded

/-!
Provenance: new-here — `thm:main` and [BV15] Theorems 3.2–3.3.
The obfuscator is the compiler whose proof `thm_compiler` checks the [BV15] theorems.

Fix a valid structured-seed local PRG, the bounded uniform pairing implementation,
positive rational stretch and construction power c̄, and j_p ≥ 6. There is one uniform
probabilistic obfuscator with perfect all-tape correctness and polynomial size
and printing time in λ+s for λ ≥ 1 and o ≥ 1. Its security
holds simultaneously at every θ ∈ (0,1]. At shape Ξ the premises are weighted
PRG security at mass θ at the native lengths Λ(Ξ) and two-sided bilateral
2-Lin at the group parameters 𝒦(Ξ). The pairing game has rank two, width
three and one response column. The reserves q_B(w) and q_P(w) are fixed,
nondecreasing and satisfy q_P ≤ q_B. The fixed-pair gap is at most
2^(n²) p_L(w)(ε_S+ε_P) plus ε_stat(Ξ, θ). For n ≤ 1 the gap is zero. The
regime corollaries apply the two-stage averaging in `def:io`, through the Lean-only
statement `lem_two_stage`, to the shapes selected by the first stage.

Lean uses CompilerScale.width, its parameter λ̃ and the compiler's
tier message widths and function cap. Each active tier contributes n_G(i)
and κ(i), computed with k = 6d. At the compiler seed length d the generator
has one native length m(d), which corresponds to the paper's m_⊕. The common
FE resource exponent is A_* + 3 at the fixed saving δ. Lean's `compilerFECount`
and `generatorComparisons` supply the comparison coefficients for loss(Ξ), which the
paper writes using lev(n). The construction's FE family is fixed to the padded
scheme of `thm_fe_1key`, and its full public count records to those of that
scheme at each active compiler tier.
The count records use the shared cap in `lem:formula`. Their maxima give K_FE
and F_* for the field charge, with one discarded mass per FE step. The
generator residual uses w^5 ≤ h(d).
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem

/-- `thm:main` states concrete indistinguishability obfuscation from the two assumptions. -/
def thm_main : Prop :=
  ∀ (B : SPRG.Family) (F : def_pairing) (P : PairingImplementation F) (c : ℚ) (jP : ℕ)
    (hB : B.Valid), P.Valid →
    (∃ tau : ℚ, (tau : ℝ) = B.stretch) →
    0 < c → 6 ≤ jP →
    ∃ C : MainConstruction,
      C.FixedParameters B P c jP ∧ ImplementsIO C.obfuscator ∧
      (let scheme : FE1.Configuration := ⟨B, F, P, c, jP, FE1.Constants.ofMain C⟩
       let AStar := feAbsorptionExponent (feWorkExponent B c C.publicWorkExponent)
         C.publicWorkCoefficient (feCapacityEnvelope B c C.capacityFloor)
       let levelsPos : 0 < scheme.levels := Nat.mul_pos (by decide) hB.1
       ∃ data : FE1.PaddedFEData scheme AStar,
         C.fe = FE1.paddedFEFamily scheme AStar data ∧
         ∀ s : PublicShape, 0 < s.security → 0 < s.size → 0 < s.outputs → 2 ≤ s.inputs →
           ∀ i ∈ Finset.Icc 2 s.inputs, C.publicChoices s i =
             scheme.publicChoices (FE1.Instance.ofCompiler (C.dimensions s) i) levelsPos) ∧
      ∀ theta : unitInterval, 0 < (theta : ℝ) →
        C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1

end Obfuscation.Statements

end
