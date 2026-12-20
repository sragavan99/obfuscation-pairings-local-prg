module

public import Obfuscation.Defs.Theorem.LocalPRGInstance
public import Obfuscation.Statements.lem_canonical_description
public import Obfuscation.Statements.thm_main
public import Obfuscation.Statements.cor_main_subexp
public import Obfuscation.Statements.cor_main_poly

/-!
Provenance: new-here — `cor:local-prg`.
The circuit-size reserve includes the truncated outputs.

A bounded, uniformly printed d-local generator with stretch τ' supplies the
structured-seed PRG directly, at a chosen positive rational τ ≤ τ'. Wire is
computed by probing. The public seed-sampler string is empty, the seed tape
has length m, the identity sampler has circuit size 3m, and e₀ = 3. At mass one,
g is identically one and the input predicate is `asm_local_prg`. For mass µ
below one the [RVV24] mixture gives the analytic weight, with θ = µ. At
native m the only extra source test ports are ℓ_PRG−ℓ. The fixed length header
is simulated by constant gates in the source input-port budget.
The generator is fixed before the source mass. For each choice of pairing
implementation and construction parameters, one Theorem 1 construction
gives concrete security at every source mass µ > 0 with θ = µ. The same
construction gives the regime bounds when its parameters fit the hardness
powers, c̄ ≤ c_S and 1/j_p ≤ c_P.

The family interpretation works at every seed length. Padding uses a generator
at the largest earlier polynomially indexed native seed length and ignores the
extra seed bits. The simultaneous size-and-gap statement takes the padded
family at seed length m. For a sub-exponential input exponent a, any smaller
positive power absorbs the unused ports. The polynomial input exponent is
fixed before the cap, with per-cap rates and onsets. Whether [JLS22] supplies
that quantifier remains open here. Adding noise gives a separate route through
LFN (`rem:local-prg-lfn`), which is not formalised here. The Lean statement uses
the direct route, with the fixed index header and the uniform probing claim of
`lem:canonical-description`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem

/-- `cor:local-prg` instantiates Theorem 1 by using the local PRG with a uniform seed. -/
def cor_local_prg : Prop :=
  ∀ (L : LocalPRGFamily) (d b : ℕ) (tauPrime : ℝ) (tau : ℚ),
    L.Valid d tauPrime b → 0 < tau → (tau : ℝ) ≤ tauPrime →
    ∃ B : SPRG.Family, L.DirectInstance d tau B ∧
      (∀ mass : unitInterval, 0 < (mass : ℝ) →
        (∀ m, 0 < m → ∀ t eps, L.PointAt d b tau mass m t eps →
          let D := B.atLength m
          ∃ g : def_bits D.indexWidth → unitInterval,
            D.weightMean g = (mass : ℝ) ∧ (mass = 1 → ∀ I, g I = 1) ∧ D.WeightControls g t eps) ∧
        (∀ (a a' : ℝ) (onsetS : ℕ), 0 < a' → a' < a → L.Subexp d b mass a onsetS →
          ∃ nativeOnset, PRGSubexp B mass a' nativeOnset) ∧
        (∀ a : ℝ, 0 < a → L.Poly d b mass a → PRGPoly B mass a)) ∧
      ∀ (F : def_pairing) (P : PairingImplementation F) (c : ℚ) (jP : ℕ),
        P.Valid → 0 < c → 6 ≤ jP →
        ∃ C : MainConstruction, C.FixedParameters B P c jP ∧ ImplementsIO C.obfuscator ∧
          ∀ mass : unitInterval, 0 < (mass : ℝ) →
            C.SecureFrom B P c jP mass (L.PointAt d b tau mass) 1 ∧
            (∀ (a cP : ℝ) (onsetS onsetP : ℕ), (c : ℝ) ≤ a → (1 : ℝ) / jP ≤ cP →
              PRGSubexp B mass a onsetS → PairingSubexp F cP onsetP →
              MainSubexpConclusion C.obfuscator) ∧
            (∀ a cP : ℝ, (c : ℝ) ≤ a → (1 : ℝ) / jP ≤ cP →
              PRGPoly B mass a → PairingPoly F cP → MainPolyConclusion C.obfuscator)

end Obfuscation.Statements

end
