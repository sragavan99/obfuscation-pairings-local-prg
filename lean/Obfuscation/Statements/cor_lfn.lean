module

public import Obfuscation.Statements.lem_lfn_to_sprg
public import Obfuscation.Statements.thm_main
public import Obfuscation.Statements.cor_main_subexp
public import Obfuscation.Statements.cor_main_poly

/-!
Provenance: new-here — `cor:lfn`.
Lean composes the bounded-sampler LFN reduction with the compiler.

Use locality k, sample stretch ρ, noise exponent δ and the bounded uniform
LFN sampler from [RVV24] Definition 8, read with the exact sampling convention
of `asm:lfn`. The concrete transfer holds at active
lengths. The reduction is fixed
before the pairing and its implementation. For each valid implementation and
choice of construction parameters, one construction serves every lower bound
µ₀ and every θ in (0,µ₀]. At every native m in Λ(Ξ) used by Theorem 1 require
activity and good mass at least µ₀ at dimension N(m). LFN at each
such dimension at cap t+q_B(w)+q(m) and gap ε, and bilateral 2-Lin at cap
t+q_P(w) and gap ε_P, give the gap
2^(n²) p_L(w) (2ε+ε_P) + η. Lean uses the displayed loss majorant for
loss(Ξ), and the statistical term uses the chosen θ.

The simultaneous sub-exponential input bundle yields c_S = a/2 for the
structured-seed PRG. The polynomial bundle yields c_S = c₀/2 fixed before
the cap, with the rate and onset assigned per cap. Under the separate input
for the paper's reading (R1), with a fixed decomposition, one projected weight
works at each native length for all polynomial caps with rate one. In both
regimes the active length and mass onsets are absorbed into the native security
onset. The bundles include the sampler bounds. The regime bounds apply to the
same construction at parameter choices c̄ ≤ c_S and 1/j_p ≤ c_P, with c_S the
transferred PRG hardness power. The source law is the exact law of the bounded
sampler. The ideal uniform sparse row instance uses domination. The concrete iO scale is the one
chosen for `thm_main`, with the activity and mass constraints in the source
hypothesis at each native length.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem

/-- `cor:lfn` instantiates Theorem 1 on the active LFN lengths in either regime. -/
def cor_lfn : Prop :=
  ∀ {k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho) (delta : Set.Ioo (0 : ℝ) 1)
    (A samplerExponent : ℕ),
    0 < k → 0 < rho →
    Nat.ceil (13 / (delta : ℝ)) ≤ A → Nat.ceil (2 / rho) ≤ A →
    LFNUniform S → LFNBounded S samplerExponent →
    ∃ R : LFNReduction A S, R.Valid ∧ R.Transfers delta ∧
      ∀ (F : def_pairing) (P : PairingImplementation F), P.Valid →
      ∀ (c : ℚ) (jP : ℕ), 0 < c → 6 ≤ jP →
        ∃ C : MainConstruction, C.FixedParameters R.block P c jP ∧ ImplementsIO C.obfuscator ∧
          ∀ theta mu0 : unitInterval, 0 < (theta : ℝ) → (theta : ℝ) ≤ (mu0 : ℝ) →
            C.SecureFrom R.block P c jP theta (R.PointAt delta mu0) 2 ∧
            (∀ (a cP : ℝ) (onsetS onsetP : ℕ),
              LFNSubexpFamily S delta mu0 a onsetS samplerExponent →
              0 < cP → PairingSubexp F cP onsetP →
              (∃ nativeOnset, PRGSubexp R.block theta (a / 2) nativeOnset) ∧
              ((c : ℝ) ≤ a / 2 → (1 : ℝ) / jP ≤ cP → MainSubexpConclusion C.obfuscator)) ∧
            (∀ c0 cP : ℝ, LFNPolyFamily S delta mu0 c0 samplerExponent →
              0 < cP → PairingPoly F cP → PRGPoly R.block theta (c0 / 2) ∧
              ((c : ℝ) ≤ c0 / 2 → (1 : ℝ) / jP ≤ cP → MainPolyConclusion C.obfuscator)) ∧
            (∀ (D : LFNFixedMixtures S) (massOnset : ℕ) (c0 : ℝ),
              D.Poly delta mu0 massOnset c0 →
              R.FixedPolyTransfer theta D massOnset c0 ∧
              ∀ cP : ℝ, 0 < cP → PairingPoly F cP →
                (c : ℝ) ≤ c0 / 2 → (1 : ℝ) / jP ≤ cP → MainPolyConclusion C.obfuscator)

end Obfuscation.Statements

end
