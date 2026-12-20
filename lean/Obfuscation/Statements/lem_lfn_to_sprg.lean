module

public import Obfuscation.Defs.Theorem.LFNReduction

/-!
Provenance: new-here — `lem:lfn-to-sprg`.
Lean charges the circuit size of the re-encoding processor.

Fix LFN locality k ≥ 1, stretch ρ > 0, noise power δ in (0,1), a uniform
bounded sampler and A ≥ max(ceil(13/δ), ceil(2/ρ)). The resulting structured-seed
PRG has arity k+2A, stretch 1/(2(A+1)), empty public string, a tape of length m,
and a sampler of circuit size at most 4m+2, with e₀ = 4. At m ≥ 2^((2A+3)(A+1))
put N = 2^(A floor(floor(log₂ m)/(A+1))). Concrete LFN at N, source cap
t+q(m), gap ε and mass µ supplies a single weight on the sampler's index
pushforward of expectation exactly µ and gives the signed gap 2µε
(in fact exp(1/2)µε). The transfer specifies the projected weight
`eq:projected-weight` for each decomposition witnessing the assumption.
The same weight gives the bound 2ε at any θ ≤ µ.

The size counts each input port, output port, gate and the incidence at the
head of each wire. The reduction charges for the actual processor with the
fixed-length description encoding. The sampler and index map exist at all
lengths, with an all-zero branch below the active threshold. The source
security implication is asserted only on the active branch.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem

/-- `lem:lfn-to-sprg` gives the structured-seed PRG with concrete active-length security. -/
def lem_lfn_to_sprg : Prop :=
  ∀ {k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho)
    (delta : Set.Ioo (0 : ℝ) 1) (A samplerExponent : ℕ),
    0 < k → 0 < rho →
    Nat.ceil (13 / (delta : ℝ)) ≤ A → Nat.ceil (2 / rho) ≤ A →
    LFNUniform S → LFNBounded S samplerExponent →
    ∃ R : LFNReduction A S, R.Valid ∧ R.Transfers delta

end Obfuscation.Statements

end
