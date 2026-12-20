module

public import Obfuscation.Defs.Theorem.Regimes
public import Obfuscation.Statements.thm_main

/-!
Provenance: new-here — `cor:main-subexp` and [BV15] Theorems 3.2–3.3.
The obfuscator is the compiler whose proof `thm_compiler` checks the [BV15] theorems.
The statement uses the compiler's fixed-pair and state-inclusive games and
the explicit bound for caps K₂(λ+1)^a' in the last sentence of `cor:main-subexp`.
It asserts only that a security onset exists, in place of the explicit onset λ₀
that the paper gives.

Fix a rational stretch, a positive rational construction power c̄ and j_p ≥ 6.
Theorem 1 gives a construction before the security premises. For every positive
mass θ and hardness powers with c̄ ≤ c_S and 1/j_p ≤ c_P, assume the respective
onsets. At each length beyond its onset the structured-seed PRG and bilateral
2-Lin withstand size 2 to the corresponding hardness power with inverse gap.
This construction then has gap at most 2^(-λ) for tests of size
at most 2^λ, state included, at every sufficiently large λ. For the bound
K₂(λ+1)^a' on the second stage, K₂ ≥ 1, the last sentence of `cor:main-subexp`
gives the displayed maximum
in MainSubexpConclusion. The state-inclusive game allows the first stage to
choose the shape Ξ and uses the averaging in `def:io`.

One choice is j_p = max(6, ⌈1/c_P⌉).
The size 2^λ includes the bound 2^(λ^e) for 0 < e ≤ 1.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem

/-- `cor:main-subexp` is the simultaneous size-and-gap corollary of Theorem 1. -/
def cor_main_subexp : Prop :=
  ∀ (B : SPRG.Family) (F : def_pairing) (P : PairingImplementation F) (c : ℚ) (jP : ℕ),
    B.Valid → P.Valid → (∃ tau : ℚ, (tau : ℝ) = B.stretch) →
    0 < c → 6 ≤ jP →
    ∃ C : MainConstruction,
      C.FixedParameters B P c jP ∧ ImplementsIO C.obfuscator ∧
      ∀ theta : unitInterval, 0 < (theta : ℝ) →
        C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1 ∧
        ∀ (cS cP : ℝ) (onsetS onsetP : ℕ), (c : ℝ) ≤ cS → (1 : ℝ) / jP ≤ cP →
          PRGSubexp B theta cS onsetS → PairingSubexp F cP onsetP →
          MainSubexpConclusion C.obfuscator

end Obfuscation.Statements

end
