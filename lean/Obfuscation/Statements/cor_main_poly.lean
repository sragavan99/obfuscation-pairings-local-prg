module

public import Obfuscation.Defs.Theorem.Regimes
public import Obfuscation.Statements.thm_main

/-!
Provenance: new-here — `cor:main-poly` and [BV15] Theorems 3.2–3.3.
The obfuscator is the compiler whose proof `thm_compiler` checks the [BV15] theorems.
For each cap, Lean asserts only that an onset exists, in place of the explicit
onset λ_Q that the paper gives.

Fix a rational stretch, a positive rational construction power c̄ and j_p ≥ 6.
Theorem 1 gives a construction before the security premises. Assume positive
hardness powers c_S and c_P with c̄ ≤ c_S and 1/j_p ≤ c_P for the structured-seed PRG
at mass θ and bilateral 2-Lin. At every polynomial test cap, a positive rate
and an onset give a sub-exponential gap in the relevant native parameter.
This construction has gap 2^(−λ) at each polynomial cap beyond an onset
for that cap. The second-stage cap includes state when the first stage chooses Ξ.

The powers of (length+1) dominate polynomial caps. The choice
j_p = max(6, ⌈1/c_P⌉) satisfies the pairing power inequality. The lower bounds
on native lengths and group parameters absorb the input rates into the onset
for each cap.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem

/-- `cor:main-poly` is the polynomial-cap corollary of Theorem 1. -/
def cor_main_poly : Prop :=
  ∀ (B : SPRG.Family) (F : def_pairing) (P : PairingImplementation F) (c : ℚ) (jP : ℕ),
    B.Valid → P.Valid → (∃ tau : ℚ, (tau : ℝ) = B.stretch) →
    0 < c → 6 ≤ jP →
    ∃ C : MainConstruction,
      C.FixedParameters B P c jP ∧ ImplementsIO C.obfuscator ∧
      ∀ theta : unitInterval, 0 < (theta : ℝ) →
        C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1 ∧
        ∀ cS cP : ℝ, (c : ℝ) ≤ cS → (1 : ℝ) / jP ≤ cP →
          PRGPoly B theta cS → PairingPoly F cP → MainPolyConclusion C.obfuscator

end Obfuscation.Statements

end
