module

public import Obfuscation.Defs.FE1.XorGenerator
public import Obfuscation.Defs.Theorem.MainConstruction

/-!
Provenance: new-here — `lem:xor-generator` and `rem:prg-from-hypothesis`.
Related uses of XOR are in [RVV24] §2.3, [JLS22] Remark 3.1 and [LM18] §8.

Lean fixes the padded tape exponent before all native lengths and uses a
natural polynomial evaluated at the sum of the three parameters plus one
as the majorant. The paper uses the coefficient min(h, 1/θ), where the Lean
statement `rem_prg_from_hypothesis` uses the geometric sum σ_h(θ) ≤ min(h, 1/θ).
The tape-fit proof is an encoding parameter supplied by the valid family
and e ≥ e₀. The reserve is 3rhq(m) + floor(m^(1+τ)). The Lean statement
`rem_prg_from_hypothesis` charges for a compilation of the raw index as well.
The outer tree iterates this XOR step.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.FE1 Obfuscation.Theorem
open scoped NNReal

/-- `lem:xor-generator` states the full-security loss after XOR over independent indices. -/
def lem_xor_generator : Prop :=
  ∀ (B : SPRG.Family) (e : ℕ), B.Valid → B.costExponent ≤ e →
    ∃ majorant : Polynomial ℕ,
      (∀ m h r, xorReserve B e m h r ≤ majorant.eval (m + h + r + 1)) ∧
      ∀ (m h r : ℕ), 0 < m → 0 < h → 0 < r → 2 ≤ r * h →
        let q := SPRG.tapeLength m e
        let out := SPRG.outputLength m B.stretch
        let D := B.atLength m
        ∀ (hq : D.seedSampler.coins ≤ q) (fit : r * h * q ≤ out),
          ∀ (t : ℕ) (eps : ℝ≥0) (theta : unitInterval), eps ≤ 1 → 0 < (theta : ℝ) →
            D.Secure theta (t + xorReserve B e m h r) eps →
              XorSecure (h := h) D hq fit t
                (Real.toNNReal (min (h : ℝ) (1 / (theta : ℝ))) * eps +
                  MainConstruction.badMass theta h)

end Obfuscation.Statements

end
