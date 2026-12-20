module

public import Obfuscation.Defs.SPRG.TapeForm

/-!
Provenance: new-here — `lem:capacity`.

Let A and e be natural numbers and let Aτ > 2. There is Y₀ ≥ 32 such that
L(v^A)^e ≤ v for each integer v ≥ Y₀, where L(m) = ceil(log₂(m+2)). A power of
two Y₀ = 2^b suffices if Y₀ ≥ 32, b ≥ 2+2e and (A+3)^e(1+b)^e ≤ Y₀.
The same threshold gives v q(v^A) ≤ floor((v^A)^(1+τ)), so one output can
supply v children of the prescribed tape width. Lean uses exact natural ceilings
and floors and takes the power-of-two witness through its integer exponent b.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.SPRG

/-- `lem:capacity` gives a sufficient power-of-two threshold and the child tape bound. -/
def lem_capacity : Prop :=
  ∀ (A e : ℕ) (tau : ℝ), 2 < (A : ℝ) * tau →
    (∃ b : ℕ, 5 ≤ b ∧ 2 + 2 * e ≤ b ∧ (A + 3)^e * (1 + b)^e ≤ 2^b) ∧
    ∀ b : ℕ, 5 ≤ b → 2 + 2 * e ≤ b → (A + 3)^e * (1 + b)^e ≤ 2^b →
      ∀ v : ℕ, 2^b ≤ v →
        logLength (v^A)^e ≤ v ∧
        v * tapeLength (v^A) e ≤ outputLength (v^A) tau

end Obfuscation.Statements

end
