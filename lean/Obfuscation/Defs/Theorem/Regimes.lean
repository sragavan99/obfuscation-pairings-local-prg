module

public import Obfuscation.Defs.Theorem.PairingImplementation
public import Obfuscation.Statements.Assumptions.asm_bilateral
public import Obfuscation.Statements.Compiler.Asymptotic

/-!
Provenance: new-here — `thm:main`, `cor:main-subexp` and `cor:main-poly`.

One uniform obfuscator has perfect correctness on every tape and output size and tape
length bounded by a polynomial in λ+s. A fixed-pair test includes its fixed state in
its size. The two-stage formulation tests the padded challenge with the first stage's
state and header, and uses the same cap for the second stage. For polynomial caps the
input hardness exponents precede all caps, with the input rates and onsets quantified
per cap. Both conclusions take the obfuscator supplied by Theorem 1.
The output gap is 2^(−λ). The sub-exponential conclusion has one existential
onset, and the polynomial conclusion has an existential onset per cap.

Lean uses the compiler's power-of-(length+1) caps, which dominate polynomial
caps, and its real powers rounded down for integer sizes. The pair game is the
two-source game at rank two, width three and one column.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open scoped NNReal
open Obfuscation.Statements (subexponentialTestSize subexponentialGap asm_bilateral)

/-- Uniformity, all-tape correctness and the joint output and tape bound. -/
def ImplementsIO (O : IOFamily) : Prop :=
  IOUniform O ∧
  (∃ bound : Polynomial ℕ, ∀ lambda s n o, 0 < lambda → 0 < o →
    Nonempty (BoundedCircuit s n o) →
    (O lambda s n o).outSize + (O lambda s n o).coins ≤ bound.eval (lambda + s)) ∧
  ∀ lambda s n o, 0 < lambda → 0 < o → IOCorrect (O lambda s n o)

/-- The fixed-pair and the state-inclusive two-stage bounds at one security parameter. -/
def IOSecurityAt (O : IOFamily) (lambda t : ℕ) (eps : ℝ≥0) : Prop :=
  (∀ s n o, 0 < o → IOSecure (O lambda s n o) t eps) ∧
  ∀ A : IOAdversary O lambda, def_test t A.second →
    def_adv A.second (A.view false) (A.view true) ≤ eps

def PRGSubexp (B : SPRG.Family) (theta : unitInterval) (c : ℝ) (onset : ℕ) : Prop :=
  ∀ m, 0 < m → onset ≤ m →
    (B.atLength m).Secure theta (subexponentialTestSize m c) (subexponentialGap m c 1)

def PairingSubexp (F : def_pairing) (c : ℝ) (onset : ℕ) : Prop :=
  ∀ κ, 0 < κ → onset ≤ κ →
    asm_bilateral F κ 2 3 1 (subexponentialTestSize κ c) (subexponentialGap κ c 1)

def PRGPoly (B : SPRG.Family) (theta : unitInterval) (c : ℝ) : Prop :=
  ∀ b : ℕ, ∃ (rate : ℝ) (onset : ℕ), 0 < rate ∧ rate ≤ 1 ∧
    ∀ m, 0 < m → onset ≤ m →
      (B.atLength m).Secure theta ((m + 1) ^ b) (subexponentialGap m c rate)

def PairingPoly (F : def_pairing) (c : ℝ) : Prop :=
  ∀ b : ℕ, ∃ (rate : ℝ) (onset : ℕ), 0 < rate ∧ rate ≤ 1 ∧
    ∀ κ, 0 < κ → onset ≤ κ →
      asm_bilateral F κ 2 3 1 ((κ + 1) ^ b) (subexponentialGap κ c rate)

/-- The size-2^lambda conclusion together with the explicit polynomial-cap consequence in the last
sentence of `cor:main-subexp`. -/
def MainSubexpConclusion (O : IOFamily) : Prop :=
  ∃ onset : ℕ, 1 ≤ onset ∧
    (∀ lambda ≥ onset, IOSecurityAt O lambda (2 ^ lambda) (subexponentialGap lambda 1 1)) ∧
    ∀ (coefficient : ℝ) (degree : ℕ), 1 ≤ coefficient →
      ∀ lambda ≥ max onset (max 16 (max (2 * Nat.ceil (Real.logb 2 coefficient)) (16 * degree ^ 2))),
        IOSecurityAt O lambda (Nat.floor (coefficient * ((lambda + 1 : ℕ) : ℝ) ^ degree))
          (subexponentialGap lambda 1 1)

/-- One obfuscator has gap 2^(−λ) beyond an onset for each polynomial cap. -/
def MainPolyConclusion (O : IOFamily) : Prop :=
  ∀ b : ℕ, ∃ onset : ℕ, 1 ≤ onset ∧
    ∀ lambda ≥ onset, IOSecurityAt O lambda ((lambda + 1) ^ b) (subexponentialGap lambda 1 1)

end Obfuscation.Theorem

end
