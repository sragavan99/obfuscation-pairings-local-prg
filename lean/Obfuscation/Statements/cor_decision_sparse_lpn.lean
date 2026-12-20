module

public import Obfuscation.Defs.Theorem.SparseLPNInstance
public import Obfuscation.Statements.cor_lfn
public import Obfuscation.Statements.lem_lfn_dominate

/-!
Provenance: new-here — `cor:decision-sparse-lpn` and [RVV24] on the linear predicate.
Lean charges for converting the matrix to the fixed address-and-table description.

For the sampler reading of decision sparse LPN, write µ₀>0 for the mass
lower bound and ρ>0 for the polynomial sample stretch.
[RVV24] observes that sparse LPN is LFN with a linear predicate over F₂.
Apply parity to the sampled matrix's rows and then the LFN construction.
The paper takes the matrix itself as the description, at no cost in test size
(`cor:decision-sparse-lpn` (i)). Lean uses an address-and-table description
instead, so the exact conversion charge ov_sp is added once to the LFN and
Theorem 1 test cap. The good mass and noise are
preserved. The encoding and LFN reduction precede the pairing and its
implementation. The Theorem 1 construction precedes the mass hypotheses.
The concrete transfer holds at each active native length
at security mass θ ≤ µ₀. The same construction gives the regime bounds when
c̄ ≤ c_S and 1/j_p ≤ c_P, with c_S the transferred PRG hardness power. The source
exponents may be arbitrary positive reals, with rates and onsets per cap
in the polynomial reading.

For the ideal uniform exact-weight row law, the bounded sampler has 2n
fair bits per row, and its law dominates the ideal by λ₀=(1−2^(−n))^M.
Thus λ₀≥1−M2^(−n). The same Good supports mass λ₀µ with the unchanged gap.
Once λ₀≥1/2 the constant mass lower bound becomes µ₀/2. The bounded row sampler
needs computable dimensions. The uniform ideal-row construction therefore takes a
polynomial-time procedure for the exact unary width floor(n^(1+ρ)).
The supplied-sampler branch allows all positive real ρ. Which reading of the
assumption holds is left open, as in the paper. The Theorem 1 composition uses
the Theorem 1 compiler.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem
open Turing.MultiTapeTM
open scoped NNReal

/-- `cor:decision-sparse-lpn` instantiates the LFN corollary by parity and gives the
same-Good bounded-sampling transfer for an ideal uniform matrix. -/
def cor_decision_sparse_lpn : Prop :=
  ∀ {k : ℕ} {rho : ℝ}, 0 < k → 0 < rho →
    (∀ (L : SparseLPNFamily k rho) (samplerExponent : ℕ), L.Valid samplerExponent →
      ∃ E : SparseLPNEncoding L, E.Valid ∧
        ∀ (delta : Set.Ioo (0 : ℝ) 1) (A : ℕ),
          Nat.ceil (13 / (delta : ℝ)) ≤ A → Nat.ceil (2 / rho) ≤ A →
          ∃ R : LFNReduction A E.lfnSampler, R.Valid ∧ R.Transfers delta ∧
            ∀ (F : def_pairing) (P : PairingImplementation F), P.Valid →
            ∀ (c : ℚ) (jP : ℕ), 0 < c → 6 ≤ jP →
              ∃ C : MainConstruction, C.FixedParameters R.block P c jP ∧ ImplementsIO C.obfuscator ∧
                ∀ theta mu0 : unitInterval, 0 < (theta : ℝ) → (theta : ℝ) ≤ (mu0 : ℝ) →
                  C.SecureFrom R.block P c jP theta (E.PointAt R delta samplerExponent mu0) 2 ∧
                  (∀ (a cP : ℝ) (onsetS onsetP : ℕ), 0 < a → 0 < cP →
                    L.Subexp delta samplerExponent mu0 a onsetS → PairingSubexp F cP onsetP →
                    (∃ nativeOnset, PRGSubexp R.block theta (a / 2) nativeOnset) ∧
                    ((c : ℝ) ≤ a / 2 → (1 : ℝ) / jP ≤ cP → MainSubexpConclusion C.obfuscator)) ∧
                  (∀ c0 cP : ℝ, 0 < c0 → 0 < cP →
                    L.Poly delta samplerExponent mu0 c0 → PairingPoly F cP →
                    PRGPoly R.block theta (c0 / 2) ∧
                    ((c : ℝ) ≤ c0 / 2 → (1 : ℝ) / jP ≤ cP → MainPolyConclusion C.obfuscator))) ∧
    (ComputableInPolyTime (fun n => lfnStretch n rho) encUnary encUnary →
      ∃ (L : SparseLPNFamily k rho) (samplerExponent massTransferOnset : ℕ),
        L.Valid samplerExponent ∧ L.DominatesUniform ∧
        (∀ n ≥ massTransferOnset, (1 : ℝ) / 2 ≤ rowDominationMass n (lfnStretch n rho)) ∧
        ∀ (delta : Set.Ioo (0 : ℝ) 1) (mu : unitInterval) n (hn : 0 < n) (hkn : k ≤ n)
          (t : ℕ) (eps : ℝ≥0),
          dslpn_uniform_secure (m := lfnStretch n rho) hkn (lfnNoiseRate n hn delta) mu t eps →
          ∃ mu' : unitInterval, (mu' : ℝ) = rowDominationMass n (lfnStretch n rho) * (mu : ℝ) ∧
            L.SourceAt delta samplerExponent mu' n t eps)

end Obfuscation.Statements

end
