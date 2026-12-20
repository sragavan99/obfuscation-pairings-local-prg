module

public import Obfuscation.Defs.LFN.Laws
public import Obfuscation.Statements.Compiler.Asymptotic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
Provenance: published-definition — [RVV24] Definition 8 and `asm:lfn`.
Lean fixes a concrete cap and gap and uses the exact law of a supplied
bounded-coin sampler. Its circuit-size bound and uniform printing are separate
predicates, conjoined only in the family bundles; `asm_lfn` itself carries
neither. The descriptions have a fixed address-and-table encoding. The family
predicates track the sampler's circuit size and uniform printing separately and
bundle them with the corresponding non-uniform security statement.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Turing.MultiTapeTM
open Statements
open scoped NNReal

/-- `def:lfn-secure` requires a single decomposition Λ = µ Good + (1−µ) Bad at the given
cap and gap, with positive output width, locality and good mass. A test sees the description
sampled from Good and labels that are either the function on a uniform seed with independent
Bernoulli noise or independent uniform bits. The decomposition precedes all tests in
`def_indist`. A cap smaller than the view's bit width plus two admits no test. -/
def lfn_secure {n m d : ℕ} (hn : 0 < n) (Λ : PMF (LocalDesc n m d))
    (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0) : Prop :=
  0 < m ∧ 0 < d ∧ 0 < (mu : ℝ) ∧
    ∃ G B : PMF (LocalDesc n m d), Λ = lfnMixture mu G B ∧
      def_indist t eps (lfnPlanted hn eta G) (lfnRand (n := n) (d := d) G)

/-- The exact output law of the no-input sampler on an independent fair tape. -/
def lfnSamplerLaw {w : ℕ} (S : def_algo 0 w) : BitLaw w :=
  S.law Fin.elim0

/-- A concrete circuit-size bound on the sampler. -/
def LFNSamplerBounded {w : ℕ} (S : def_algo 0 w) (sS : ℕ) : Prop :=
  circuitSize S.circuit ≤ sS

/-- `asm:lfn` instantiates the concrete predicate with the exact output law of the supplied
zero-input sampler on a uniform tape. `LFNSamplerBounded` gives its circuit-size cap. -/
def asm_lfn {n m d : ℕ} (hn : 0 < n) (S : def_algo 0 (localDescLength n m d))
    (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0) : Prop :=
  lfn_secure (m := m) (d := d) hn (lfnSamplerLaw S) eta mu t eps

/-- The integer output length at the real stretch exponent `tau`. -/
def lfnStretch (n : ℕ) (tau : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) ^ (1 + tau))

/-- Exact inverse-polynomial noise for positive seed lengths. -/
def lfnNoiseRate (n : ℕ) (hn : 0 < n) (delta : Set.Ioo (0 : ℝ) 1) : unitInterval :=
  ⟨(n : ℝ) ^ (-(delta : ℝ)), Real.rpow_nonneg (Nat.cast_nonneg _) _,
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn) (neg_nonpos.mpr delta.property.1.le)⟩

/-- One sampler at each positive seed length, with its prescribed output width. -/
abbrev LFNSamplerFamily (d : ℕ) (tau : ℝ) :=
  (n : ℕ) → 0 < n → def_algo 0 (localDescLength n (lfnStretch n tau) d)

/-- Polynomial caps and sub-exponential gaps, with the exponent fixed before the cap and with
rate and onset per cap. Individual bounds below the input width plus two admit no test.
The assertion quantifies over every polynomial cap. -/
def LFNPoly {d : ℕ} {tau : ℝ} (S : LFNSamplerFamily d tau) (delta : Set.Ioo (0 : ℝ) 1)
    (mu0 : unitInterval) (c : ℝ) : Prop :=
  0 < d ∧ 0 < tau ∧ 0 < (mu0 : ℝ) ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ b : ℕ, ∃ (rate : ℝ) (onset : ℕ), 0 < rate ∧ rate ≤ 1 ∧
      ∀ n (hn : 0 < n), onset ≤ n →
        asm_lfn (m := lfnStretch n tau) (d := d) hn (S n hn) (lfnNoiseRate n hn delta)
          mu0 ((n + 1) ^ b) (subexponentialGap n c rate)

/-- A simultaneous sub-exponential cap and gap at the supplied exponent and onset. -/
def LFNSubexp {d : ℕ} {tau : ℝ} (S : LFNSamplerFamily d tau) (delta : Set.Ioo (0 : ℝ) 1)
    (mu0 : unitInterval) (c : ℝ) (onset : ℕ) : Prop :=
  0 < d ∧ 0 < tau ∧ 0 < (mu0 : ℝ) ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ n (hn : 0 < n), onset ≤ n →
      asm_lfn (m := lfnStretch n tau) (d := d) hn (S n hn) (lfnNoiseRate n hn delta)
        mu0 (subexponentialTestSize n c) (subexponentialGap n c 1)

/-- Print the tape width in unary so the printed size accounts for every input port. -/
def lfnSamplerDescription {w : ℕ} (S : def_algo 0 w) : List Bool :=
  encList encBits [encUnary S.coins, circuitWord S.circuit]

/-- One deterministic polynomial-time machine prints the sampler from each positive unary length. -/
def LFNUniform {d : ℕ} {tau : ℝ} (S : LFNSamplerFamily d tau) : Prop :=
  ∃ printSampler : ℕ → List Bool,
    ComputableInPolyTime printSampler encUnary encBits ∧
      ∀ n (hn : 0 < n), printSampler n = lfnSamplerDescription (S n hn)

/-- At each positive input length n the sampler has circuit size at most (n+1)^b. -/
def LFNBounded {d : ℕ} {tau : ℝ} (S : LFNSamplerFamily d tau) (b : ℕ) : Prop :=
  ∀ n (hn : 0 < n), LFNSamplerBounded (S n hn) ((n + 1) ^ b)

/-- The polynomial-cap reading bundles the concrete gap family, deterministic polynomial-time
printing and a polynomial circuit-size bound for the sampler. It reads [RVV24] Definition 8
with the exact sampling convention of `asm:lfn`. -/
def LFNPolyFamily {d : ℕ} {tau : ℝ} (S : LFNSamplerFamily d tau)
    (delta : Set.Ioo (0 : ℝ) 1) (mu0 : unitInterval) (c : ℝ) (b : ℕ) : Prop :=
  LFNPoly S delta mu0 c ∧ LFNUniform S ∧ LFNBounded S b

/-- The simultaneous size-and-gap reading with the same sampler conditions and explicit onset.
This is the paper's size reading (R2), with the exact sampling convention of `asm:lfn`: the
security law is the sampler's exact output law. -/
def LFNSubexpFamily {d : ℕ} {tau : ℝ} (S : LFNSamplerFamily d tau)
    (delta : Set.Ioo (0 : ℝ) 1) (mu0 : unitInterval) (c : ℝ) (onset b : ℕ) : Prop :=
  LFNSubexp S delta mu0 c onset ∧ LFNUniform S ∧ LFNBounded S b

end Obfuscation

end
