module

public import Obfuscation.Defs.Theorem.LFNReduction
public import Obfuscation.Statements.lem_dslpn_lfn

/-!
Provenance: new-here — `cor:decision-sparse-lpn` and the linear predicate remark in [RVV24].

The sampler form of RVV24 Definition 7 has an exact law on weight-k rows, a
uniform bounded implementation, sample stretch ρ, and noise n^(-δ). Parity
gives a k-local function. The description circuit converts from the
row-major indicator matrix to the canonical address-and-table format. That
concrete overhead is charged once at each source challenge.

For the independent uniform row law, a strict sampler instead reduces
2n fair bits per row modulo binomial(n,k) and unranks the resulting index.
The resulting law dominates the ideal by λ₀=(1−2^(-n))^M, which is at least
1−M2^(-n). Pointwise domination keeps Good unchanged at mass λ₀µ and keeps the
same distinguishing gap. At all sufficiently large n, λ₀≥1/2. These bounds
use actual bounded randomness and allow an arbitrary fixed positive µ₀ read
from the assumed family. Both regimes remain conditional on source hardness.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Turing.MultiTapeTM
open scoped NNReal
open Obfuscation.Statements (subexponentialGap subexponentialTestSize)

structure SparseLPNFamily (k : ℕ) (rho : ℝ) where
  sampler : ∀ n, def_algo 0 (lfnStretch n rho * n)
  law : ∀ n, k ≤ n → PMF (SparseMat n (lfnStretch n rho) k)

namespace SparseLPNFamily

variable {k : ℕ} {rho : ℝ} (L : SparseLPNFamily k rho)

def Valid (b : ℕ) : Prop :=
  0 < k ∧ 0 < rho ∧
  ComputableInPolyTime (fun n => SPRG.samplerWord (L.sampler n)) encUnary encBits ∧
  (∀ n, 0 < n → LFNSamplerBounded (L.sampler n) ((n + 1) ^ b)) ∧
  ∀ n (hkn : k ≤ n), lfnSamplerLaw (L.sampler n) = (L.law n hkn).map sparseMatEncode

def SourceAt (delta : Set.Ioo (0 : ℝ) 1) (b : ℕ) (mu : unitInterval)
    (n t : ℕ) (eps : ℝ≥0) : Prop :=
  ∃ (hn : 0 < n) (hkn : k ≤ n), asm_dslpn (L.sampler n) (L.law n hkn)
    ((n + 1) ^ b) (lfnNoiseRate n hn delta) mu t eps

def Subexp (delta : Set.Ioo (0 : ℝ) 1) (b : ℕ) (mu : unitInterval)
    (c : ℝ) (onset : ℕ) : Prop :=
  ∀ n, 0 < n → onset ≤ n → L.SourceAt delta b mu n
    (subexponentialTestSize n c) (subexponentialGap n c 1)

def Poly (delta : Set.Ioo (0 : ℝ) 1) (b : ℕ) (mu : unitInterval) (c : ℝ) : Prop :=
  ∀ bTest : ℕ, ∃ (rate : ℝ) (onset : ℕ), 0 < rate ∧ rate ≤ 1 ∧
    ∀ n, 0 < n → onset ≤ n →
      L.SourceAt delta b mu n ((n + 1) ^ bTest) (subexponentialGap n c rate)

end SparseLPNFamily

structure SparseLPNEncoding {k : ℕ} {rho : ℝ} (L : SparseLPNFamily k rho) where
  description : ∀ n, def_circuit (lfnStretch n rho * n)
    (localDescLength n (lfnStretch n rho) k)
  lfnSampler : LFNSamplerFamily k rho
  lfnExponent : ℕ

namespace SparseLPNEncoding

variable {k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho} (E : SparseLPNEncoding L)

def Valid : Prop :=
  LFNUniform E.lfnSampler ∧ LFNBounded E.lfnSampler E.lfnExponent ∧
  (∀ n, 0 < n → ∀ _hkn : k ≤ n,
    let m := lfnStretch n rho
    (∀ A : SparseMat n m k,
      evalCircuit (E.description n) (sparseMatEncode A) = sparseDescription A) ∧
    ov_sp (n := n) (m := m) (k := k) (E.description n) ≤ sparsePostBound n m k ∧
    ∀ hn : 0 < n, E.lfnSampler n hn = prgLFNSampler (L.sampler n) (E.description n))

/-- Sparse LPN hardness at an active native length with a pointwise good mass
lower bound, charged for the LFN reduction and parity description. -/
def PointAt {A : ℕ} (R : LFNReduction A E.lfnSampler)
    (delta : Set.Ioo (0 : ℝ) 1) (b : ℕ) (mu0 : unitInterval)
    (m t : ℕ) (eps : ℝ≥0) : Prop :=
  ∃ active : lfnActivityOnset A ≤ m,
    let n := lfnDimension A m
    ∃ mu : unitInterval, (mu0 : ℝ) ≤ (mu : ℝ) ∧
      L.SourceAt delta b mu n
        (t + R.overhead m active + ov_sp (n := n) (m := lfnStretch n rho) (k := k)
          (E.description n)) eps

end SparseLPNEncoding

def rowDominationMass (n out : ℕ) : ℝ :=
  (1 - ((2 : ℝ) ^ n)⁻¹) ^ out

/-- Strict bounded sampling dominates uniform rows pointwise. Its lower bound
and explicit tape width are the estimates of `cor:decision-sparse-lpn` (ii) and
its proof. The mixture clause is that of `lem:lfn-dominate`. -/
def SparseLPNFamily.DominatesUniform {k : ℕ} {rho : ℝ} (L : SparseLPNFamily k rho) : Prop :=
  ∀ n, 0 < n → ∀ hkn : k ≤ n,
    let m := lfnStretch n rho
    let factor := rowDominationMass n m
    (L.sampler n).coins = 2 * n * m ∧
    1 - (m : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ factor ∧
    0 < factor ∧ factor ≤ 1 ∧
    (∀ A : SparseMat n m k, factor * ((sparseUniform hkn) A).toReal ≤
      ((L.law n hkn) A).toReal) ∧
    ∀ mu : unitInterval, ∃ mu' : unitInterval, (mu' : ℝ) = factor * (mu : ℝ) ∧
      ∀ G B : PMF (SparseMat n m k), sparseUniform hkn = lfnMixture mu G B →
        ∃ B', L.law n hkn = lfnMixture mu' G B'

end Obfuscation.Theorem

end
