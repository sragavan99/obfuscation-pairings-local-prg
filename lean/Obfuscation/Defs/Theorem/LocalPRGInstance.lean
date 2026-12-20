module

public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Statements.Assumptions.asm_noisy_local_prg

/-!
Provenance: new-here — `cor:local-prg`.
The Lean instance represents the sampled index with a fixed unary header.

The local generator's index sampler and evaluator are bounded and uniformly
printed. Every output at each supported index is local, and its output length
covers the prescribed stretch. The direct structured-seed instance keeps the
first floor(m^(1+τ)) outputs, τ ≤ τ', and uses an identity seed sampler. The
source test pays the unused output ports. At mass one the source game is
asm_local_prg. The fixed smaller-mass variant uses the Good/Bad decomposition
of [RVV24] Definition 5 and zero noise.

Wire receives the unary length and uses it to skip the fixed header on the
index. The original sampler supplies the fair tape and the index suffix.
In the source test the extra input ports of the header
are replaced by constant gates, with their old incidences. The certificate
for the uniform canonical-description procedure is in `lem:canonical-description`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Turing.MultiTapeTM
open scoped NNReal
open Obfuscation.Statements (subexponentialGap subexponentialTestSize)

structure LocalPRGFamily where
  indexWidth : ℕ → ℕ
  outputWidth : ℕ → ℕ
  sampler : ∀ n, def_algo 0 (indexWidth n)
  evaluator : ∀ n, def_circuit (indexWidth n + n) (outputWidth n)

def LocalPRGFamily.circuitWords (L : LocalPRGFamily) (n : ℕ) : List Bool :=
  encList encBits [SPRG.samplerWord (L.sampler n), circuitWord (L.evaluator n)]

def LocalPRGFamily.Valid (L : LocalPRGFamily) (d : ℕ) (tauPrime : ℝ) (b : ℕ) : Prop :=
  0 < d ∧ 0 < tauPrime ∧ ComputableInPolyTime L.circuitWords encUnary encBits ∧
  ∀ n, 0 < n →
    SPRG.outputLength n tauPrime ≤ L.outputWidth n ∧
    LFNSamplerBounded (L.sampler n) ((n + 1) ^ b) ∧
    circuitSize (L.evaluator n) ≤ (n + 1) ^ b ∧
    prgLocality (L.sampler n) (L.evaluator n) d

def LocalPRGFamily.SourceAt (L : LocalPRGFamily) (d b : ℕ) (mass : unitInterval)
    (n t : ℕ) (eps : ℝ≥0) : Prop :=
  if mass = 1 then
    asm_local_prg (L.sampler n) (L.evaluator n) d ((n + 1) ^ b) ((n + 1) ^ b) t eps
  else
    asm_noisy_local_prg (L.sampler n) (L.evaluator n) d ((n + 1) ^ b) ((n + 1) ^ b)
      0 mass t eps

def LocalPRGFamily.PointAt (L : LocalPRGFamily) (d b : ℕ) (tau : ℚ)
    (mass : unitInterval) (n t : ℕ) (eps : ℝ≥0) : Prop :=
  L.SourceAt d b mass n (t + (L.outputWidth n - SPRG.outputLength n (tau : ℝ))) eps

def LocalPRGFamily.Subexp (L : LocalPRGFamily) (d b : ℕ) (mass : unitInterval)
    (c : ℝ) (onset : ℕ) : Prop :=
  ∀ n, 0 < n → onset ≤ n → L.SourceAt d b mass n
    (subexponentialTestSize n c) (subexponentialGap n c 1)

def LocalPRGFamily.Poly (L : LocalPRGFamily) (d b : ℕ) (mass : unitInterval) (c : ℝ) : Prop :=
  ∀ bTest : ℕ, ∃ (rate : ℝ) (onset : ℕ), 0 < rate ∧ rate ≤ 1 ∧
    ∀ n, 0 < n → onset ≤ n →
      L.SourceAt d b mass n ((n + 1) ^ bTest) (subexponentialGap n c rate)

/-- Unary public length header followed by the original sampled index. -/
def headerIndex {width : ℕ} (n : ℕ) (I : def_bits width) : def_bits (n + 1 + width) :=
  bitsAppend (fun j : Fin (n + 1) => decide (j.val < n)) I

/-- The original sampler, evaluator, fixed prefix and identity seed in the SPRG format. -/
def LocalPRGFamily.DirectInstance (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (B : SPRG.Family) : Prop :=
  B.Valid ∧ B.arity = d ∧ B.stretch = (tau : ℝ) ∧ B.costExponent = 3 ∧
  ∀ n, 0 < n →
    let D := B.atLength n
    D.publicCapacity = 0 ∧ (∀ I, D.publicString I = []) ∧
    circuitSize D.seedSampler.circuit = 3 * n ∧
    (∃ hq : n = D.seedSampler.coins, ∀ I (seed : def_bits n),
      D.seedSampler.run (D.publicInput I) (cast (congrArg def_bits hq) seed) = seed) ∧
    ∃ (hw : n + 1 + L.indexWidth n = D.indexWidth)
      (hout : SPRG.outputLength n B.stretch ≤ L.outputWidth n),
      D.idSampler.coins = (L.sampler n).coins ∧
      D.indexLaw = (lfnSamplerLaw (L.sampler n)).map
        (fun I => cast (congrArg def_bits hw) (headerIndex n I)) ∧
      ∀ I ∈ (lfnSamplerLaw (L.sampler n)).support, ∀ seed (j : Fin (SPRG.outputLength n B.stretch)),
        D.evaluate (cast (congrArg def_bits hw) (headerIndex n I)) seed j =
          localPRGEval (L.evaluator n) I seed (Fin.castLE hout j)

end Obfuscation.Theorem

end
