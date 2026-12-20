module

public import Obfuscation.Defs.Indist
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Provenance: new-here — `def:sprg` and `rem:sprg-comparison`. The hypothesis varies the structured-seed
PRGs of [RVV24, Definitions 9–13] and the structured-seed local PRGs of
[ABCM25, Definition 4.7].

At every positive length m, a fixed bounded random tape samples an index I. Wire takes
unary m, the public index and an output position. Its row gives d addresses and a Boolean table,
which agrees with the generator for every m-bit seed. Repetitions are allowed. The single
family-wide arity d is positive and the Boolean output width is floor(m^(1+τ)), τ > 0.
The seed sampler reads only the length, π(I) and an independent fair tape. The raw
public string, the tape and the sampler circuit size are each bounded by m log₂(m+2)^e₀.
IdSamp, Wire and π take polynomial time, with unary m also available to π. The sampler
runs and its circuit prints in deterministic polynomial time.
The sampler may have any depth consistent with that circuit size bound.

At a specified length and (t, ε), there is one weight g(I) in [0,1], of mean at least θ > 0,
such that the absolute value of the signed expected test gap times g(I) is at most ε
for every deterministic test of size at most t. The test receives I. The real use
samples the seed from the independent seed tape, and the ideal use gives independent fair
output bits. The witness may be chosen at each concrete cap and gap and is absent from all
algorithms. The concrete predicate imposes no hardness onset.
The threshold θ belongs to security and can vary for the same family and algorithms.

[RVV24, Definitions 9–13] give SdSamp only the output length M and describe
decompression by constant-degree integer polynomials with polynomial locality in M.
Lean gives SdSamp π(I), uses constant-locality truth tables and requires exact row
agreement on all seeds at each supported index. RVV24 requires Boolean output on the
sampler's support. Its O(M^(1−α)) sampler circuit bound follows for any
0 < α < τ/(1+τ) from the m·polylog(m) circuit bound at M = floor(m^(1+τ)).
At a fixed length and cap, a Good/Bad mixture of mass µ and gap ε gives a weight
of mean µ and gap µε. A weight of mean at least θ gives a Good/Bad mixture at its
mean mass with gap at most ε/θ.

[ABCM25, Definition 4.7] already has constant locality in its NC⁰ form and gives
SampleSeed the public parameters pp. Lean restricts that input to π(I) and bounds
the public string, tape and circuit size. Definition 4.7 requires polynomial time,
with a stronger running-time bound in its optional strong polynomial stretch form.
Its (T, ε, δ) security bounds the probability over pp that the advantage exceeds
ε for each adversary of size at most T, so the exceptional set can depend on
the adversary. If one good set of mass at least 1−δ > 0 works for all tests, as
in the wording of ABCM25 §2, its indicator gives the weighted clause at
θ = 1−δ with gap ε in the same game. The Lean signed average permits
cancellation across public parameters.

The raw row carries its arity so the arity and evaluation conditions can be
checked separately on supported indices. Indices have a fixed width at each
length, and the bounded IdSamp law uses a uniformly printed circuit. The sampler
takes a length-framed encoding of the raw public string. The machine agreements
use the same circuit and word encodings as the rest of the construction.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Turing.MultiTapeTM
open Cslib.Probability.PMF (expect)
open scoped NNReal

/-- The output width at the family's fixed stretch. -/
def outputLength (m : ℕ) (tau : ℝ) : ℕ :=
  Nat.floor ((m : ℝ) ^ (1 + tau))

/-- The raw public row returned by Wire, with zero-based seed addresses in Lean. -/
structure Row (m : ℕ) where
  arity : ℕ
  addresses : Fin arity → Fin m
  table : def_bits arity → Bool

def Row.eval {m : ℕ} (W : Row m) (seed : def_bits m) : Bool :=
  W.table (fun j => seed (W.addresses j))

/-- Read a fixed-width binary field in the cslib least-significant-bit-first order. -/
def binaryField (width value : ℕ) : def_bits width :=
  (BitString.equivFin width).symm
    ⟨value % 2 ^ width, Nat.mod_lt _ (pow_pos (by decide) _)⟩

def framedWidth (capacity : ℕ) : ℕ :=
  Nat.clog 2 (capacity + 1) + capacity

/-- Length followed by the public string and right zero padding. On valid inputs the
length fits exactly. -/
def frame (capacity : ℕ) (publicString : List Bool) : def_bits (framedWidth capacity) :=
  bitsAppend (binaryField (Nat.clog 2 (capacity + 1)) publicString.length)
    (fun i => publicString[i.val]?.getD false)

/-- Public index sampler, raw wiring and private seed sampler at a single length.
Only the public string encoding is an input to the seed sampler besides its tape. -/
structure AtLength (m out : ℕ) where
  indexWidth : ℕ
  idSampler : def_algo 0 indexWidth
  wire : def_bits indexWidth → Fin out → Row m
  evaluate : def_bits indexWidth → def_bits m → def_bits out
  publicCapacity : ℕ
  publicString : def_bits indexWidth → List Bool
  seedSampler : def_algo (framedWidth publicCapacity) m

namespace AtLength

variable {m out : ℕ}

def indexLaw (B : AtLength m out) : BitLaw B.indexWidth :=
  B.idSampler.law Fin.elim0

def publicInput (B : AtLength m out) (I : def_bits B.indexWidth) :
    def_bits (framedWidth B.publicCapacity) :=
  frame B.publicCapacity (B.publicString I)

/-- Draw the private seed using an independent fair tape after fixing the public string. -/
def seedLaw (B : AtLength m out) (I : def_bits B.indexWidth) : BitLaw m :=
  B.seedSampler.law (B.publicInput I)

def FixedArity (B : AtLength m out) (d : ℕ) : Prop :=
  ∀ I ∈ B.indexLaw.support, ∀ j, (B.wire I j).arity = d

def Exact (B : AtLength m out) : Prop :=
  ∀ I ∈ B.indexLaw.support, ∀ seed j, B.evaluate I seed j = (B.wire I j).eval seed

/-- The three real seed-sampler bounds before rounding up to the padded tape envelope.
The representation capacity suffices on the support of IdSamp. -/
def SeedCosts (B : AtLength m out) (e₀ : ℕ) : Prop :=
  let budget := (m : ℝ) * Real.logb 2 ((m : ℝ) + 2) ^ e₀
  (∀ I ∈ B.indexLaw.support,
    (B.publicString I).length ≤ B.publicCapacity ∧ ((B.publicString I).length : ℝ) ≤ budget) ∧
  (B.seedSampler.coins : ℝ) ≤ budget ∧ (circuitSize B.seedSampler.circuit : ℝ) ≤ budget

/-- The actual signed real-minus-ideal conditional acceptance difference. -/
def conditionalGap (B : AtLength m out) (D : def_circuit (B.indexWidth + out) 1)
    (I : def_bits B.indexWidth) : ℝ :=
  let accept := fun y => BitString.bitVal ℝ (evalCircuit D (bitsAppend I y) 0)
  expect (B.seedLaw I) (fun s => accept (B.evaluate I s)) - expect (uniformBits out) accept

def weightMean (B : AtLength m out) (g : def_bits B.indexWidth → unitInterval) : ℝ :=
  expect B.indexLaw (fun I => (g I : ℝ))

def weightedGap (B : AtLength m out) (g : def_bits B.indexWidth → unitInterval)
    (D : def_circuit (B.indexWidth + out) 1) : ℝ :=
  expect B.indexLaw (fun I => (g I : ℝ) * B.conditionalGap D I)

def WeightControls (B : AtLength m out) (g : def_bits B.indexWidth → unitInterval)
    (t : ℕ) (eps : ℝ≥0) : Prop :=
  ∀ D, def_test t D → |B.weightedGap g D| ≤ (eps : ℝ)

/-- One analytic witness for all capped tests at this length and gap. -/
def Secure (B : AtLength m out) (theta : unitInterval) (t : ℕ) (eps : ℝ≥0) : Prop :=
  ∃ g : def_bits B.indexWidth → unitInterval,
    (theta : ℝ) ≤ B.weightMean g ∧ B.WeightControls g t eps

end AtLength

/-- One generator family with fixed arity, stretch and seed-sampler exponent. -/
structure Family where
  arity : ℕ
  stretch : ℝ
  costExponent : ℕ
  atLength : (m : ℕ) → AtLength m (outputLength m stretch)

def Row.machineWord {m : ℕ} (W : Row m) : List Bool :=
  encList encNat (List.ofFn (fun j => (W.addresses j).val)) ++
    List.ofFn (fun a => W.table ((BitString.equivFin W.arity).symm a))

/-- The circuit printer includes the input widths in unary. -/
def samplerWord {n o : ℕ} (A : def_algo n o) : List Bool :=
  encList encBits [encUnary n, encUnary A.coins, circuitWord A.circuit]

/-- A single printer computes the bounded polynomial-time IdSamp family from the unary
length. The unary tape field bounds the number of coins by the printing time. -/
def Family.IdUniform (B : Family) : Prop :=
  ∃ printer : ℕ → List Bool,
    ComputableInPolyTime printer encUnary encBits ∧
    ∀ m, 0 < m → printer m = samplerWord (B.atLength m).idSampler

/-- Wire's machine takes the unary length, index and requested position. -/
def Family.WireUniform (B : Family) : Prop :=
  ∃ run : ℕ × List Bool × ℕ → List Bool,
    ComputableInPolyTime run (encProd encUnary (encProd encBits encNat)) encBits ∧
    ∀ m, 0 < m → ∀ I ∈ (B.atLength m).indexLaw.support, ∀ j,
      run (m, List.ofFn I, j.val) = ((B.atLength m).wire I j).machineWord

/-- The public string is computed from the unary length and index. -/
def Family.PublicUniform (B : Family) : Prop :=
  ∃ run : ℕ × List Bool → List Bool,
    ComputableInPolyTime run (encProd encUnary encBits) encBits ∧
    ∀ m, 0 < m → ∀ I ∈ (B.atLength m).indexLaw.support,
      run (m, List.ofFn I) = (B.atLength m).publicString I

/-- The seed algorithm runs in polynomial time from the length, public string and tape.
Its circuit agrees on all fitting public strings and all tapes. -/
def Family.SeedUniform (B : Family) : Prop :=
  ∃ run : ℕ × List Bool × List Bool → List Bool,
    ComputableInPolyTime run (encProd encUnary (encProd encBits encBits)) encBits ∧
    ∀ m, 0 < m →
      let A := B.atLength m
      ∀ p : List Bool, p.length ≤ A.publicCapacity → ∀ r,
        run (m, p, List.ofFn r) =
          List.ofFn (A.seedSampler.run (frame A.publicCapacity p) r)

/-- A fixed deterministic polynomial-time printer produces the seed sampler circuit. -/
def Family.SeedPrinter (B : Family) : Prop :=
  ∃ printer : ℕ → List Bool,
    ComputableInPolyTime printer encUnary encBits ∧
    ∀ m, 0 < m → printer m = samplerWord (B.atLength m).seedSampler

/-- The structural and resource clauses hold at every positive length. -/
def Family.Valid (B : Family) : Prop :=
  0 < B.arity ∧ 0 < B.stretch ∧
    (∀ m, 0 < m →
      (B.atLength m).FixedArity B.arity ∧ (B.atLength m).Exact ∧
        (B.atLength m).SeedCosts B.costExponent) ∧
    B.IdUniform ∧ B.WireUniform ∧ B.PublicUniform ∧ B.SeedUniform ∧ B.SeedPrinter

/-- A valid structured-seed local PRG with concrete weighted security at one positive mass and length. -/
def def_sprg (B : Family) (theta : unitInterval) (m t : ℕ) (eps : ℝ≥0) : Prop :=
  B.Valid ∧ 0 < m ∧ 0 < (theta : ℝ) ∧ (B.atLength m).Secure theta t eps

end Obfuscation.SPRG

end
