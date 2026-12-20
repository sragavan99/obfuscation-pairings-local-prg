module

public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Statements.Assumptions.asm_lfn

/-!
Provenance: new-here — `lem:lfn-to-sprg` and `cor:lfn`.

At native length m write r = floor(log₂ m)/(A+1) rounded down, z = 2^r,
N = z^A and L = z^(A+2). A length is active when m ≥ 2^((2A+3)(A+1)).
On active lengths the index is a deterministic pushforward of LFN's exact
description law and the reduction cap reserve is q_I(m)+ℓ_D(N)+M(N)+2ℓ,
with ℓ the generator's output width. The fixed index processor determines
q_I(m). The processor forms the unary m header and the canonical description of
the first L outputs. The proof uses its circuit and pushforward law.
The exact density of the projected Good gives the weight for each source
decomposition. With a fixed decomposition at each dimension it gives one
weight at each native length for all polynomial caps.

Lean takes the family width M(N) = floor(N^(1+ρ)) already used by `asm_lfn`.
The source's rounding tolerance allows this prefix. The source assumption
requires deterministic polynomial-time printing and a polynomial circuit-size
cap. The active-length conditions precede the source security hypothesis.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open scoped NNReal
open Obfuscation.Statements (subexponentialGap)

def lfnActivityOnset (A : ℕ) : ℕ :=
  2 ^ ((2 * A + 3) * (A + 1))

def lfnScaleBase (A m : ℕ) : ℕ :=
  2 ^ (Nat.log2 m / (A + 1))

def lfnDimension (A m : ℕ) : ℕ :=
  lfnScaleBase A m ^ A

theorem lfnDimension_pos (A m : ℕ) : 0 < lfnDimension A m :=
  pow_pos (pow_pos (by decide) _) _

def lfnBucketWidth (A m : ℕ) : ℕ :=
  lfnScaleBase A m ^ (A + 2)

def lfnGeneratorStretch (A : ℕ) : ℚ :=
  1 / (2 * ((A : ℚ) + 1))

/-- The generator, its active-length index computation and the overhead majorant. -/
structure LFNReduction {k : ℕ} {rho : ℝ} (A : ℕ) (S : LFNSamplerFamily k rho) where
  block : SPRG.Family
  indexCompiler : ∀ m, lfnActivityOnset A ≤ m →
    def_circuit (localDescLength (lfnDimension A m) (lfnStretch (lfnDimension A m) rho) k)
      (block.atLength m).indexWidth
  overheadMajorant : Polynomial ℕ

/-- The decomposition at each dimension, fixed before the test cap. -/
structure LFNFixedMixtures {k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho) where
  mass : ℕ → unitInterval
  good : ∀ n, PMF (LocalDesc n (lfnStretch n rho) k)
  bad : ∀ n, PMF (LocalDesc n (lfnStretch n rho) k)
  exactLaw : ∀ n (hn : 0 < n),
    lfnSamplerLaw (S n hn) = lfnMixture (mass n) (good n) (bad n)

/-- The per-cap statement on the same good law at each length. -/
def LFNFixedMixtures.Poly {k : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho}
    (D : LFNFixedMixtures S) (delta : Set.Ioo (0 : ℝ) 1)
    (mu0 : unitInterval) (massOnset : ℕ) (c0 : ℝ) : Prop :=
  0 < (mu0 : ℝ) ∧ 0 < c0 ∧
  (∀ n, 0 < n → massOnset ≤ n → (mu0 : ℝ) ≤ (D.mass n : ℝ)) ∧
  ∀ degree : ℕ, ∃ onset ≥ massOnset, ∀ n (hn : 0 < n), onset ≤ n →
    def_indist ((n + 1) ^ degree) (subexponentialGap n c0 1)
      (lfnPlanted hn (lfnNoiseRate n hn delta) (D.good n)) (lfnRand (D.good n))

namespace LFNReduction

variable {k A : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho} (R : LFNReduction A S)

/-- The reduction reserve using the index compiler and the fixed source widths. -/
def overhead (m : ℕ) (active : lfnActivityOnset A ≤ m) : ℕ :=
  let n := lfnDimension A m
  let M := lfnStretch n rho
  circuitSize (R.indexCompiler m active) + localDescLength n M k + M +
    2 * SPRG.outputLength m R.block.stretch

def Valid : Prop :=
  R.block.Valid ∧ R.block.arity = k + 2 * A ∧
  R.block.stretch = (lfnGeneratorStretch A : ℝ) ∧ R.block.costExponent = 4 ∧
  (∀ m, 0 < m →
    let D := R.block.atLength m
    D.publicCapacity = 0 ∧ (∀ I, D.publicString I = []) ∧
    D.seedSampler.coins = m ∧ circuitSize D.seedSampler.circuit ≤ 4 * m + 2 ∧
    (m < lfnActivityOnset A → ∀ I seed j, D.evaluate I seed j = false)) ∧
  ∀ m (active : lfnActivityOnset A ≤ m),
    let n := lfnDimension A m
    SPRG.outputLength m R.block.stretch ≤ lfnBucketWidth A m ∧
    lfnBucketWidth A m ≤ lfnStretch n rho ∧
    (R.block.atLength m).indexLaw =
      (lfnSamplerLaw (S n (lfnDimension_pos A m))).map (evalCircuit (R.indexCompiler m active)) ∧
    R.overhead m active ≤ R.overheadMajorant.eval m

/-- The unnormalised good density on the index pushforward. -/
def ProjectedWeight (m : ℕ) (active : lfnActivityOnset A ≤ m) (mu : unitInterval)
    (G : PMF (LocalDesc (lfnDimension A m) (lfnStretch (lfnDimension A m) rho) k))
    (g : def_bits (R.block.atLength m).indexWidth → unitInterval) : Prop :=
  let D := R.block.atLength m
  ∀ I, (g I : ℝ) = if D.indexLaw I = 0 then 0 else
    (mu : ℝ) * ((G.map (evalCircuit (R.indexCompiler m active))) I).toReal /
      (D.indexLaw I).toReal

def Transfers (delta : Set.Ioo (0 : ℝ) 1) : Prop :=
  ∀ m (active : lfnActivityOnset A ≤ m) (t : ℕ) (eps : ℝ≥0) (mu : unitInterval),
    let n := lfnDimension A m
    let hn := lfnDimension_pos A m
    let D := R.block.atLength m
    ∀ G Bad : PMF (LocalDesc n (lfnStretch n rho) k),
      lfnSamplerLaw (S n hn) = lfnMixture mu G Bad →
      def_indist (t + R.overhead m active) eps (lfnPlanted hn (lfnNoiseRate n hn delta) G)
        (lfnRand G) →
      ∃ g : def_bits D.indexWidth → unitInterval,
        R.ProjectedWeight m active mu G g ∧ D.weightMean g = (mu : ℝ) ∧
        D.WeightControls g t (Real.toNNReal (Real.exp (1 / 2) * (mu : ℝ)) * eps) ∧
        D.WeightControls g t (2 * Real.toNNReal (mu : ℝ) * eps)

/-- One weight per native length works for all caps. -/
def FixedPolyTransfer (theta : unitInterval) (D : LFNFixedMixtures S) (massOnset : ℕ) (c0 : ℝ) : Prop :=
  ∃ g : ∀ m, def_bits (R.block.atLength m).indexWidth → unitInterval,
    (∀ m, (theta : ℝ) ≤ (R.block.atLength m).weightMean (g m)) ∧
    (∀ m (active : lfnActivityOnset A ≤ m), massOnset ≤ lfnDimension A m →
      R.ProjectedWeight m active (D.mass (lfnDimension A m)) (D.good (lfnDimension A m)) (g m)) ∧
    (∀ m, m < lfnActivityOnset A ∨ lfnDimension A m < massOnset → ∀ I, g m I = 1) ∧
    ∀ degree : ℕ, ∃ onset : ℕ, ∀ m, 0 < m → onset ≤ m →
      (R.block.atLength m).WeightControls (g m) ((m + 1) ^ degree)
        (subexponentialGap m (c0 / 2) 1)

/-- LFN hardness at an active native length, with the reduction overhead and a
pointwise lower bound on the good mass. -/
def PointAt (delta : Set.Ioo (0 : ℝ) 1) (mu0 : unitInterval)
    (m t : ℕ) (eps : ℝ≥0) : Prop :=
  ∃ active : lfnActivityOnset A ≤ m,
    let n := lfnDimension A m
    let hn := lfnDimension_pos A m
    ∃ mu : unitInterval, (mu0 : ℝ) ≤ (mu : ℝ) ∧
      asm_lfn (m := lfnStretch n rho) (d := k) hn (S n hn) (lfnNoiseRate n hn delta) mu
        (t + R.overhead m active) eps

end LFNReduction

end Obfuscation.Theorem

end
