module

public import Obfuscation.Defs.SPRG.CompiledWiring
public import CslibFrontier.Probability.Product

/-!
Provenance: new-here — `def:output-matrix`.

Sample h_s independent indices at seed length n_G, one per share. For each share,
type and column, sample an independent fair q(n_G)-bit tape and run SdSamp on that
share's public string. The matrix entry at row i in that column is output i of the
generator on the resulting seed. The first M outputs exist by the explicit prefix
bound M ≤ out. Enc computes the private columns from the framed public strings and
the tapes. The resulting output matrix is a mathematical array.

Lean uses zero-based positions and a plain function in share, type, column, row
order. The number P₀ of types is a parameter. The product law exposes the indices
alongside the array so that both are available for later comparisons.
-/

@[expose] public noncomputable section

namespace Obfuscation.OutputMatrix

open Obfuscation.SPRG
open Cslib.Probability.PMF (pi)

variable {nG out shares types M e : ℕ}

/-- The private seed for each share, type and column. -/
def columnSeeds (B : AtLength nG out) (hq : B.seedSampler.coins ≤ tapeLength nG e)
    (indices : Fin shares → def_bits B.indexWidth)
    (tapes : Fin shares → Fin types → Fin M → def_bits (tapeLength nG e)) :
    Fin shares → Fin types → Fin M → def_bits nG :=
  fun u a j => B.seedFromTape hq (indices u) (tapes u a j)

/-- Enc computes the private columns from the framed public sampler strings alone and
the prescribed tapes, using the seed sampler of the fixed length. -/
def columnSeedsFromFields (B : AtLength nG out) (hq : B.seedSampler.coins ≤ tapeLength nG e)
    (fields : Fin shares → def_bits (publicFieldLength nG e))
    (tapes : Fin shares → Fin types → Fin M → def_bits (tapeLength nG e)) :
    Fin shares → Fin types → Fin M → def_bits nG :=
  fun u a j => B.seedFromField hq (fields u) (tapes u a j)

/-- For fixed indices and tapes, the entry uses the first M outputs of its column. -/
def def_output_matrix (B : AtLength nG out) (hM : M ≤ out)
    (hq : B.seedSampler.coins ≤ tapeLength nG e) (indices : Fin shares → def_bits B.indexWidth)
    (tapes : Fin shares → Fin types → Fin M → def_bits (tapeLength nG e)) :
    Fin shares → Fin types → Fin M → Fin M → Bool :=
  fun u a j i => B.evaluate (indices u) (columnSeeds B hq indices tapes u a j) (Fin.castLE hM i)

/-- Draw one index per share and one fair tape per share, type and column, independently. -/
def outputMatrixLaw (B : AtLength nG out) (hM : M ≤ out)
    (hq : B.seedSampler.coins ≤ tapeLength nG e) :
    PMF ((Fin shares → def_bits B.indexWidth) × (Fin shares → Fin types → Fin M → Fin M → Bool)) :=
  (pi fun _ : Fin shares => B.indexLaw).bind fun indices =>
    (pi fun _ : Fin shares => pi fun _ : Fin types => pi fun _ : Fin M =>
      uniformBits (tapeLength nG e)).map fun tapes =>
        (indices, def_output_matrix B hM hq indices tapes)

end Obfuscation.OutputMatrix

end
