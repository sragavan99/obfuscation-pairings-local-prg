module

public import Obfuscation.Defs.OutputMatrix.Offsets
public import Obfuscation.Defs.OutputMatrix.OutputMatrix

/-!
Provenance: new-here — `lem:local-randomness`.

Fix a supported index for each share and one tape per share, type and column. Let M = 2^q
with q ≥ 1, and require that the generator supplies at least M outputs and that its
private tape, public string and circuit fit their bounds. The generator has
fixed arity d and is exact on every seed. Movement code zero is the identity. Code r+1
XORs the flattened address iM+j with 2^r. Its row map depends only on i, and its
column map is a permutation depending only on the code. The P₀(1+2q) type-and-code
choices per share use the same Φ_s(n_G,M)-bit row word. For each code the d public
address maps are read at the shifted row, and the table consumes the addressed bits
of the private column chosen by the shifted column. Requests for the same share,
type and shifted column share that private string.

Lean compares the access with the plain matrix at the shifted coordinates and uses
an explicit equality for the flattened address convention. The private-column
computation factors through the framed sampler strings and designated tapes.
This fixes the local-access part of the data dependencies of encryption.
The full dependency claim for encryption is not part of this statement; it is
left to the encryption construction.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.SPRG Obfuscation.OutputMatrix

/-- `lem:local-randomness` states how a typed, shifted cell reads the shared wiring and seeds. -/
def lem_local_randomness : Prop :=
  ∀ {nG out shares types e : ℕ} (B : AtLength nG out) (d q : ℕ),
    ∀ (hn : 0 < nG), 0 < d → 0 < q → B.FixedArity d → B.Exact →
    let M := 2 ^ q
    ∀ (hM : M ≤ out) (fits : B.TapeFits e)
      (indices : Fin shares → def_bits B.indexWidth)
      (tapes : Fin shares → Fin types → Fin M → def_bits (tapeLength nG e)),
      (∀ u, indices u ∈ B.indexLaw.support) →
      let fields := fun u => frame (tapeLength nG e) (B.publicString (indices u))
      let rows := fun u => B.slotWiring d (indices u) hM
      let seeds := columnSeedsFromFields B fits.2.1 fields tapes
      let rowAt := fun u code i => readSlotRow (d := d) hn (rows u) (rowPermutation q code i)
      let address := fun u code (p : Fin d) i => (rowAt u code i).addresses p
      let privateBits := fun u a code b j => seeds u a (columnPermutation q code j) b
      (Fintype.card (Fin types × Fin (1 + 2 * q)) = types * (1 + 2 * q)) ∧
      (Function.Injective fun code : Fin (1 + 2 * q) =>
        (rowPermutation q code, columnPermutation q code)) ∧
      (∀ code (i j : Fin M),
        (rowPermutation q code i).val * M + (columnPermutation q code j).val =
          (i.val * M + j.val) ^^^ movementMask code) ∧
      (seeds = columnSeeds B fits.2.1 indices tapes) ∧
      (∀ u a code (i j : Fin M),
        def_output_matrix B hM fits.2.1 indices tapes u a
            (columnPermutation q code j) (rowPermutation q code i) =
          (rowAt u code i).table (fun p => privateBits u a code (address u code p i) j)) ∧
      (∀ u a code code' (j j' : Fin M),
        columnPermutation q code j = columnPermutation q code' j' →
          (fun b => privateBits u a code b j) = (fun b => privateBits u a code' b j'))

end Obfuscation.Statements

end
