module

public import Obfuscation.Defs.LFN.PRGDesc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.EssentialVars

/-!
Provenance: standard — Canonical description by probing (folklore junta learning) and `lem:canonical-description`.

For each output of an evaluator under a fixed index, suppose the output depends on at
most d seed coordinates. The black-box probes on strings of weight at most d identify
exactly the essential coordinates, of which there are at most d. There is a unique
table on those coordinates that represents the output on every seed. The description
lists them in order, pads by
repeating the first seed address and evaluates the table with other seed bits zero.
The recorded row reconstructs its output on every seed and depends only on that
output function, even if it occurs in evaluators of different shapes. The number
of evaluator calls per output is at most 2 n (n+1)^d + 2^d.

Lean uses the existing fixed-width LFN probing description and additionally states
its circuit-size bound and one deterministic polynomial-time procedure for
fixed d with the evaluator code, unary dimensions and the index as input.
The machine supplies the uniform Wire required by `def:sprg`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Turing.MultiTapeTM

/-- Inputs to the canonical description procedure. -/
abbrev ProbeInput := ℕ × ℕ × ℕ × List Bool × List Bool

def probeInputEncoding : ProbeInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits encBits)))

/-- One deterministic polynomial-time program computes the probed description for fixed d. -/
def CanonicalDescriptionUniform (d : ℕ) : Prop :=
  ∃ run : ProbeInput → List Bool,
    ComputableInPolyTime run probeInputEncoding encBits ∧
    ∀ n out width (hn : 0 < n) (E : def_circuit (width + n) out) (I : def_bits width),
      run (n, out, width, circuitWord E, List.ofFn I) =
        List.ofFn (prgProbedDescription (d := d) hn E I)
end Obfuscation.Theorem

namespace Obfuscation.Statements

open Cslib

/-- `lem:canonical-description` gives a deterministic procedure for the exact local description. -/
def lem_canonical_description : Prop :=
  ∀ d : ℕ, 0 < d →
    Obfuscation.Theorem.CanonicalDescriptionUniform d ∧
    (∀ n, 0 < n →
      2 * n * (prgProbeSets n d).card + 2 ^ d ≤ 2 * n * (n + 1) ^ d + 2 ^ d) ∧
    ∀ {n out width : ℕ} (hn : 0 < n) (E : def_circuit (width + n) out),
      (∃ D : def_circuit width (localDescLength n out d),
        (∀ I, evalCircuit D I = prgProbedDescription (d := d) hn E I) ∧
        circuitSize D ≤ prgDescBound n d (circuitSize E) out) ∧
      ∀ I : def_bits width, IsLocal d (localPRGEval E I) →
        (∀ j, let f := fun seed => localPRGEval E I seed j
          let relevant := BitString.essVars f
          prgProbeAddresses E I d j = relevant ∧ relevant.card ≤ d ∧
          ∃! table : (↑relevant → Bool) → Bool, ∀ seed, table (fun i => seed i.val) = f seed) ∧
        localEval (m := out) (d := d) hn (prgProbedDescription (d := d) hn E I) =
          localPRGEval E I ∧
        ∀ {otherWidth otherOut : ℕ} (E' : def_circuit (otherWidth + n) otherOut)
          (I' : def_bits otherWidth) (j : Fin out) (j' : Fin otherOut),
          (∀ seed, localPRGEval E I seed j = localPRGEval E' I' seed j') →
          BitString.block (k := localBlockLength n d) (prgProbedDescription (d := d) hn E I) j =
            BitString.block (k := localBlockLength n d) (prgProbedDescription (d := d) hn E' I') j'

end Obfuscation.Statements

end
