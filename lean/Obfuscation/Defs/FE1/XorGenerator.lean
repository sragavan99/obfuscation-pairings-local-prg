module

public import Obfuscation.Defs.Theorem.GeneratorSupply

/-!
Provenance: new-here — `lem:xor-generator` and `rem:prg-from-hypothesis`.

The reserve adds the full output width of one SPRG challenge and three times
the XOR output width. The Lean games are `xorReal` and `xorIdeal`, both
with exactly the sampled raw index tuple. The reserve excludes index
compilation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Obfuscation.Theorem
open scoped NNReal

/-- The additive reserve. The index ports are already
accounted for in the test's size. -/
def xorReserve (B : SPRG.Family) (e m h r : ℕ) : ℕ :=
  3 * (r * h * SPRG.tapeLength m e) + SPRG.outputLength m B.stretch

/-- Full XOR security gives the test the index tuple in both experiments. -/
def XorSecure {m out h q length : ℕ} (D : SPRG.AtLength m out)
    (hq : D.seedSampler.coins ≤ q) (fit : length ≤ out) (t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (xorReal D (h := h) hq fit) (xorIdeal D h length)

end Obfuscation.FE1

end
