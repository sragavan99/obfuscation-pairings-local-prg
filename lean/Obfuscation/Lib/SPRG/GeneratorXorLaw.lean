module

public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Defs.Trees.TapeTree

/-!
This file checks the one-level XOR law in `rem:prg-from-hypothesis`.

Outside Lean: `CslibFrontier.Crypto.Computational.GeneratorXor` (`GeneratorXor.generate_eq_sum`),
and `CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofList_ofFn`).
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Crypto Obfuscation.SPRG Obfuscation.Trees

/-- Reading the contiguous tape blocks gives the same XOR as the list implementation. -/
theorem xorPrefix_eq_sum {m out h q length : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (hL : length ≤ out)
    (indices : Fin h → def_bits B.indexWidth) (tapes : def_bits (h * q)) :
    xorPrefix B hq hL indices tapes =
      ∑ v : Fin h, takePrefix hL (B.tapeEval hq (indices v) (BitString.block tapes v)) := by
  classical
  rw [xorPrefix, GeneratorXor.generate_eq_sum, BitString.ofList_ofFn]
  simp only [BitString.ofList_ofFn, dite_eq_left (Fin.isLt _)]
  rfl

end Obfuscation.Theorem

end
