module

public import Obfuscation.Defs.LFN.Processing
public import Obfuscation.Lib.LFNProcessing
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Probability.PMF.UniformPi

/-!
Outside Lean: none.
-/

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto
open Cslib.GameTheory.VonNeumannMorgenstern
open scoped ENNReal NNReal

-- Keep the first description block, including its address and table, even when the
-- next block starts with a different address bit.
example :
    lfnDescPrefix (n := 2) (d := 1) (by decide : 1 ≤ 2)
      ![true, false, true, false, true, false] = ![true, false, true] := by
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

-- One discarded output drops the block's three bits and the corresponding label port.
example : ov_trunc 2 2 1 1 = 4 := by decide

-- The fixed noise processor flips label bits only.
example :
    evalCircuit (lfnFixedNoiseCircuit (w := 1) ![true, false]) ![true, false, false] =
      ![true, true, false] := by
  decide

end Obfuscation.Sanity
