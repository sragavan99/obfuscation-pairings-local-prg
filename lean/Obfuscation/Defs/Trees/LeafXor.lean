module

public import Obfuscation.Defs.Trees.FirstGood
public import Obfuscation.Defs.Trees.TapeTree
public import CslibFrontier.Crypto.Computational.GeneratorXor

/-!
Provenance: new-here — XOR over independent indices, as in `sec:tools-xor`, applied to tape trees.

For a bundle of h independently sampled indices, evaluate each component tree on
its own independent root tape. XOR corresponding leaves and retain the requested
prefix. Independent root tuples give independent draws conditional on the common
bundle. Lean calls cslib-frontier's GeneratorXor.generate for the combination and
adapts its list codec to the project's fixed-width bit strings. The test input joins
the public index tuple, in component order, with the stream tuple, in draw order.
-/

@[expose] public noncomputable section

namespace Obfuscation.Trees

open Cslib
open Cslib.Probability.PMF (expect pi uniformOfFintype)

def indexBundleLaw {m out : ℕ} (B : SPRG.AtLength m out) (h : ℕ) :
    PMF (Fin h → def_bits B.indexWidth) :=
  pi (fun _ => B.indexLaw)

namespace TapeTree

variable {m out e r : ℕ} {B : SPRG.AtLength m out} (T : TapeTree B e r)

def xorLeafPrefix {h a : ℕ} (height : ℕ)
    (ha : a ≤ leafWidth r height (SPRG.tapeLength m e))
    (indices : Fin h → def_bits B.indexWidth)
    (roots : Fin h → def_bits (SPRG.tapeLength m e)) : def_bits a :=
  BitString.ofList a (Crypto.GeneratorXor.generate h (SPRG.tapeLength m e) a
    (fun i tape => if hi : i < h then
      List.ofFn (takePrefix ha
        (T.leafStream height (indices ⟨i, hi⟩) (BitString.ofList (SPRG.tapeLength m e) tape)))
      else [])
    (List.ofFn (BitString.blocksEquiv.symm roots)))

/-- The bundle stays fixed across draws. Each draw supplies a fresh tuple of fair roots. -/
def xorForestLaw {h a : ℕ} (height copies : ℕ)
    (ha : a ≤ leafWidth r height (SPRG.tapeLength m e))
    (indices : Fin h → def_bits B.indexWidth) : BitLaw (copies * a) :=
  (uniformOfFintype (Fin copies → Fin h → def_bits (SPRG.tapeLength m e))).map
    (fun roots => BitString.blocksEquiv.symm (fun j => T.xorLeafPrefix height ha indices (roots j)))

def xorForestGap {h a : ℕ} (height copies : ℕ)
    (ha : a ≤ leafWidth r height (SPRG.tapeLength m e))
    (D : def_circuit (h * B.indexWidth + copies * a) 1)
    (indices : Fin h → def_bits B.indexWidth) : ℝ :=
  let indexWord := BitString.blocksEquiv.symm indices
  let accept := fun stream => BitString.bitVal ℝ (evalCircuit D (bitsAppend indexWord stream) 0)
  expect (T.xorForestLaw height copies ha indices) accept - expect (uniformBits (copies * a)) accept

end TapeTree

/-- The geometric loss for all steps under one bundle, plus its single residual mass. -/
def leafXorBound (theta : unitInterval) (h steps : ℕ) (eps : ℝ) : ℝ :=
  geometricWeight h theta * (steps : ℝ) * eps + (1 - (theta : ℝ)) ^ h

end Obfuscation.Trees

end
