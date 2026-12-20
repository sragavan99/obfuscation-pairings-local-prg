module

public import Obfuscation.Defs.Indist
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Data.ZMod.Basic

/-!
Provenance: standard — `lem:modp-draw` and `lem:group-params`. See also Boneh–Shoup, Example 3.2.

One scalar draw consumes one fixed-width word. The little-endian word is
read using the project's bit-string equivalence and reduced in ZMod.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

def modPDraw {ell p : ℕ} (bits : def_bits ell) : ZMod p :=
  ((Cslib.BitString.equivFin ell bits).val : ℕ)

def modPDrawLaw (ell p : ℕ) : PMF (ZMod p) :=
  (uniformBits ell).map modPDraw

end Obfuscation.FE1

end
