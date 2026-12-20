module

public import Obfuscation.Defs.Pairing
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Nat.Log

/-!
Provenance: new-here — `def:open-power` and `lem:formula`.

The integer masking uses standard smudging (noise flooding). The mask words have length `L_ω = 2ℓ_p + 2W^4 + 8`. Their
unsigned sum is `ω`, and the integer opened in bits is `y = d′ + ω`, of length
`L_y = L_ω + ceil(log₂(h_s+1))`. Decode the fixed-width bits as a little-endian
integer. At depth zero, subtract the supplied target-group aggregate power
from the generator multiple with scalar `y`. The project uses additive group
notation, so this operation expresses `g_T^y / [ω]_T`. The public upper bound
and equality with `[d′]_T` are stated in `lem:open-power-range`. The auxiliary
length and two formula bounds follow `lem:formula`.
-/

@[expose] public section

namespace Obfuscation.OpenPower

/-- Number of output-matrix bits in one share's mask word for one scalar. -/
abbrev maskWidth (ellP W : ℕ) : ℕ := 2 * ellP + 2 * W ^ 4 + 8

/-- Fixed width of the ordinary sum of the scalar and all its mask words. -/
abbrev openedWidth (ellP W hS : ℕ) : ℕ := maskWidth ellP W + Nat.clog 2 (hS + 1)

/-- Auxiliary length `Z_len` in (F). -/
abbrev formulaAuxLength (ellP W hS : ℕ) : ℕ :=
  2 ^ 16 * (1 + openedWidth ellP W hS + hS + ellP)

/-- Depth bound `D_*` in (F). -/
abbrev formulaDepthBound (ellP W hS : ℕ) : ℕ :=
  384 + 128 * Nat.clog 2 (formulaAuxLength ellP W hS)

/-- Size bound `s₀` in (F), counting leaves as well as gates. -/
abbrev formulaSizeBound (ellP W hS : ℕ) : ℕ := 2 ^ (formulaDepthBound ellP W hS + 1)

/-- Unsigned value of a little-endian word. -/
abbrev unsigned {n : ℕ} (word : def_bits n) : ℕ := (Cslib.BitString.equivFin n word).val

/-- The ordinary integer mask sum `ω`. -/
def maskValue {ellP W hS : ℕ} (words : Fin hS → def_bits (maskWidth ellP W)) : ℕ :=
  ∑ u : Fin hS, unsigned (words u)

/-- The integer `y` whose bits go to the numerical encoding. -/
def maskedValue {ellP W hS : ℕ} (scalar : ℕ)
    (words : Fin hS → def_bits (maskWidth ellP W)) : ℕ :=
  scalar + maskValue (ellP := ellP) (W := W) words

/-- Low `L_y` bits of `y`; the range lemma ensures that these encode all of `y`. -/
def maskedBits {ellP W hS : ℕ} (scalar : ℕ)
    (words : Fin hS → def_bits (maskWidth ellP W)) : def_bits (openedWidth ellP W hS) :=
  pairingNatWord _ (maskedValue (ellP := ellP) (W := W) scalar words)

/-- Encode the aggregate mask on the requested group side. -/
def maskPower (F : def_pairing) (side : PairingSide) (κ : ℕ) (desc : F.Desc κ)
    (value : ℕ) : F.Carrier side κ desc :=
  bracketElement F side κ desc (value : F.Scalar κ desc)

/-- Recover the target-group element with the scalar's exponent. The input is the printed
bit word and one group element for the aggregate mask. -/
def openTarget (F : def_pairing) (κ : ℕ) (desc : F.Desc κ) {width : ℕ}
    (y : def_bits width) (mask : F.Carrier .target κ desc) : F.Carrier .target κ desc :=
  maskPower F .target κ desc (unsigned y) - mask

end Obfuscation.OpenPower

end
