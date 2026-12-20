module

public import Obfuscation.Defs.OpenPower.Arithmetic
public import Obfuscation.Defs.ExpGarbling.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Provenance: new-here — `def:open-power`.

For every scalar `d′` at a cell, read one word `R_u` from share `u` at the cell's
own address. Per share the new `A_m L_ω` types begin after the wire-coin types,
ordered first by scalar and then by least-significant bit. All shares use the
same type indices. There are `a = A_m L_y` bits to send through numerical
encoding at each cell, with one aggregate mask power in the target group per
scalar. This interface specifies the power that the aggregate column must
supply. Its construction from numerical templates is in `lem:pattern-forms`.
Each low word packs the bits of `d′ + ∑_u R_u`.
-/

@[expose] public section

namespace Obfuscation.OpenPower

open ExpGarbling Routing

/-- Number of reserved types for raw mask bits in each share. -/
abbrev maskTypeCount (q ellP W : ℕ) : ℕ := AM q ellP * maskWidth ellP W

/-- Number of formula bits per cell in the numerical encoding. -/
abbrev encodedBitCount (q ellP W hS : ℕ) : ℕ := AM q ellP * openedWidth ellP W hS

/-- Ordinal within the reserved mask types. -/
def maskType {q ellP W : ℕ} (scalar : Scalar q ellP) (bit : Fin (maskWidth ellP W)) :
    Fin (maskTypeCount q ellP W) :=
  finProdFinEquiv (scalar, bit)

/-- Physical slot type in the contiguous per-share reservation. -/
def maskSlot {q ellP W P0 : ℕ} (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (typ : Fin (maskTypeCount q ellP W)) : Fin P0 :=
  (Fin.natAdd (wireCoinCount q ellP) typ).castLE fits

/-- Read `R_u` as its raw little-endian word at the cell's unshifted address. -/
def readMaskWord {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (scalar : Scalar q ellP)
    (share : Fin hS) : def_bits (maskWidth ellP W) :=
  fun bit => matrix share (maskSlot fits (maskType scalar bit)) site.column site.row

/-- All target mask powers for a cell are indexed by its `A_m` scalar positions. -/
structure CellOpening (F : def_pairing) (κ : ℕ) (desc : F.Desc κ) (q ellP W hS : ℕ) where
  encodedBits : def_bits (encodedBitCount q ellP W hS)
  targetMasks : Scalar q ellP → F.Carrier .target κ desc

/-- Construct the plaintext bit inputs to numerical encoding and the aggregate powers that
must be supplied by the corresponding key columns. -/
def cellOpening (F : def_pairing) (κ : ℕ) (desc : F.Desc κ) {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (scalars : Scalar q ellP → ℕ) :
    CellOpening F κ desc q ellP W hS where
  encodedBits index :=
    let (scalar, bit) := finProdFinEquiv.symm index
    maskedBits (ellP := ellP) (W := W) (scalars scalar)
      (readMaskWord (W := W) fits matrix site scalar) bit
  targetMasks scalar := maskPower F .target κ desc
    (maskValue (ellP := ellP) (W := W) (readMaskWord (W := W) fits matrix site scalar))

end Obfuscation.OpenPower

end
