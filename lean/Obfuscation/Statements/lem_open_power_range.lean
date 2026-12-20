module

public import Obfuscation.Defs.OpenPower.Opening

/-!
Provenance: new-here — `lem:open-power-range` and `def:open-power`.

On every tape an actual garbled scalar `d′` lies in `[0, 2^(2ℓ_p+4))`.
Adding all unsigned mask words yields `y < 2^L_y`, so its listed bits recover
`y` exactly. Given the target-group aggregate power for the mask, the defined
opening returns `[d′]_T`. In Lean exact range is expressed in `ℕ` and the
opening only uses the unsigned decode of the explicit bit word, the generator
multiple of that integer modulo the group order, and group subtraction.
-/

@[expose] public section

namespace Obfuscation.Statements

open ExpGarbling OpenPower Routing

/-- `lem:open-power-range` bounds each garbled scalar and its exact opening on every tape. -/
def lem_open_power_range : Prop :=
  ∀ {q n o ellP W hS P0 : ℕ}
    (layout : Layout q n o) (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (x : def_bits n) (rawB : def_bits (NB ellP))
    (cell : Site q) (s : Scalar q ellP),
    let dPrime := transcriptExponent layout matrix ((Nat.le_add_right _ _).trans fits)
      x rawB cell s
    let words := readMaskWord fits matrix cell s
    let y := maskedValue (ellP := ellP) (W := W) dPrime words
    let word := maskedBits (ellP := ellP) (W := W) dPrime words
    0 ≤ dPrime ∧ dPrime < 2 ^ (2 * ellP + 4) ∧
    y < 2 ^ openedWidth ellP W hS ∧ unsigned word = y ∧
    ∀ (F : def_pairing) (κ : ℕ) (desc : F.Desc κ),
      openTarget F κ desc word (maskPower F .target κ desc
        (maskValue (ellP := ellP) (W := W) words)) = maskPower F .target κ desc dPrime

end Obfuscation.Statements

end
