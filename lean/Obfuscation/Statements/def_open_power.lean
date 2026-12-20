module

public import Obfuscation.Defs.OpenPower.Opening

/-!
Provenance: new-here — `def:open-power`.

For each scalar `d′` at a cell, read `L_ω = 2ℓ_p + 2W⁴ + 8` distinct output-matrix
bits at that cell from every share, producing unsigned mask words `R_u`.
The integer masking uses standard smudging (noise flooding). The mask is
`ω = ∑_u R_u` and the opened integer is `y = d′ + ω`. There are
`L_y = L_ω + ceil(log₂(h_s+1))` bits per scalar and `a = A_m L_y` per cell. Each
bit is a separate numerical-encoding input. The aggregate power supplied for a
scalar is `[ω]_T`, and opening computes `g_T^y/[ω]_T` from the encoded word and
that power. Lean represents scalar/bit positions in row-major order and group
power products in additive notation. The realization of each aggregate power
by a combined column is in `lem:pattern-forms`. Exact bounds and the identity
of recovered powers are in `lem:open-power-range`. The opening uses only
target-group powers.
-/

@[expose] public section

namespace Obfuscation.Statements

open ExpGarbling OpenPower Routing

/-- `def:open-power` gives the tape extraction, integer masking and one-power interface. -/
def def_open_power : Prop :=
  ∀ {q ellP W hS P0 : ℕ} (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (cell : Site q) (dPrime : Scalar q ellP → ℕ)
    (F : def_pairing) (κ : ℕ) (desc : F.Desc κ),
    maskWidth ellP W = 2 * ellP + 2 * W ^ 4 + 8 ∧
    openedWidth ellP W hS = maskWidth ellP W + Nat.clog 2 (hS + 1) ∧
    encodedBitCount q ellP W hS = AM q ellP * openedWidth ellP W hS ∧
    (∀ (s : Scalar q ellP) (k : Fin (maskWidth ellP W)),
      (maskSlot fits (maskType s k)).val = wireCoinCount q ellP + s.val * maskWidth ellP W + k.val) ∧
    (Function.Injective (fun p : Scalar q ellP × Fin (maskWidth ellP W) =>
      maskSlot fits (maskType p.1 p.2))) ∧
    ∀ s : Scalar q ellP,
      let words := readMaskWord fits matrix cell s
      let mask := ∑ u : Fin hS, unsigned (words u)
      let y := dPrime s + mask
      let opening := cellOpening F κ desc fits matrix cell dPrime
      (∀ (u : Fin hS) (k : Fin (maskWidth ellP W)),
        words u k = matrix u (maskSlot fits (maskType s k)) cell.column cell.row) ∧
      (∀ k : Fin (openedWidth ellP W hS),
        opening.encodedBits (finProdFinEquiv (s, k)) = y.testBit k.val) ∧
      opening.targetMasks s = bracketElement F .target κ desc (mask : F.Scalar κ desc) ∧
      ∀ (word : def_bits (openedWidth ellP W hS)) (power : F.Carrier .target κ desc),
        openTarget F κ desc word power = bracketElement F .target κ desc
          (unsigned word : F.Scalar κ desc) - power

end Obfuscation.Statements

end
