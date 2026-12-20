module

public import Obfuscation.Statements.lem_open_power_range
public import Obfuscation.Lib.ExpGarbling.ExponentRange
public import Obfuscation.Lib.OpenPower.MaskPower
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
Proof of `lem_open_power_range`.
Outside Lean: `CslibFrontier.Foundations.Data.BitString.Basic` (`BitString.equivFin`),
`CslibFrontier.Foundations.Data.BitString.Prefix` (`BitString.val_equivFin_testBit`),
`Mathlib.Algebra.Order.BigOperators.Group.Finset` (`Finset.sum_le_sum`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_const_nat`),
`Mathlib.Data.Fintype.Card` (`Finset.card_fin`), and `Mathlib.Data.Nat.Log` (`Nat.le_pow_clog`).

The two in-house helpers establish the scalar bound from `eq:exp-row` and cancellation of
generator multiples. Every mask word has unsigned value below `2^L_ω`. The
ceiling logarithm makes `2^L_y` at least `(h_s+1)2^L_ω`, so the low `L_y` bits
decode the complete integer before cancellation in the target group.
-/

@[expose] public section

namespace Obfuscation.OpenPower

open scoped BigOperators

private theorem maskSum_le {ellP W hS : ℕ} (words : Fin hS → def_bits (maskWidth ellP W)) :
    maskValue (ellP := ellP) (W := W) words ≤ hS * 2 ^ maskWidth ellP W := by
  unfold maskValue
  calc
    _ ≤ ∑ _u : Fin hS, 2 ^ maskWidth ellP W :=
      Finset.sum_le_sum fun u _ => (Cslib.BitString.equivFin (maskWidth ellP W) (words u)).isLt.le
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_fin]

private theorem maskedSum_lt {ellP W hS scalar : ℕ} (hScalar : scalar < 2 ^ (2 * ellP + 4))
    (words : Fin hS → def_bits (maskWidth ellP W)) :
    maskedValue (ellP := ellP) (W := W) scalar words < 2 ^ openedWidth ellP W hS := by
  have hw : 2 * ellP + 4 ≤ maskWidth ellP W := by
    change 2 * ellP + 4 ≤ 2 * ellP + 2 * W ^ 4 + 8
    omega
  have hScalar' : scalar < 2 ^ maskWidth ellP W :=
    hScalar.trans_le (Nat.pow_le_pow_right (by decide) hw)
  calc
    maskedValue (ellP := ellP) (W := W) scalar words
        < 2 ^ maskWidth ellP W + hS * 2 ^ maskWidth ellP W :=
      Nat.add_lt_add_of_lt_of_le hScalar' (maskSum_le (ellP := ellP) (W := W) words)
    _ = (hS + 1) * 2 ^ maskWidth ellP W := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ 2 ^ Nat.clog 2 (hS + 1) * 2 ^ maskWidth ellP W :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = 2 ^ openedWidth ellP W hS := by
      exact (Nat.mul_comm _ _).trans (Nat.pow_add 2 (maskWidth ellP W) (Nat.clog 2 (hS + 1))).symm

end Obfuscation.OpenPower

namespace Obfuscation

open ExpGarbling OpenPower

theorem lem_open_power_range : Statements.lem_open_power_range := by
  intro q n o ellP W hS P0 layout fits matrix x rawB cell s
  let reserve : wireCoinCount q ellP ≤ P0 := (Nat.le_add_right _ _).trans fits
  let dPrime := transcriptExponent layout matrix reserve x rawB cell s
  let words := readMaskWord (W := W) fits matrix cell s
  let y := maskedValue (ellP := ellP) (W := W) dPrime words
  let word := maskedBits (ellP := ellP) (W := W) dPrime words
  have hd : dPrime < 2 ^ (2 * ellP + 4) :=
    transcriptExponent_lt layout matrix reserve x rawB cell s
  have hy : y < 2 ^ openedWidth ellP W hS := maskedSum_lt hd words
  have hyWord : unsigned word = y := Cslib.BitString.val_equivFin_testBit hy
  refine ⟨Nat.zero_le _, hd, hy, hyWord, ?_⟩
  intro F κ desc
  change openTarget F κ desc word (maskPower F .target κ desc
    (maskValue (ellP := ellP) (W := W) words)) = maskPower F .target κ desc dPrime
  rw [openTarget, hyWord]
  change maskPower F .target κ desc (dPrime + maskValue (ellP := ellP) (W := W) words) -
    maskPower F .target κ desc (maskValue (ellP := ellP) (W := W) words) =
      maskPower F .target κ desc dPrime
  rw [Nat.add_comm dPrime, maskPower_add_sub_left]

end Obfuscation

end
