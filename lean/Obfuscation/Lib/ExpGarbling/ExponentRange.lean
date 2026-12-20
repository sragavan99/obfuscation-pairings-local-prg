module

public import Obfuscation.Defs.ExpGarbling.Basic

/-!
Outside Lean: `Mathlib.Algebra.BigOperators.Fin` (`Fin.sum_univ_two`),
`Mathlib.Algebra.Order.BigOperators.Group.Finset` (`Finset.sum_le_sum`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_const_nat`),
`Mathlib.Data.Fintype.Card` (`Finset.card_fin`).

A dot product in `eq:exp-row` has two products of ℓp-bit words. A row adds at most six
such dot products and one bit. Source coordinates, mask coordinates and
padded coordinates fit the same upper bound.
-/

@[expose] public section

namespace Obfuscation.ExpGarbling

open Routing

private theorem pad_le {ellP : ℕ} (rawB : def_bits (NB ellP)) (lab : Label ellP)
    (column : Fin (wB ellP)) : pad lab (matrixB rawB) column ≤ 2 * (2 ^ ellP * 2 ^ ellP) := by
  have product_le (i : Fin 2) : wordValue (labelWord lab i) * matrixB rawB i column ≤
      2 ^ ellP * 2 ^ ellP :=
    Nat.mul_le_mul (wordValue_lt _).le (wordValue_lt _).le
  simpa only [pad, Fin.sum_univ_two, Nat.two_mul] using Nat.add_le_add (product_le 0) (product_le 1)

private theorem gateRowExponent_lt {q ellP : ℕ} {v : Position q} (coins : WireCoins q ellP)
    (rawB : def_bits (NB ellP)) (g : Gate v) (colours : def_bits g.arity) (k : Fin (ellM ellP)) :
    gateRowExponent coins (matrixB rawB) g colours k < 2 ^ (2 * ellP + 4) := by
  let base : ℕ := 2 ^ ellP * 2 ^ ellP
  let b := fun j => colours j ^^ wireMask coins (g.input j).position
  let terms := fun j => pad (label coins (g.input j).position (b j)) (matrixB rawB)
    (padColumn (g.input j).useIndex (otherColourCode colours j) k)
  have sum_le : (∑ j, terms j) ≤ g.arity * (2 * base) := calc
    _ ≤ ∑ _j : Fin g.arity, 2 * base := Finset.sum_le_sum fun j _ => pad_le rawB _ _
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_fin]
  have pads_le : (∑ j, terms j) ≤ 6 * (2 * base) :=
    sum_le.trans (Nat.mul_le_mul_right _ g.arity_le)
  have base_pos : 0 < base := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  calc
    gateRowExponent coins (matrixB rawB) g colours k
        ≤ 1 + 6 * (2 * base) := Nat.add_le_add (Bool.toNat_le _) pads_le
    _ < 16 * base := by omega
    _ = 2 ^ (2 * ellP + 4) := by
      rw [Nat.two_mul, Nat.pow_add, Nat.pow_add]
      exact Nat.mul_comm _ _

/-- Every integer cell scalar of `def:exp-garbling` lies below `2^(2*ellP+4)` on every tape. -/
theorem transcriptExponent_lt {q n o ellP hS P0 : ℕ} (layout : Layout q n o)
    (output : OutputMatrix hS P0 (M q)) (reserve : wireCoinCount q ellP ≤ P0)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (cell : Site q) (s : Scalar q ellP) :
    transcriptExponent layout output reserve x rawB cell s < 2 ^ (2 * ellP + 4) := by
  have one_lt : 1 < (2 : ℕ) ^ (2 * ellP + 4) :=
    (show 1 < (2 : ℕ) ^ 1 from by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold transcriptExponent scalarExponent scalarExponentAt
  split
  · exact (Bool.toNat_le _).trans_lt one_lt
  · split
    · split
      · exact gateRowExponent_lt _ _ _ _ _
      · exact Nat.two_pow_pos _
    · exact Nat.two_pow_pos _
  · split
    · exact (Bool.toNat_le _).trans_lt one_lt
    · exact Nat.two_pow_pos _

end Obfuscation.ExpGarbling

end
