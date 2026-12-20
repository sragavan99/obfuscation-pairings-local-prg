module

public import Obfuscation.Defs.FE1.SchemeWords

/-!
Checks that actual parsed matrix widths bound the binary dimensions of
arbitrary native key records. Outside Lean: none.
-/

@[expose] public section

namespace Obfuscation.FE1

theorem pairingElementLength_pos (F : def_pairing) (side : PairingSide) (κ : ℕ) :
    0 < F.elementLength side κ :=
  Nat.succ_pos _

theorem columns_le_groupMatrixLength (F : def_pairing) (side : PairingSide)
    {κ rows columns : ℕ} (positive : 0 < rows) :
    columns ≤ groupMatrixLength F κ side rows columns := by
  have hRows : 1 ≤ rows := positive
  have hElement : 1 ≤ F.elementLength side κ := pairingElementLength_pos F side κ
  calc
    columns = (1 * columns) * 1 := by simp
    _ ≤ groupMatrixLength F κ side rows columns := Nat.mul_le_mul (Nat.mul_le_mul_right columns hRows) hElement

theorem rows_le_groupMatrixLength (F : def_pairing) (side : PairingSide)
    {κ rows columns : ℕ} (positive : 0 < columns) :
    rows ≤ groupMatrixLength F κ side rows columns := by
  have hCols : 1 ≤ columns := positive
  have hElement : 1 ≤ F.elementLength side κ := pairingElementLength_pos F side κ
  calc
    rows = (rows * 1) * 1 := by simp
    _ ≤ groupMatrixLength F κ side rows columns := Nat.mul_le_mul (Nat.mul_le_mul_left rows hCols) hElement

theorem dimensions_le_quadPublicKeyLength (F : def_pairing) (κ u v : ℕ) :
    u ≤ quadPublicKeyLength F κ u v ∧ v ≤ quadPublicKeyLength F κ u v := by
  have hFirst := columns_le_groupMatrixLength F .one (κ := κ) (rows := 2) (columns := u) (by decide)
  have hSecond := columns_le_groupMatrixLength F .two (κ := κ) (rows := 2) (columns := v) (by decide)
  change u ≤ _ + (_ + (_ + (_ + (_ + _)))) ∧ v ≤ _ + (_ + (_ + (_ + (_ + _))))
  omega

end Obfuscation.FE1

end
