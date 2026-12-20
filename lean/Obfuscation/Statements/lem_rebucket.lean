module

public import Obfuscation.Defs.Bilinear.Rebucket
public import Mathlib.Data.Nat.Log

/-!
Provenance: new-here — `lem:rebucket`, `eq:bd-products`, `def:arith-node` and `lem:layer`.

The map to the original cells is bijective upon restriction to nonpadding
cells. The exact count ratio lives in ℝ and the cell counts themselves are
naturals. The separate root clause uses the paper's padding convention and
includes the exact count for powers of two.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear

/-- `lem:rebucket` preserves all original cells and the stated kinds of state. -/
def lem_rebucket : Prop :=
  (∀ (k M m w B : ℕ) (ν : Fin k) (S : State M m ν w) (a : Addresses k M m)
      (s : Schedule k) (hB : 0 < B), B ≤ w →
    ∀ X : Arrays k M m,
    let S' := S.rebucket hB
    (∀ c : S'.Cell, S'.value a c = S.value a (S.rebucketCell hB c)) ∧
    Function.Bijective (fun c : {c : S'.Cell // ¬ S.rebucketPadding hB c} =>
      S.rebucketCell hB c.val) ∧
    ((S'.cellCount : ℝ) = (↑(w ⌈/⌉ B) : ℝ) * (B / (w : ℝ)) * S.cellCount) ∧
    S'.cellCount ≤ 2 * S.cellCount ∧
    (S.Reduced → S'.Reduced) ∧ (S.Bit → S'.Bit) ∧
    (S.ColumnLabelled X → S'.ColumnLabelled X) ∧
    (S.Monomial X → S'.Monomial X) ∧ (S.Pop s → S'.Pop s)) ∧
  (∀ (k M m : ℕ) (hk : 0 < k) (hM : 0 < M) (a : Addresses k M m)
      (s : Schedule k) (X : Arrays k M m),
    let S := State.root hk hM X
    let ν := firstRound hk
    (∀ c : S.Cell, S.value a c = arrayProduct a X c.row.val c.column) ∧
    S.Pop s ∧ S.ColumnLabelled X ∧ S.Monomial X ∧ (BitArrays X → S.Bit) ∧
    (s.Admissible →
      let S' := S.rebucket (s.B_pos M ν)
      S'.cellCount ≤ 2 * M ^ 2 ∧ (M.isPowerOfTwo → S'.cellCount = M ^ 2)))

end Obfuscation.Statements

end
