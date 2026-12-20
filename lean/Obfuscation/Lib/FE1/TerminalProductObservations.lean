module

public import Obfuscation.Lib.FE1.TerminalProductTerms
import Obfuscation.Lib.Bilinear.TileSymbolic
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: Mathlib's `Fintype.prod_equiv`, `Fin.prod_univ_succ`,
`List.prod_ofFn`, and cslib-frontier's `List.getD_ofFn`.
Checks that live symbolic table, multiplier and direct-cell products have
exactly the values read by the corresponding arithmetic recipes.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork

variable {k M m roots n : ℕ}

private theorem terminalAddress_get {a : Fin roots → Addresses k M m}
    (root : Fin roots) (q : Fin k) (row : Fin M) :
    terminalProductAddress (terminalAddressTable a) root.val q.val row.val = (a root q row).val := by
  unfold terminalProductAddress terminalAddressTable terminalAddressList
  rw [List.getD_ofFn _ root _, List.getD_ofFn _ q _, List.getD_ofFn _ row _]

def terminalTypedRowFactors (literals : Fin k → Fin m → Fin M → BitPointer)
    (a : Addresses k M m) (r : Fin k) (row col : Fin M) : List BitPointer :=
  List.ofFn fun i : Fin (k - r.val) =>
    let q := (TileSymbolicState.remainingEquiv r i).val
    literals q (a q row) col

theorem terminalRowFactors_eq (literals : RootLiterals k M m roots)
    (a : Fin roots → Addresses k M m) (root : Fin roots) (r : Fin k) (row col : Fin M) :
    terminalRowFactors k terminalReadLiteral ((terminalLiteralTable literals, terminalAddressTable a),
      root.val, r.val, row.val, col.val) =
      (terminalTypedRowFactors (literals root) (a root) r row col).map BitPointer.raw := by
  unfold terminalRowFactors terminalTypedRowFactors
  rw [List.map_ofFn, List.ofFn_eq_map]
  have hRange : List.range (k - r.val) = (List.finRange (k - r.val)).map Fin.val := by
    simp
  rw [hRange, List.map_map]
  apply List.map_congr_left
  intro i _
  let q := (TileSymbolicState.remainingEquiv r i).val
  change terminalReadLiteral (terminalLiteralTable literals, root.val, q.val,
    terminalProductAddress (terminalAddressTable a) root.val q.val row.val, col.val) = _
  rw [terminalAddress_get, terminalReadLiteral_eq]
  rfl

theorem terminalMonomial_value_some (ps : List BitPointer) (read : BitPointer → Bool) :
    TerminalMonomial.value read (some ps) = (ps.map (fun p => if read p then (1 : ℤ) else 0)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : (some (p :: ps) : TerminalMonomial) = (TerminalMonomial.single p).mul (some ps) := rfl
    rw [h, TerminalMonomial.value_mul, TerminalMonomial.value_single, ih, List.map_cons, List.prod_cons]

theorem terminalRowFactors_value (literals : Fin k → Fin m → Fin M → BitPointer)
    (a : Addresses k M m) (r : Fin k) (row col : Fin M) (read : BitPointer → Bool) :
    TerminalMonomial.value read (some (terminalTypedRowFactors literals a r row col)) =
      ∏ q : Remaining r, if read (literals q.val (a q.val row) col) then 1 else 0 := by
  rw [terminalMonomial_value_some]
  simp only [terminalTypedRowFactors, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  exact Fintype.prod_equiv (TileSymbolicState.remainingEquiv r) _ _ fun _ => rfl

namespace TerminalSymbolicState

variable {r : Fin k} {B : ℕ} (T : TerminalSymbolicState M r B)

def cellTerm (literal : Fin k → Fin m → Fin M → BitPointer) (a : Addresses k M m)
    (c : T.shape.Cell B) : TerminalMonomial :=
  (T.multiplier c.bucket c.row).mul ((T.weight c.bucket c.column).mul
    (some (terminalTypedRowFactors literal a r c.row.val (T.column c.bucket c.column))))

theorem cellTerm_value (literal : Fin k → Fin m → Fin M → BitPointer) (a : Addresses k M m)
    (c : T.shape.Cell B) (read : BitPointer → Bool) :
    (T.cellTerm literal a c).value read = (T.eval literal read).value a c := by
  let current : Remaining r := ⟨r, le_rfl⟩
  let bit := fun q : Remaining r =>
    (TerminalMonomial.single (literal q.val (a q.val c.row.val) (T.column c.bucket c.column))).value read
  let w := (T.weight c.bucket c.column).value read
  have hFactor (q : Remaining r) : (T.eval literal read).table q c.bucket c.column (a q.val c.row.val) =
      bit q * (if q = current then w else 1) := by
    by_cases hq : q = current
    · subst q
      simp [TerminalSymbolicState.eval, TerminalSymbolicState.table, current, bit, w, TerminalMonomial.value_mul]
    · have hr : q.val ≠ r := fun he => hq (Subtype.ext he)
      simp [TerminalSymbolicState.eval, TerminalSymbolicState.table, hr, hq, bit]
  have hProd : (∏ q : Remaining r, if q = current then w else 1) = w := by simp
  rw [cellTerm, TerminalMonomial.value_mul, TerminalMonomial.value_mul, terminalRowFactors_value]
  simp only [State.value, eval]
  change _ = _ * ∏ q : Remaining r, (T.eval literal read).table q c.bucket c.column (a q.val c.row.val)
  simp only [hFactor, Finset.prod_mul_distrib, hProd]
  have hBit (q : Remaining r) : bit q = if read (literal q.val (a q.val c.row.val)
        (T.column c.bucket c.column)) then 1 else 0 := TerminalMonomial.value_single ..
  simp only [hBit]
  unfold w
  ac_rfl

end TerminalSymbolicState

namespace TerminalSymbolicNode

variable {D : DescentPlan k M m roots n} (S : TerminalSymbolicNode D)
    (literals : RootLiterals k M m roots) (members : List TerminalProductMember) (i : ℕ)
    (hMember : members.getD i ((0, 0), []) = S.rawProductMember)

include hMember in
theorem terminalFirst_table (addr : TerminalAddressTable)
    (b : S.state.shape.Bucket) (col : Fin (D.schedule.B M S.round)) (a : Fin m) :
    terminalFirstTerm terminalReadLiteral (terminalLiteralTable literals, addr, members,
      [i, 1, b.1.val, b.2.val, col.val, a.val]) =
      terminalRawMonomial (S.state.table (literals S.address.root) ⟨S.round, le_rfl⟩ b col a) := by
  unfold terminalFirstTerm terminalProductMember
  change terminalRawMonomialMul (some [terminalReadLiteral (terminalLiteralTable literals,
    (members.getD i ((0, 0), [])).1.1, (members.getD i ((0, 0), [])).1.2, a.val,
      (terminalRawColumn ((members.getD i ((0, 0), [])).2, b.1.val, b.2.val, col.val)).1)])
    (terminalRawColumn ((members.getD i ((0, 0), [])).2, b.1.val, b.2.val, col.val)).2 = _
  rw [hMember]
  dsimp only [rawProductMember]
  rw [terminalRawColumn_eq, terminalReadLiteral_eq]
  simp only [TerminalSymbolicState.table, ite_true, terminalRawMonomial_mul]
  rfl

include hMember in
theorem terminalSecond_multiplier (addr : TerminalAddressTable)
    (b : S.state.shape.Bucket) (row : S.state.shape.Row b.1) :
    terminalSecondEasyTerm k terminalReadLiteral (terminalLiteralTable literals, addr, members,
      [i, 0, b.1.val, b.2.val, row.val.val]) = terminalRawMonomial (S.state.multiplier b row) := by
  unfold terminalSecondEasyTerm terminalProductMember
  change terminalRawMultiplier ((members.getD i ((0, 0), [])).2, b.1.val, b.2.val, row.val.val) = _
  rw [hMember]
  exact terminalRawMultiplier_eq _ b row

include hMember in
theorem terminalSecond_cell (c : S.state.shape.Cell (D.schedule.B M S.round)) :
    terminalSecondEasyTerm k terminalReadLiteral (terminalLiteralTable literals, terminalAddressTable D.addresses,
      members, [i, 1] ++ c.code) =
      terminalRawMonomial (S.state.cellTerm (literals S.address.root) (D.addresses S.address.root) c) := by
  unfold terminalSecondEasyTerm terminalProductMember Shape.Cell.code
  change terminalRawMonomialMul
    (terminalRawMultiplier ((members.getD i ((0, 0), [])).2, c.bucket.1.val, c.bucket.2.val, c.row.val.val))
    (terminalRawMonomialMul (terminalRawColumn ((members.getD i ((0, 0), [])).2,
      c.bucket.1.val, c.bucket.2.val, c.column.val)).2
      (some (terminalRowFactors k terminalReadLiteral ((terminalLiteralTable literals, terminalAddressTable D.addresses),
        (members.getD i ((0, 0), [])).1.1, (members.getD i ((0, 0), [])).1.2, c.row.val.val,
        (terminalRawColumn ((members.getD i ((0, 0), [])).2,
          c.bucket.1.val, c.bucket.2.val, c.column.val)).1)))) = _
  rw [hMember]
  dsimp only [rawProductMember]
  rw [terminalRawMultiplier_eq, terminalRawColumn_eq]
  dsimp only
  rw [terminalRowFactors_eq, TerminalSymbolicState.cellTerm, terminalRawMonomial_mul, terminalRawMonomial_mul]
  rfl

end TerminalSymbolicNode

end Obfuscation.FE1

end
