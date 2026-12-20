module

public import Obfuscation.Defs.Sharing.Simulation
public import Obfuscation.Defs.OutputMatrix.Offsets
public import Obfuscation.Defs.OutputMatrix.OutputMatrix
public import Obfuscation.Lib.Routing.Address
public import Obfuscation.Statements.lem_formula
import Obfuscation.Proofs.lem_formula_encoding

/-!
Outside Lean: Lean's `type_of%`, `Fin.ext`, `Nat.xor_zero`, `Nat.div_add_mod'`,
`Nat.mul_add_div` and `Nat.mul_add_mod_of_lt`, and `Mathlib.Logic.Equiv.Defs`
(`Equiv.refl_apply`). The routing bit identities are `flipSite_column_bit`
and `flipSite_row_bit`. This file checks the value and coin identities. The
opening realization uses `finProdFinEquiv` from `Mathlib.Logic.Equiv.Fin.Basic`.

The generator and routing sides use the same output array, address and
movement codes.
-/

public section

namespace Obfuscation.TrackD

open Routing ExpGarbling OpenPower LocalVariables

/-- The type returned by `OutputMatrix.def_output_matrix`. -/
theorem outputMatrix_type {nG out shares types m e : ℕ} (B : SPRG.AtLength nG out) (hm : m ≤ out)
    (hq : B.seedSampler.coins ≤ SPRG.tapeLength nG e) (indices : Fin shares → def_bits B.indexWidth)
    (tapes : Fin shares → Fin types → Fin m → def_bits (SPRG.tapeLength nG e)) :
    ExpGarbling.OutputMatrix shares types m =
      type_of% (OutputMatrix.def_output_matrix B hm hq indices tapes) :=
  rfl

/-- The two coordinate flips have the same underlying function. -/
theorem flipCoordinate_eq {q : ℕ} (r : Fin q) (i : Fin (M q)) :
    OutputMatrix.flipCoordinate q r i = Routing.flipCoordinate r i :=
  rfl

/-- A routing offset XORs the flattened address by the generator's movement mask. -/
theorem applyOffset_val_eq_xor {q : ℕ} (offset : Offset q) (y : Site q) :
    (applyOffset offset y).val = y.val ^^^ OutputMatrix.movementMask (offsetCode offset) := by
  cases offset <;> simp [applyOffset, offsetCode, OutputMatrix.movementMask, flipSite]

private theorem gridSite_row_column {q : ℕ} (site : Site q) :
    gridSite site.row site.column = site :=
  Fin.ext (Nat.div_add_mod' site.val (M q))

/-- Reading at a routed offset uses the generator's separate row and column permutations. -/
theorem applyOffset_eq_gridSite {q : ℕ} (offset : Offset q) (y : Site q) :
    applyOffset offset y =
      gridSite (OutputMatrix.rowPermutation q (offsetCode offset) y.row)
        (OutputMatrix.columnPermutation q (offsetCode offset) y.column) := by
  cases offset with
  | none =>
    simpa [applyOffset, offsetCode, OutputMatrix.rowPermutation, OutputMatrix.columnPermutation]
      using (gridSite_row_column y).symm
  | some r =>
    have codeVal : (offsetCode (some r)).val = r.val + 1 := rfl
    calc
      applyOffset (some r) y = gridSite (flipSite r y).row (flipSite r y).column :=
        (gridSite_row_column _).symm
      _ = _ := by
        by_cases low : r.val < q
        · obtain ⟨row, column⟩ := flipSite_column_bit r y low
          simp [row, column, OutputMatrix.rowPermutation, OutputMatrix.columnPermutation,
            codeVal, show ¬ q < r.val + 1 by omega, show r.val + 1 ≤ q by omega, flipCoordinate_eq]
        · obtain ⟨column, row⟩ := flipSite_row_bit r y (Nat.le_of_not_gt low)
          simp [row, column, OutputMatrix.rowPermutation, OutputMatrix.columnPermutation,
            codeVal, show q < r.val + 1 by omega, show ¬ r.val + 1 ≤ q by omega,
            show r.val + 1 - q - 1 = r.val - q by omega, flipCoordinate_eq]

/-- The routed local read is the same value as the matrix entry at the permuted column
and row of `lem_local_randomness`. -/
theorem localShareBit_wire_eq {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (share : Fin hS)
    (offset : Offset q) (typ : Fin (wireCoinCount q ellP)) :
    localShareBit fits matrix site share (.inl (offset, typ)) =
      matrix share (typ.castLE (Nat.le_trans (Nat.le_add_right _ _) fits))
        (OutputMatrix.columnPermutation q (offsetCode offset) site.column)
        (OutputMatrix.rowPermutation q (offsetCode offset) site.row) := by
  have rowOf (r c : Fin (M q)) : (gridSite r c).row = r := by
    apply Fin.ext
    change (r.val * M q + c.val) / M q = r.val
    rw [Nat.mul_comm r.val, Nat.mul_add_div (Nat.two_pow_pos q), Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have columnOf (r c : Fin (M q)) : (gridSite r c).column = c :=
    Fin.ext (Nat.mul_add_mod_of_lt c.isLt)
  simp only [localShareBit, shareRead]
  rw [applyOffset_eq_gridSite, columnOf, rowOf]

/-- A wire-coin share reads the identity-offset local variable for its track and coin index. -/
theorem shareWireCoin_eq_localShareBit {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (v : Position q) (share : Fin hS)
    (k : Fin (wireCoinWidth ellP)) :
    shareWireCoin matrix ((Nat.le_add_right _ _).trans fits) share v k =
      localShareBit fits matrix v.site share (.inl (none, wireCoinSlot v.track k)) :=
  rfl

/-- A raw mask-word bit reads its owning share's identity-offset local variable. -/
theorem readMaskWord_eq_localShareBit {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (scalar : Scalar q ellP)
    (share : Fin hS) (bit : Fin (maskWidth ellP W)) :
    readMaskWord fits matrix site scalar share bit =
      localShareBit fits matrix site share (.inr (share, maskType scalar bit)) := by
  simp [readMaskWord, localShareBit, shareRead, applyOffset]

/-- The garbling and the sharing simulation use the same aggregated coins at every wire. -/
theorem wireCoins_eq_grid {q ellP W h S₀ : ℕ}
    (matrix : OutputMatrix (h + 1) (Sharing.outputTypeCount q ellP W h S₀) (M q))
    (v : Position q) (k : Fin (wireCoinWidth ellP)) :
    wireCoins matrix ((Nat.le_add_right _ _).trans (Sharing.slotPrefixFits q ellP W h S₀)) v k =
      Sharing.wireCoinGrid matrix (wireCoinSlot v.track k) v.site.column v.site.row := by
  simp only [Sharing.wireCoinGrid, localValue, localShareBit, shareRead, applyOffset,
    wireCoins, shareWireCoin, gridSite_row_column]

-- Applying either boundary flip to the other coordinate gives a different site.
example :
    let y := gridSite (q := 2) 1 3
    applyOffset none y = y ∧
      applyOffset (some 1) y = gridSite 1 1 ∧ applyOffset (some 1) y ≠ gridSite 3 3 ∧
      applyOffset (some 2) y = gridSite 0 3 ∧ applyOffset (some 2) y ≠ gridSite 1 2 := by
  decide

/-- The canonical cell formulas are fixed by the public layout and realize every opening
if the formula statement holds. -/
theorem realizesOpening_of_formula (hF : Statements.lem_formula) {q n o ellP W h : ℕ} (layout : Layout q n o) :
    ∃ data : Sharing.SharingPublic q ellP W h (formulaSizeBound ellP W (h + 1)) (n + NB ellP),
      ∀ (x : def_bits n) (rawB : def_bits (NB ellP)), Sharing.RealizesOpening data layout x rawB := by
  obtain ⟨_, _, hf⟩ := hF
  let form : SharingCell (Routing.M q) → Fin (encodedBitCount q ellP W (h + 1)) →
      def_formula (variableCount q ellP W (h + 1) (n + NB ellP)) := fun cell f =>
    cellFormula (finProdFinEquiv.symm f).1
      (scalarDescription layout (gridSite cell.1 cell.2) (finProdFinEquiv.symm f).1) (finProdFinEquiv.symm f).2
  have size : ∀ cell f, (form cell f).size ≤ formulaSizeBound ellP W (h + 1) := fun cell f =>
    (hf layout (gridSite cell.1 cell.2) (finProdFinEquiv.symm f).1 (finProdFinEquiv.symm f).2).2.2.1
  have fits : ∀ cell f, (form cell f).vertexCount ≤
      formulaPaddingIndex (formulaSizeBound ellP W (h + 1)) + 2 := fun cell f =>
    let ⟨w, _⟩ := (Obfuscation.lem_formula_encoding.1 (form cell f) _ (size cell f)).2.2.2.2.2.2.2
    w
  refine ⟨⟨form, size, fits⟩, ?_⟩
  intro x rawB matrix
  funext cell f
  exact (hf layout (gridSite cell.1 cell.2) (finProdFinEquiv.symm f).1 (finProdFinEquiv.symm f).2).2.2.2
    (Sharing.slotPrefixFits q ellP W h (formulaSizeBound ellP W (h + 1))) matrix x rawB

end Obfuscation.TrackD

end
