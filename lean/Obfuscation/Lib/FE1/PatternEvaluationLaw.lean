module

public import Obfuscation.Defs.FE1.PatternForms
public import Obfuscation.Proofs.lem_share_correct

/-!
Outside Lean: Mathlib's finite-product indicators and finite-set list membership, and Lean's finite
indices, merge sort, XOR and bit arithmetic.

Checks that one seed pattern matches each cell and that this pattern supplies every template read.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling OpenPower Sharing Routing OutputMatrix

variable {q ellP W h S₀ XLen arity nG : ℕ}

theorem templateSlotList_length_le (template : Template q ellP W h S₀) :
    (templateSlotList template).length ≤ 6 := by
  simpa only [templateSlotList, List.length_mergeSort, Finset.length_toList] using
    templateSlots_card_le_six template

private theorem patternSlot_exists (template : Template q ellP W h S₀)
    {slot : TemplateSlot q ellP W h S₀} (hslot : slot ∈ templateSlots template) :
    ∃ i : Fin 6, paddedTemplateSlot template i = slot := by
  have hmem : slot ∈ templateSlotList template := by
    simpa only [templateSlotList, List.mem_mergeSort, Finset.mem_toList] using hslot
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  let j : Fin 6 := Fin.castLE (templateSlotList_length_le template) i
  refine ⟨j, ?_⟩
  simpa only [paddedTemplateSlot, j, Fin.val_castLE, List.getElem?_eq_getElem i.isLt,
    Option.getD_some, List.get_eq_getElem] using hi

private theorem pattern_column_xor {j q p : ℕ} (i : ℕ) (hj : j < 2 ^ q) (hp : p < q) :
    i * 2 ^ q + (j ^^^ 2 ^ p) = (i * 2 ^ q + j) ^^^ 2 ^ p := by
  have hflip := Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by decide) hp)
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.mul_comm i, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hflip,
    Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_two_pow]
  by_cases hb : b < q
  · simp [hb]
  · simp [hb, show p ≠ b by omega]

private theorem pattern_row_xor {j q : ℕ} (i p : ℕ) (hj : j < 2 ^ q) :
    (i ^^^ 2 ^ p) * 2 ^ q + j = (i * 2 ^ q + j) ^^^ 2 ^ (q + p) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.mul_comm (i ^^^ 2 ^ p), Nat.mul_comm i]
  simp only [Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hb : b < q
  · simp [hb, show q + p ≠ b by omega]
  · simp [hb, show q + p = b ↔ p = b - q by omega]

theorem pattern_offset_grid (o : Offset q) (i j : Fin (M q)) :
    gridSite (rowPermutation q (offsetCode o) i) (columnPermutation q (offsetCode o) j) =
      applyOffset o (gridSite i j) := by
  apply Fin.ext
  cases o with
  | none => simp [rowPermutation, columnPermutation, offsetCode, applyOffset]
  | some p =>
    have hp := p.isLt
    by_cases hpq : p.val < q
    · have hcol : 0 < p.val + 1 ∧ p.val + 1 ≤ q := by omega
      have hrow : ¬ q < p.val + 1 := by omega
      simpa [offsetCode, rowPermutation, columnPermutation, hcol, hrow, gridSite, applyOffset,
        flipSite, flipCoordinate] using pattern_column_xor i.val j.isLt hpq
    · have hcol : ¬ (0 < p.val + 1 ∧ p.val + 1 ≤ q) := by omega
      have hrow : q < p.val + 1 := by omega
      have hdiff : p.val + 1 - q - 1 = p.val - q := by omega
      have hsum : q + (p.val - q) = p.val := by omega
      simpa [offsetCode, rowPermutation, columnPermutation, hcol, hrow, gridSite, applyOffset,
        flipSite, flipCoordinate, hdiff, hsum, hpq] using
        pattern_row_xor i.val (p.val - q) j.isLt

theorem pattern_grid_row (i j : Fin (M q)) : (gridSite i j).row = i := by
  apply Fin.ext
  change (i.val * M q + j.val) / M q = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos q), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem pattern_grid_column (i j : Fin (M q)) : (gridSite i j).column = j := by
  apply Fin.ext
  change (i.val * M q + j.val) % M q = j.val
  rw [Nat.mul_add_mod_of_lt j.isLt]

private theorem templateSlotAt_permuted (cell : SharingCell (M q)) (slot : TemplateSlot q ellP W h S₀) :
    templateSlotAt cell slot =
      (slot.1, slot.2.1, rowPermutation q (offsetCode slot.2.2) cell.1,
        columnPermutation q (offsetCode slot.2.2) cell.2) := by
  simp only [templateSlotAt, ← pattern_offset_grid, pattern_grid_row, pattern_grid_column]

/-- The pattern determined by the addressed seeds at one cell. -/
def rootMatchedPattern (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (template : Template q ellP W h S₀) (cell : SharingCell (M q)) : RootPattern arity :=
  fun b =>
    let slot := paddedTemplateSlot template b.divNat
    let col := columnPermutation q (offsetCode slot.2.2) cell.2
    seeds slot.1 slot.2.1 col (patternAddress template wire hnG b cell.1)

theorem patternArrays_bit (template : Template q ellP W h S₀)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (pattern : RootPattern arity) : BitArrays (patternArrays template seeds pattern) := by
  intro b a j
  unfold patternArrays
  dsimp only
  split <;> simp [IsBit]

theorem patternArrays_product (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (template : Template q ellP W h S₀) (cell : SharingCell (M q))
    (pattern : RootPattern arity) :
    arrayProduct (patternAddress template wire hnG) (patternArrays template seeds pattern) cell.1 cell.2 =
      if pattern = rootMatchedPattern (arity := arity) wire hnG seeds template cell then 1 else 0 := by
  classical
  unfold arrayProduct
  split
  · rename_i hp
    simp only [hp, patternArrays, rootMatchedPattern, ite_true, Finset.prod_const_one]
  · rename_i hp
    have h : ¬ ∀ b, pattern b = rootMatchedPattern (arity := arity) wire hnG seeds template cell b :=
      fun hh => hp (funext hh)
    obtain ⟨b, hb⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    change (if rootMatchedPattern (arity := arity) wire hnG seeds template cell b = pattern b then (1 : ℤ) else 0) = 0
    exact ite_eq_right (Ne.symm hb)

private theorem patternSlotBit_matched (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG)
    (hw : ∀ u r, (wire u r).arity = arity)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (template : Template q ellP W h S₀) (cell : SharingCell (M q)) (r : Fin 6) :
    patternSlotBit wire cell template (rootMatchedPattern (arity := arity) wire hnG seeds template cell) r =
      readTemplateOutput (fun u a j i => (wire u i).eval (seeds u a j)) (templateSlotAt cell (paddedTemplateSlot template r)) := by
  let slot := paddedTemplateSlot template r
  let i := rowPermutation q (offsetCode slot.2.2) cell.1
  let j := columnPermutation q (offsetCode slot.2.2) cell.2
  let row := wire slot.1 i
  have hh : row.arity = arity := hw _ _
  rw [templateSlotAt_permuted]
  unfold patternSlotBit
  change (if ha : row.arity = arity then
    row.table (fun x => rootMatchedPattern (arity := arity) wire hnG seeds template cell (finProdFinEquiv (r, Fin.cast ha x)))
    else false) = row.eval (seeds slot.1 slot.2.1 j)
  rw [dite_eq_left hh]
  unfold SPRG.Row.eval
  congr 1
  funext x
  let b := finProdFinEquiv (r, Fin.cast hh x)
  have hpair : (b.divNat, b.modNat) = (r, Fin.cast hh x) :=
    finProdFinEquiv.symm_apply_apply _
  have hdiv : b.divNat = r := congrArg Prod.fst hpair
  have hmod : b.modNat = Fin.cast hh x := congrArg Prod.snd hpair
  have hindex : b.modNat.val < row.arity := by
    rw [hmod]
    exact x.isLt
  have haddr : patternAddress template wire hnG b cell.1 = row.addresses x := by
    let select (i' : Fin 6) :=
      let slot' := paddedTemplateSlot template i'
      let row' := wire slot'.1 (rowPermutation q (offsetCode slot'.2.2) cell.1)
      if h : b.modNat.val < row'.arity then row'.addresses ⟨b.modNat.val, h⟩ else ⟨0, hnG⟩
    change select b.divNat = _
    rw [hdiv]
    change (if h : b.modNat.val < row.arity then row.addresses ⟨b.modNat.val, h⟩ else ⟨0, hnG⟩) = _
    rw [dite_eq_left hindex]
    congr 1
    exact Fin.ext (congrArg (fun y : Fin arity => y.val) hmod)
  change rootMatchedPattern (arity := arity) wire hnG seeds template cell b = _
  unfold rootMatchedPattern
  simp only [hdiv, haddr]
  rfl

theorem patternValue_matched (data : SharingPublic q ellP W h S₀ XLen)
    (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG) (hw : ∀ u r, (wire u r).arity = arity)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (xs : SharingInputShares XLen (h + 1)) (cell : SharingCell (M q)) (template : Template q ellP W h S₀)
    (beta : Bool) (hinput : ∀ r, templateInputRead data cell template = some r → xs r.1 r.2 = bitValue beta) :
    patternValue data wire cell template (rootMatchedPattern (arity := arity) wire hnG seeds template cell) beta =
      ((templateValue data xs (fun u a j i => (wire u i).eval (seeds u a j)) cell template).val : ℤ) := by
  unfold patternValue
  apply congrArg (fun value : ZMod 2 => (value.val : ℤ))
  apply templateValue_dependsOn_reads
  · intro read hr
    obtain ⟨slot, hslot, hread⟩ := Finset.mem_image.mp (templateOutputReads_subset data cell template hr)
    obtain ⟨i, hi⟩ := patternSlot_exists template hslot
    let ok : Fin 6 → Bool := fun r => templateSlotAt cell (paddedTemplateSlot template r) == read
    have hOk : ok i = true := beq_iff_eq.mpr (hi.symm ▸ hread)
    have hSome : ((List.finRange 6).find? ok).isSome :=
      List.find?_isSome.mpr ⟨i, List.mem_finRange _, hOk⟩
    change ((List.finRange 6).find? ok).elim false
        (patternSlotBit wire cell template (rootMatchedPattern (arity := arity) wire hnG seeds template cell)) = _
    cases hf : (List.finRange 6).find? ok with
    | none => simp [hf] at hSome
    | some found =>
      have hfound : ok found = true := List.find?_some hf
      have heq : templateSlotAt cell (paddedTemplateSlot template found) = read := beq_iff_eq.mp hfound
      exact (patternSlotBit_matched wire hnG hw seeds template cell found).trans (congrArg _ heq)
  · intro r hr
    rw [hinput r hr]
    exact ite_eq_left (hr.trans (congrArg some (Prod.eta r).symm))

end Obfuscation.FE1

end
