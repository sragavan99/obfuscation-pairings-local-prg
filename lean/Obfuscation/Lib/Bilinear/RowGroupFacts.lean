module

public import Obfuscation.Defs.Bilinear.RowGroups
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Outside Lean: Mathlib.Data.Finset.Sort (`Finset.orderIsoOfFin_symm_apply`,
`Finset.orderEmbOfFin_mem`, `Finset.mem_sort`, `Finset.sort_nodup`,
`Finset.length_sort`), Mathlib.Data.Finset.Card (`List.toFinset_card_of_nodup`),
and Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
(`Fintype.prod_eq_mul_prod_compl`).

Checks that the row grouping and lookup are inverse on the full groups and
that unassigned rows are exactly the leftovers. The inverse arguments
follow the private lemmas in ForestPopulation and LevelListTotal.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem rowRank_groupRow {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    {h : sh.History} (g : RowGroup sh a B h) (x : Fin B) :
    (rowRank sh a h (g.row x)).val = (g.rank x).val := by
  rw [rowRank, Finset.orderIsoOfFin_symm_apply]
  change (rowClass sh a h (a (g.row x).val)).sort.idxOf (g.row x).val = (g.rank x).val
  rw [g.row_address x]
  change (rowClass sh a h g.address).sort.idxOf (g.classRow x).val = (g.rank x).val
  rw [← Finset.orderIsoOfFin_symm_apply _ rfl (g.classRow x)]
  simp [RowGroup.classRow]

theorem rowGroupAt_groupRow {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    {h : sh.History} (g : RowGroup sh a B h) (x : Fin B) :
    rowGroupAt sh a B h (g.row x) = some (g, x) := by
  have hB : 0 < B := Nat.zero_lt_of_lt x.isLt
  have hdiv : (g.rank x).val / B = g.2.val := by
    change (g.2.val * B + x.val) / B = g.2.val
    rw [Nat.mul_comm g.2.val, Nat.mul_add_div hB, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hmod : (g.rank x).val % B = x.val := by
    change (g.2.val * B + x.val) % B = x.val
    rw [Nat.mul_add_mod_of_lt x.isLt]
  unfold rowGroupAt
  rw [dite_eq_left hB]
  dsimp only
  have ha := g.row_address x
  have hg : (rowRank sh a h (g.row x)).val / B <
      (rowClass sh a h (a (g.row x).val)).card / B := by
    rw [rowRank_groupRow, hdiv, ha]
    exact g.2.isLt
  rw [dite_eq_left hg]
  apply congrArg some
  apply Prod.ext
  · apply Sigma.ext ha
    apply (Fin.heq_ext_iff (congrArg (fun addr => (rowClass sh a h addr).card / B) ha)).mpr
    exact (congrArg (· / B) (rowRank_groupRow g x)).trans hdiv
  · exact Fin.ext ((congrArg (· % B) (rowRank_groupRow g x)).trans hmod)

variable {M m B : ℕ}

theorem groupAt_row {sh : Shape M} {addr : Fin M → Fin m}
    {h : sh.History} {i : sh.Row h} {g : RowGroup sh addr B h} {x : Fin B}
    (hgroup : rowGroupAt sh addr B h i = some (g, x)) : g.row x = i := by
  unfold rowGroupAt at hgroup
  split at hgroup
  · dsimp only at hgroup
    split at hgroup
    · cases hgroup
      apply Subtype.ext
      let j := (rowRank sh addr h i).val
      let rows := rowClass sh addr h (addr i.val)
      have hRank : j / B * B + j % B = j := by
        rw [Nat.mul_comm (j / B), Nat.div_add_mod]
      have hLt : j / B * B + j % B < rows.card := hRank.symm ▸ (rowRank sh addr h i).isLt
      change (rows.orderIsoOfFin rfl ⟨j / B * B + j % B, hLt⟩).val = i.val
      rw [show (⟨j / B * B + j % B, hLt⟩ : Fin rows.card) = rowRank sh addr h i
        from Fin.ext hRank]
      simp [rows, rowRank]
    · contradiction
  · contradiction

private theorem leftover_of_no_group {sh : Shape M} {addr : Fin M → Fin m}
    {h : sh.History} (i : sh.Row h) (hB : 0 < B)
    (hnone : rowGroupAt sh addr B h i = none) : i.val ∈ leftoverRows sh addr B h := by
  let rows := rowClass sh addr h (addr i.val)
  let j := (rowRank sh addr h i).val
  have hstart : rows.card / B * B ≤ j := by
    apply (Nat.le_div_iff_mul_le hB).mp
    by_contra! hlt
    rw [rowGroupAt, dite_eq_left hB] at hnone
    dsimp only at hnone
    rw [dite_eq_left hlt] at hnone
    contradiction
  have hj : j < rows.sort.length := by
    rw [Finset.length_sort]
    exact (rowRank sh addr h i).isLt
  have hrow : rows.sort[j] = i.val := by
    calc
      rows.sort[j] = ((rows.orderIsoOfFin rfl (rowRank sh addr h i)).val) := rfl
      _ = i.val := by simp [rowRank, rows]
  apply Finset.mem_biUnion.mpr
  refine ⟨addr i.val, Finset.mem_univ _, ?_⟩
  rw [leftoverClass, List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨j - rows.card / B * B, ?_, ?_⟩
  · change j - rows.card / B * B < (rows.sort.drop (rows.card / B * B)).length
    rw [List.length_drop]
    omega
  · rw [List.getElem_drop]
    change rows.sort[rows.card / B * B + (j - rows.card / B * B)] = i.val
    simpa only [Nat.add_sub_of_le hstart] using hrow


theorem leftoverClass_card (sh : Shape M) (a : Fin M → Fin m)
    (B : ℕ) (h : sh.History) (y : Fin m) :
    (leftoverClass sh a B h y).card = (rowClass sh a h y).card % B := by
  unfold leftoverClass
  rw [List.toFinset_card_of_nodup (Finset.sort_nodup _ _).drop,
    List.length_drop, Finset.length_sort]
  have h := Nat.div_add_mod (rowClass sh a h y).card B
  rw [Nat.mul_comm B] at h
  omega

theorem rowGroupAt_eq_none_iff_leftover {sh : Shape M} {addr : Fin M → Fin m}
    {h : sh.History} (i : sh.Row h) (hB : 0 < B) :
    rowGroupAt sh addr B h i = none ↔ i.val ∈ leftoverRows sh addr B h := by
  refine ⟨leftover_of_no_group i hB, ?_⟩
  intro hi
  obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hi
  let rows := rowClass sh addr h y
  change i.val ∈ (rows.sort.drop (rows.card / B * B)).toFinset at hy
  rw [List.mem_toFinset, List.mem_iff_getElem] at hy
  obtain ⟨j, hj, he⟩ := hy
  rw [List.getElem_drop] at he
  have hrow : i.val ∈ rows := (Finset.mem_sort _).mp (he ▸ List.getElem_mem _)
  have hy' : addr i.val = y := (Finset.mem_filter.mp hrow).2
  subst y
  rw [rowGroupAt, dite_eq_left hB]
  dsimp only
  rw [dite_eq_right]
  intro hlt
  have hlo := (Nat.div_lt_iff_lt_mul hB).mp hlt
  have hr := Finset.orderIsoOfFin_symm_apply (rowClass sh addr h (addr i.val)) rfl
    ⟨i.val, hrow⟩
  change (rowRank sh addr h i).val = rows.sort.idxOf i.val at hr
  have hj' : rows.card / B * B + j < rows.sort.length := by
    rw [List.length_drop] at hj
    omega
  have hidx := (Finset.sort_nodup rows (· ≤ ·)).idxOf_getElem _ hj'
  rw [he] at hidx
  rw [hidx] at hr
  change (rowRank sh addr h i).val < rows.card / B * B at hlo
  omega

theorem remaining_product {k : ℕ} (ν : Step k) {R : Type*} [CommMonoid R]
    (f : Remaining ν.round → R) :
    ∏ q : Remaining ν.round, f q =
      f ⟨ν.round, le_rfl⟩ * ∏ q : Remaining ν.next, f (ν.remaining q) := by
  let cur : Remaining ν.round := ⟨ν.round, le_rfl⟩
  let e : Remaining ν.next ≃ {q : Remaining ν.round // q ≠ cur} :=
    { toFun := fun q => ⟨ν.remaining q, by
        intro h
        have he := congrArg (fun p : Remaining ν.round => p.val.val) h
        have hq := q.property
        change ν.val + 1 ≤ q.val.val at hq
        change q.val.val = ν.val at he
        omega⟩
      invFun := fun q => ⟨q.val.val, by
        have hle := q.val.property
        have hne : q.val.val.val ≠ ν.val := by
          intro h
          exact q.property (Subtype.ext (Fin.ext h))
        change ν.val + 1 ≤ q.val.val.val
        change ν.val ≤ q.val.val.val at hle
        omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.prod_eq_mul_prod_compl cur f,
    Finset.prod_subtype (p := fun q => q ≠ cur) _ (by simp) f]
  congr 1
  exact (Fintype.prod_equiv e (fun q => f (ν.remaining q)) (fun q => f q.val)
    (fun _ => rfl)).symm

theorem grid_value_factors {k M m B : ℕ} {ν : Step k}
    (S : State M m ν.round B) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (x y : Fin B) :
    S.value a (g.cell x y) = columnFactor S a g y * remainder S a g x y := by
  unfold State.value columnFactor remainder
  rw [remaining_product ν]
  change S.multiplier g.bucket (g.group.row x) *
      (S.table ⟨ν.round, le_rfl⟩ g.bucket y (a ν.round (g.group.row x).val) * _) = _
  rw [g.group.row_address x]
  ac_rfl

end Obfuscation.Bilinear

end
