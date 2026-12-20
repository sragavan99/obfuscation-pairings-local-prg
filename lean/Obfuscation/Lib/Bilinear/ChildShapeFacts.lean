module

public import Obfuscation.Defs.Bilinear.Children
public import Obfuscation.Lib.Bilinear.RowGroupFacts
public import Obfuscation.Lib.Bilinear.StateReduction
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Outside Lean: Mathlib.Data.Finset.Card (`Finset.card_image_of_injective`),
Mathlib.Data.Fintype.Sigma (`Fintype.card_sigma`), and
Mathlib.Algebra.BigOperators.Group.Finset.Sigma (`Fintype.sum_prod_type`,
`Fintype.sum_sigma`).

Checks the row sets retained by child histories and the number of cells in
the weighted child. Also checks completeness of the child-coordinate lookup.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {M m B B' : ℕ}

theorem Shape.exists_liftBucket_cell (sh : Shape M) (c : sh.Cell B) :
    ∃ d : sh.reduce.Cell B, sh.liftBucket d.bucket = c.bucket ∧
      d.row.val = c.row.val ∧ d.column = c.column := by
  have hmem : c.bucket.1 ∈ sh.liveHistories :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨c.row.val, c.row.property⟩,
      Nat.zero_lt_of_lt c.bucket.2.isLt⟩
  let e := sh.liveHistories.orderIsoOfFin rfl
  let h := e.symm ⟨c.bucket.1, hmem⟩
  have hh : sh.liveHistory h = c.bucket.1 := congrArg Subtype.val (e.apply_symm_apply _)
  let b : Fin (sh.reduce.buckets h) :=
    ⟨c.bucket.2.val, by simpa only [Shape.reduce, hh] using c.bucket.2.isLt⟩
  let i : sh.reduce.Row h :=
    ⟨c.row.val, by simpa only [Shape.reduce, hh] using c.row.property⟩
  refine ⟨⟨⟨h, b⟩, i, c.column⟩, ?_, rfl, rfl⟩
  exact Sigma.ext hh ((Fin.heq_ext_iff (congrArg sh.buckets hh)).mpr rfl)

theorem Shape.mem_cells (sh : Shape M) (c : sh.Cell B) : c ∈ sh.cells B := by
  rcases c with ⟨⟨h, b⟩, i, y⟩
  unfold Shape.cells
  exact List.mem_flatMap.mpr ⟨h, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨b, List.mem_finRange _, List.mem_flatMap.mpr
      ⟨⟨i.val, (Finset.mem_sort _).mpr i.property⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨y, List.mem_finRange _, rfl⟩⟩⟩⟩

theorem rowGroup_row_injective {sh : Shape M} {a : Fin M → Fin m} {h : sh.History}
    (x : Fin B) : Function.Injective (fun g : RowGroup sh a B h => (g.row x).val) := by
  intro g g' he
  have hh := congrArg (rowGroupAt sh a B h) (Subtype.ext he : g.row x = g'.row x)
  rw [rowGroupAt_groupRow, rowGroupAt_groupRow] at hh
  exact congrArg Prod.fst (Option.some.inj hh)

theorem splitRows_eq_image (sh : Shape M) (a : Fin M → Fin m)
    (h : sh.History) (x : Fin B) :
    splitRows sh a B (h, x) = (rowGroups sh a B h).image fun g => (g.row x).val := by
  ext i
  constructor
  · intro hi
    obtain ⟨hr, hgroup⟩ := splitRows_mem hi
    cases hg : rowGroupAt sh a B h ⟨i, hr⟩ with
    | none => simp [hg] at hgroup
    | some gx =>
      obtain ⟨g, x'⟩ := gx
      rw [hg] at hgroup
      have he : x' = x := Option.some.inj hgroup
      subst x'
      exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, congrArg Subtype.val (groupAt_row hg)⟩
  · intro hi
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨g.row x, Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, by simp [rowGroupAt_groupRow]⟩, rfl⟩

theorem splitRows_card (sh : Shape M) (a : Fin M → Fin m) (h : sh.History) (x : Fin B) :
    (splitRows sh a B (h, x)).card = (rowGroups sh a B h).card := by
  rw [splitRows_eq_image]
  exact Finset.card_image_of_injective _ (rowGroup_row_injective x)

theorem grids_card_sum (sh : Shape M) (a : Fin M → Fin m) (B : ℕ) :
    (grids sh a B).card = ∑ h : sh.History, sh.buckets h * (rowGroups sh a B h).card := by
  rw [grids, Finset.card_univ, Fintype.card_sigma, Fintype.sum_sigma]
  simp [rowGroups, Finset.sum_const]

theorem weightedShape_cellCount (sh : Shape M) (a : Fin M → Fin m)
    (hdiv : B' ∣ B) :
    (weightedRawShape sh a B B').reduce.cellCount B' = (grids sh a B).card * B ^ 2 := by
  rw [Shape.cellCount_reduce, grids_card_sum]
  let f := fun p : sh.History × Fin B =>
    (splitRows sh a B p).card * (sh.buckets p.1 * (B / B'))
  change B' * (∑ h : Fin (sh.historyCount * B), f (finProdFinEquiv.symm h)) = _
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]
  simp only [f, splitRows_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [pow_two]
  calc
    B' * (B * (Fintype.card (RowGroup sh a B h) * (sh.buckets h * (B / B')))) =
        (B / B' * B') * B * (sh.buckets h * Fintype.card (RowGroup sh a B h)) := by ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel hdiv]; ac_rfl

end Obfuscation.Bilinear

end
