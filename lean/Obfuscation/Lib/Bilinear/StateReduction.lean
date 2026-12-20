module

public import Obfuscation.Defs.Bilinear.State

/-!
Outside Lean: Mathlib.Data.Finset.Sort (`Finset.orderIsoOfFin`,
`Finset.orderEmbOfFin_mem`), and Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`Finset.sum_filter`), Mathlib.Algebra.BigOperators.Group.Finset.Defs
(`Finset.sum_attach`).

Checks that history reduction preserves the cells and their count.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

namespace Shape

theorem cell_eq_of_coordinates {M w : ℕ} {sh : Shape M} {c d : sh.Cell w}
    (hh : c.bucket.1.val = d.bucket.1.val) (hb : c.bucket.2.val = d.bucket.2.val)
    (hr : c.row.val = d.row.val) (hy : c.column.val = d.column.val) : c = d := by
  rcases c with ⟨⟨h, b⟩, i, y⟩
  rcases d with ⟨⟨h', b'⟩, i', y'⟩
  have eh : h = h' := Fin.ext hh
  subst h'
  have eb : b = b' := Fin.ext hb
  have ei : i = i' := Subtype.ext hr
  have ey : y = y' := Fin.ext hy
  subst b' i' y'
  rfl

theorem reduced_reduce {M : ℕ} (sh : Shape M) : sh.reduce.Reduced := by
  intro h
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sh.liveHistories rfl h)).2

theorem rowBucketCount_reduce {M : ℕ} (sh : Shape M) :
    sh.reduce.rowBucketCount = sh.rowBucketCount := by
  let f := fun h : sh.History => (sh.rows h).card * sh.buckets h
  change (∑ h : Fin sh.liveHistories.card, f (sh.liveHistory h)) = ∑ h, f h
  calc
    (∑ h : Fin sh.liveHistories.card, f (sh.liveHistory h)) =
        ∑ h : ↥sh.liveHistories, f h.val :=
      Equiv.sum_comp (sh.liveHistories.orderIsoOfFin rfl).toEquiv (fun h => f h.val)
    _ = ∑ h ∈ sh.liveHistories, f h := Finset.sum_attach _ _
    _ = ∑ h, f h := by
      rw [liveHistories, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro h _
      split
      · rfl
      · rename_i hdead
        unfold f
        obtain hrow | hbucket := not_and_or.mp hdead
        · have : (sh.rows h).card = 0 := by omega
          simp [this]
        · have : sh.buckets h = 0 := by omega
          simp [this]

theorem cellCount_reduce {M : ℕ} (sh : Shape M) (w : ℕ) :
    sh.reduce.cellCount w = sh.cellCount w := by
  simp only [cellCount, rowBucketCount_reduce]

end Shape

namespace State

variable {k M m w : ℕ} {ν : Fin k}

theorem liftCell_bijective (S : State M m ν w) : Function.Bijective S.liftCell := by
  constructor
  · intro c d he
    have history : S.shape.liveHistory c.bucket.1 = S.shape.liveHistory d.bucket.1 :=
      congrArg (fun x : S.Cell => x.bucket.1) he
    apply Shape.cell_eq_of_coordinates
    · exact congrArg Fin.val (S.shape.liveHistory.injective history)
    · exact congrArg (fun x : S.Cell => x.bucket.2.val) he
    · exact congrArg (fun x : S.Cell => x.row.val) he
    · exact congrArg (fun x : S.Cell => x.column.val) he
  · intro c
    have hmem : c.bucket.1 ∈ S.shape.liveHistories :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨c.row.val, c.row.property⟩,
        Nat.zero_lt_of_lt c.bucket.2.isLt⟩
    let e := S.shape.liveHistories.orderIsoOfFin rfl
    let h := e.symm ⟨c.bucket.1, hmem⟩
    have hh : S.shape.liveHistory h = c.bucket.1 :=
      congrArg Subtype.val (e.apply_symm_apply ⟨c.bucket.1, hmem⟩)
    let b : Fin (S.shape.reduce.buckets h) :=
      ⟨c.bucket.2.val, by simpa only [Shape.reduce, hh] using c.bucket.2.isLt⟩
    let i : S.shape.reduce.Row h :=
      ⟨c.row.val, by simpa only [Shape.reduce, hh] using c.row.property⟩
    refine ⟨⟨⟨h, b⟩, i, c.column⟩, ?_⟩
    exact Shape.cell_eq_of_coordinates (congrArg Fin.val hh) rfl rfl rfl

end State

end Obfuscation.Bilinear

end
