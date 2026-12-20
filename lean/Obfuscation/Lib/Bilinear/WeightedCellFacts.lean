module

public import Obfuscation.Lib.Bilinear.ChildShapeFacts

/-!
Outside Lean: Mathlib.Logic.Equiv.Fin.Basic (`finProdFinEquiv`), and
Mathlib.Algebra.BigOperators.Group.Finset.Piecewise (`Fintype.prod_ite_eq'`).

Checks that the weighted child retains a cell for each grid position and
that its table and multiplier read the intended grid and matching bits.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m B B' : ℕ}

private theorem finProd_heq {u v w : ℕ} {a : Fin u × Fin w} {b : Fin v × Fin w}
    (h : u = v) (h₁ : a.1.val = b.1.val) (h₂ : a.2 = b.2) : HEq a b := by
  subst v
  exact heq_of_eq (Prod.ext (Fin.ext h₁) h₂)

private theorem weightedCoordinates {sh : Shape M} {addr : Fin M → Fin m}
    (hdiv : B' ∣ B) (g : Grid sh addr B) (c : GridCell B) :
    ∃ t : (weightedRawShape sh addr B B').reduce.Cell B',
      weightedCellUsing sh addr hdiv g c = some t := by
  let raw := weightedRawShape sh addr B B'
  let p := (weightedColumn B B' hdiv).symm c.2
  let h := finProdFinEquiv (g.bucket.1, c.1)
  have hh : finProdFinEquiv.symm h = (g.bucket.1, c.1) :=
    finProdFinEquiv.symm_apply_apply _
  let b : Fin (raw.buckets h) := (finProdFinEquiv (g.bucket.2, p.1)).cast (by
    change sh.buckets g.bucket.1 * (B / B') = sh.buckets (finProdFinEquiv.symm h).1 * (B / B')
    rw [hh])
  let i : raw.Row h := ⟨(g.group.row c.1).val, by
    change (g.group.row c.1).val ∈ splitRows sh addr B (finProdFinEquiv.symm h)
    rw [hh, splitRows_eq_image]
    exact Finset.mem_image.mpr ⟨g.group, Finset.mem_univ _, rfl⟩⟩
  let t₀ : raw.Cell B' := ⟨⟨h, b⟩, i, p.2⟩
  obtain ⟨t, hb, hr, hy⟩ := raw.exists_liftBucket_cell t₀
  have hd : weightedRawBucket (addr := addr) t₀.bucket =
      ⟨(g.bucket.1, c.1), (g.bucket.2, p.1)⟩ := by
    unfold weightedRawBucket
    change (⟨finProdFinEquiv.symm h, finProdFinEquiv.symm b⟩ :
      Σ p : sh.History × Fin B, Fin (sh.buckets p.1) × Fin (B / B')) = _
    apply Sigma.ext hh
    apply finProd_heq (congrArg (fun x : sh.History × Fin B => sh.buckets x.1) hh)
    · exact congrArg (fun x => x.1.val) (finProdFinEquiv.symm_apply_apply (g.bucket.2, p.1))
    · exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (g.bucket.2, p.1))
  let predicate := fun target : raw.reduce.Cell B' =>
    let d := weightedRawBucket (addr := addr) (raw.liftBucket target.bucket)
    d.1 == (g.bucket.1, c.1) && d.2.1.val == g.bucket.2.val &&
      d.2.2 == p.1 && target.column == p.2 && target.row.val == (g.group.row c.1).val
  change ∃ target, (raw.reduce.cells B').find? predicate = some target
  cases hf : (raw.reduce.cells B').find? predicate with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have hn := (List.find?_eq_none.mp hf) t (raw.reduce.mem_cells t)
    exfalso
    apply hn
    unfold predicate
    dsimp only
    rw [hb, hr, hy, hd]
    simp [t₀, i]

theorem weightedCell_total {sh : Shape M} {addr : Fin M → Fin m}
    (hdiv : B' ∣ B) (g : Grid sh addr B) (c : GridCell B) :
    ∃ target, weightedCellUsing sh addr hdiv g c = some target :=
  weightedCoordinates hdiv g c

theorem weightedCell_value (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round B) (P : Partition B) (hB' : 0 < B') (hdiv : B' ∣ B)
    {n : ℕ} (W : Weights S.shape (a ν.round) P n) (j₁ j₂ : Fin n)
    (g : Grid S.shape (a ν.round) B) (c : GridCell B)
    (t : (weightedChildUsing ν a S P hB' hdiv W j₁ j₂).Cell)
    (ht : weightedCellUsing S.shape (a ν.round) hdiv g c = some t) :
    (weightedChildUsing ν a S P hB' hdiv W j₁ j₂).value a t =
      intBit (W.grid g).val j₁ * intBit (W.cellWeight c) j₂ * remainder S a g c.1 c.2 := by
  let raw := weightedRawShape S.shape (a ν.round) B B'
  let d := weightedRawBucket (addr := a ν.round) (raw.liftBucket t.bucket)
  let p := (weightedColumn B B' hdiv).symm c.2
  have hcoords := List.find?_some ht
  change (d.1 == (g.bucket.1, c.1) && d.2.1.val == g.bucket.2.val &&
    d.2.2 == p.1 && t.column == p.2 && t.row.val == (g.group.row c.1).val) = true at hcoords
  simp only [Bool.and_eq_true, beq_iff_eq] at hcoords
  obtain ⟨⟨⟨⟨hh, hb⟩, hp⟩, hy⟩, hi⟩ := hcoords
  have hd : d = ⟨(g.bucket.1, c.1), (g.bucket.2, p.1)⟩ := by
    exact Sigma.ext hh (finProd_heq (congrArg (fun x => S.shape.buckets x.1) hh) hb hp)
  let r := originalRow (buckets := fun h => S.shape.buckets h.1 * (B / B'))
    (show raw.Row (raw.liftBucket t.bucket).1 from t.row)
  have hr : HEq r (g.group.row c.1) :=
    (Subtype.heq_iff_coe_eq (fun x => by
      change x ∈ S.shape.rows d.1.1 ↔ x ∈ S.shape.rows g.bucket.1
      rw [hh])).mpr hi
  -- Rewrite the coordinates together, preserving the dependent row index.
  have hcoords' : (⟨d, r⟩ : Σ d : Σ p : S.shape.History × Fin B,
      Fin (S.shape.buckets p.1) × Fin (B / B'), S.shape.Row d.1.1) =
      ⟨⟨(g.bucket.1, c.1), (g.bucket.2, p.1)⟩, g.group.row c.1⟩ :=
    Sigma.ext hd hr
  have hval := congrArg (fun z : Σ d : Σ p : S.shape.History × Fin B,
      Fin (S.shape.buckets p.1) × Fin (B / B'), S.shape.Row d.1.1 =>
    let d := z.1
    let r := z.2
    let b : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
    let y := weightedColumn B B' hdiv (d.2.2, t.column)
    let φ := (rowGroupAt S.shape (a ν.round) B d.1.1 r).elim 0
      fun pr => (W.grid ⟨b, pr.1⟩).val
    S.multiplier b r * intBit φ j₁ *
      ∏ q : Remaining ν.next,
        let v := S.table (ν.remaining q) b y (a q.val r.val)
        if q.val = ν.next then v * intBit (W.cellWeight (d.1.2, y)) j₂ else v) hcoords'
  change (weightedChildUsing ν a S P hB' hdiv W j₁ j₂).value a t = _ at hval
  rw [hval]
  dsimp only
  rw [hy, (weightedColumn B B' hdiv).apply_symm_apply, rowGroupAt_groupRow]
  let f := fun q : Remaining ν.next => S.table (ν.remaining q) g.bucket c.2
    (a q.val (g.group.row c.1).val)
  let bit := intBit (W.cellWeight c) j₂
  change S.multiplier g.bucket (g.group.row c.1) * intBit (W.grid g).val j₁ *
      (∏ q : Remaining ν.next, if q.val = ν.next then f q * bit else f q) = _
  rw [show (∏ q : Remaining ν.next, if q.val = ν.next then f q * bit else f q) =
      (∏ q, f q) * bit by
    let first : Remaining ν.next := ⟨ν.next, le_rfl⟩
    calc
      (∏ q : Remaining ν.next, if q.val = ν.next then f q * bit else f q) =
          ∏ q : Remaining ν.next, f q * (if q = first then bit else 1) := by
        apply Finset.prod_congr rfl
        intro q _
        by_cases hq : q = first
        · simp [hq, first]
        · have hv : q.val ≠ ν.next := fun he => hq (Subtype.ext he)
          simp [hq, hv]
      _ = (∏ q, f q) * bit := by
        rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' first (fun _ => bit)]]
  unfold remainder bit f
  ac_rfl

end Obfuscation.Bilinear

end
