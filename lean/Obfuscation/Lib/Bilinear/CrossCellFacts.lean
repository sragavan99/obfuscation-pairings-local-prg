module

public import Obfuscation.Lib.Bilinear.ChildShapeFacts

/-!
Outside Lean: Mathlib.Logic.Equiv.Fin.Basic (`finProdFinEquiv`),
Mathlib.Algebra.BigOperators.Fin (`finSigmaFinEquiv`), and
Mathlib.Logic.Equiv.Defs (`Equiv.sigmaCongr`, `Equiv.prodCongr`).

Checks the existence and value of a nonpadding subtraction-child cell at
each grid position and column occurring in the corresponding cross list.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

variable {k M m B B' : ℕ}

private def crossBucketEquiv (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) (B' : ℕ) :
    (crossRawShape sh addr P B').Bucket ≃
      Σ p : sh.History × Fin B, Fin (sh.buckets p.1) ×
        (Σ y : Fin B, Fin (P.segmentCount (p.2, y) B')) :=
  Equiv.sigmaCongr finProdFinEquiv.symm fun _ =>
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSigmaFinEquiv.symm)

private theorem crossBucketEquiv_apply (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (B' : ℕ) (b : (crossRawShape sh addr P B').Bucket) :
    crossBucketEquiv sh addr P B' b = crossRawBucket b := rfl

theorem crossRawBucket_injective (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (B' : ℕ) :
    Function.Injective (crossRawBucket (sh := sh) (addr := addr) (P := P) (B' := B')) :=
  (crossBucketEquiv sh addr P B').injective

theorem crossCellUsing_coords {sh : Shape M} {addr : Fin M → Fin m} {P : Partition B}
    {g : Grid sh addr B} {c c' : GridCell B} {i : ℕ}
    {t : ((crossRawShape sh addr P B').reduce).Cell B'}
    (hi : (P.crossList (c'.1, c.2)).idxOf? c'.2 = some i)
    (ht : crossCellUsing sh addr P B' g c c' = some t) :
    let raw := crossRawShape sh addr P B'
    let d := crossRawBucket (raw.liftBucket t.bucket)
    d.1 = (g.bucket.1, c'.1) ∧ d.2.1.val = g.bucket.2.val ∧
      d.2.2.1 = c.2 ∧ d.2.2.2.val = i / B' ∧
      t.column.val = i % B' ∧ t.row.val = (g.group.row c'.1).val := by
  unfold crossCellUsing at ht
  dsimp only at ht
  rw [hi] at ht
  have hh := List.find?_some (show _ = some t from ht)
  dsimp only at hh ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  tauto

theorem crossCellUsing_total {sh : Shape M} {addr : Fin M → Fin m} {P : Partition B}
    (hB' : 0 < B') (g : Grid sh addr B) (c c' : GridCell B)
    (hc : c'.2 ∈ P.crossList (c'.1, c.2)) :
    ∃ target, crossCellUsing sh addr P B' g c c' = some target := by
  let raw := crossRawShape sh addr P B'
  let L := P.crossList (c'.1, c.2)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hc)
  obtain ⟨hiLen, hiGet, _⟩ := List.idxOf?_eq_some_iff.mp hi
  have hL : L.length ≤ B' * (L.length ⌈/⌉ B') := (ceilDiv_le_iff_le_mul hB').mp le_rfl
  let z : Fin (P.segmentCount (c'.1, c.2) B') := ⟨i / B', (Nat.div_lt_iff_lt_mul hB').mpr
    (hiLen.trans_le (by change L.length ≤ (L.length ⌈/⌉ B') * B'; simpa only [Nat.mul_comm] using hL))⟩
  let y : Fin B' := ⟨i % B', Nat.mod_lt _ hB'⟩
  let e := crossBucketEquiv sh addr P B'
  let b := e.symm ⟨(g.bucket.1, c'.1), (g.bucket.2, ⟨c.2, z⟩)⟩
  have hb : crossRawBucket b = ⟨(g.bucket.1, c'.1), (g.bucket.2, ⟨c.2, z⟩)⟩ :=
    (crossBucketEquiv_apply sh addr P B' b).symm.trans (e.apply_symm_apply _)
  have hloc : finProdFinEquiv.symm b.1 = (g.bucket.1, c'.1) := congrArg Sigma.fst hb
  let row : raw.Row b.1 := ⟨(g.group.row c'.1).val, by
    change (g.group.row c'.1).val ∈ splitRows sh addr B (finProdFinEquiv.symm b.1)
    rw [hloc, splitRows_eq_image]
    exact Finset.mem_image.mpr ⟨g.group, Finset.mem_univ _, rfl⟩⟩
  let target₀ : raw.Cell B' := ⟨b, row, y⟩
  obtain ⟨target, hbucket, hrow, hcol⟩ := raw.exists_liftBucket_cell target₀
  let predicate := fun term : raw.reduce.Cell B' =>
    let d := crossRawBucket (addr := addr) (raw.liftBucket term.bucket)
    d.1 == (g.bucket.1, c'.1) && d.2.1.val == g.bucket.2.val &&
    d.2.2.1 == c.2 && d.2.2.2.val == i / B' && term.column.val == i % B' &&
    term.row.val == (g.group.row c'.1).val
  unfold crossCellUsing
  dsimp only
  rw [hi]
  change ∃ t, (raw.reduce.cells B').find? predicate = some t
  cases hf : (raw.reduce.cells B').find? predicate with
  | some t => exact ⟨t, rfl⟩
  | none =>
    exfalso
    apply (List.find?_eq_none.mp hf) target (raw.reduce.mem_cells target)
    unfold predicate
    dsimp only
    rw [hbucket, hrow, hcol]
    change (let d := crossRawBucket b; _) = true
    rw [hb]
    simp [target₀, row, z, y]

theorem crossCellUsing_of_mem_list (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round B) (P : Partition B) (hB' : 0 < B')
    (g : Grid S.shape (a ν.round) B) (c c' : GridCell B)
    (hc : c'.2 ∈ P.crossList (c'.1, c.2)) :
    ∃ target : (crossChildUsing ν a S P hB').Cell,
      crossCellUsing S.shape (a ν.round) P B' g c c' = some target ∧
      ¬isCrossPadding S.shape (a ν.round) P B' target ∧
      columnFactor S a g c.2 * remainder S a g c'.1 c'.2 =
        (crossChildUsing ν a S P hB').value a target := by
  obtain ⟨t, ht⟩ := crossCellUsing_total hB' g c c' hc
  let raw := crossRawShape S.shape (a ν.round) P B'
  let d := crossRawBucket (addr := a ν.round) (raw.liftBucket t.bucket)
  let L := P.crossList (c'.1, c.2)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hc)
  obtain ⟨hh, hb, hc₂, hz, hy, hr⟩ := crossCellUsing_coords hi ht
  obtain ⟨hiLen, hiGet, _⟩ := List.idxOf?_eq_some_iff.mp hi
  have hIndex : d.2.2.2.val * B' + t.column.val = i := by
    rw [hz, hy, Nat.mul_comm, Nat.div_add_mod]
  let z : Fin (P.segmentCount (c'.1, c.2) B') :=
    ⟨i / B', (Nat.div_lt_iff_lt_mul hB').mpr
      (hiLen.trans_le (by
        rw [Nat.mul_comm]
        exact (ceilDiv_le_iff_le_mul hB').mp le_rfl))⟩
  have equalCoords (p : S.shape.History × Fin B)
      (x : Fin (S.shape.buckets p.1) × (Σ y : Fin B, Fin (P.segmentCount (p.2, y) B')))
      (eh : p = (g.bucket.1, c'.1)) (eb : x.1.val = g.bucket.2.val)
      (ec : x.2.1 = c.2) (ez : x.2.2.val = i / B') :
      HEq x (g.bucket.2, (⟨c.2, z⟩ : Σ y : Fin B, Fin (P.segmentCount (c'.1, y) B'))) := by
    subst p
    apply heq_of_eq
    exact Prod.ext (Fin.ext eb) (Sigma.ext ec
      ((Fin.heq_ext_iff (congrArg (fun y => P.segmentCount (c'.1, y) B') ec)).mpr ez))
  have hd : d = ⟨(g.bucket.1, c'.1), (g.bucket.2, ⟨c.2, z⟩)⟩ :=
    Sigma.ext hh (equalCoords d.1 d.2 hh hb hc₂ hz)
  have hnp : ¬isCrossPadding S.shape (a ν.round) P B' t := by
    change ¬ (P.crossList (d.1.2, d.2.2.1)).length ≤ d.2.2.2.val * B' + t.column.val
    rw [hIndex, hd]
    exact Nat.not_le_of_lt hiLen
  refine ⟨t, ht, hnp, ?_⟩
  let r := originalRow (buckets := fun h => S.shape.buckets h.1 * crossBucketsPerOriginal P B' h.2)
    (show raw.Row (raw.liftBucket t.bucket).1 from t.row)
  have hrow : HEq r (g.group.row c'.1) :=
    (Subtype.heq_iff_coe_eq (fun x => by
      change x ∈ S.shape.rows d.1.1 ↔ x ∈ S.shape.rows g.bucket.1
      rw [hh])).mpr hr
  have hdescr : (⟨d, r⟩ : Σ d : Σ p : S.shape.History × Fin B,
      Fin (S.shape.buckets p.1) × (Σ y : Fin B, Fin (P.segmentCount (p.2, y) B')),
      S.shape.Row d.1.1) = ⟨⟨(g.bucket.1, c'.1), (g.bucket.2, ⟨c.2, z⟩)⟩, g.group.row c'.1⟩ :=
    Sigma.ext hd hrow
  have hvalue := congrArg (fun arg : Σ d : Σ p : S.shape.History × Fin B,
      Fin (S.shape.buckets p.1) × (Σ y : Fin B, Fin (P.segmentCount (p.2, y) B')),
      S.shape.Row d.1.1 =>
    let d := arg.1
    let r := arg.2
    let b : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
    let y := P.segmentEntry (d.1.2, d.2.2.1) B' d.2.2.2 t.column
    S.multiplier b r * S.table ⟨ν.round, le_rfl⟩ b d.2.2.1 (a ν.round r.val) *
      ∏ q : Remaining ν.next, S.table (ν.remaining q) b y (a q.val r.val)) hdescr
  change (crossChildUsing ν a S P hB').value a t = _ at hvalue
  rw [hvalue]
  dsimp only
  have he : P.segmentEntry (c'.1, c.2) B' z t.column = c'.2 := by
    have hpos : z.val * B' + t.column.val = i := by
      rw [hy]
      exact (Nat.mul_comm _ _).symm ▸ Nat.div_add_mod i B'
    unfold Partition.segmentEntry
    dsimp only
    rw [dite_eq_left (hpos.symm ▸ hiLen)]
    simpa only [hpos] using hiGet
  rw [he, g.group.row_address c'.1]
  unfold columnFactor remainder
  ac_rfl

end Obfuscation.Bilinear

end
