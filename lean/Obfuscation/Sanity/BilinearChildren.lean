module

public import Obfuscation.Defs.Bilinear.Realisation

/-!
The fixtures check the arithmetic entries of subtraction and weighted children,
their cell maps, and the public expansions of the level lists.
-/

namespace Obfuscation.Bilinear


private abbrev fullRowShape (M : ℕ) : Shape M where
  historyCount := 1
  rows _ := Finset.univ
  buckets _ := 1
  disjointRows _ _ h := (h (Subsingleton.elim _ _)).elim

private abbrev uniformAddress {M : ℕ} : Fin M → Fin 1 := fun _ => 0

private theorem classFull {M : ℕ} (h : (fullRowShape M).History) (a : Fin 1) :
    rowClass (fullRowShape M) uniformAddress h a = Finset.univ := by
  have ha : a = 0 := Subsingleton.elim _ _
  simp [rowClass, uniformAddress, ha]

private theorem rankFull {M : ℕ} (h : (fullRowShape M).History) (i : (fullRowShape M).Row h) :
    (rowRank (fullRowShape M) uniformAddress h i).val = i.val.val := by
  rw [rowRank, Finset.orderIsoOfFin_symm_apply]
  change ((rowClass (fullRowShape M) uniformAddress h (uniformAddress i.val)).sort).idxOf i.val = _
  rw [classFull, Fin.sort_univ, List.idxOf_finRange]

private theorem splitFull {M B : ℕ} (hB : 0 < B) (h : (fullRowShape M).History × Fin B) :
    splitRows (fullRowShape M) uniformAddress B h =
      Finset.univ.filter fun i => i.val / B < M / B ∧ i.val % B = h.2.val := by
  have hg (i : (fullRowShape M).Row h.1) :
      ((rowGroupAt (fullRowShape M) uniformAddress B h.1 i).map Prod.snd = some h.2) ↔
        i.val.val / B < M / B ∧ i.val.val % B = h.2.val := by
    unfold rowGroupAt
    rw [dite_eq_left hB]
    dsimp only
    simp only [rankFull, classFull, Finset.card_univ, Fintype.card_fin]
    by_cases hi : i.val.val / B < M / B <;> simp [hi, Fin.ext_iff]
  ext j
  simp only [splitRows, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Finset.mem_univ, hg]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨⟨j, Finset.mem_univ _⟩, hj, rfl⟩

private def firstStep : Step 2 := 0

private def addresses : Addresses 2 2 1 := fun _ => uniformAddress

private def parent : State 2 1 firstStep.round 2 where
  shape := fullRowShape 2
  width_pos := by decide
  multiplier _ i := 2 + i.val.val
  table q _ y _ := if q.val.val = 0 then (if y.val = 0 then 2 else 3)
    else (if y.val = 0 then 5 else 7)

private def diagonalPartition : Partition 2 where
  exceptional := {(0, 1), (1, 0)}
  matchingOrder := [{(0, 0), (1, 1)}]

private abbrev rawCross : Shape 2 :=
  crossRawShape parent.shape (addresses firstStep.round) diagonalPartition 2

private def crossBuckets : Fin 2 → rawCross.Bucket :=
  fun x => if x.val = 0 then
    ⟨⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩
  else
    ⟨⟨1, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩

private def sourceColumn (x y : Fin 2) : Fin 2 :=
  (crossTableRecipe parent.shape (addresses firstStep.round) diagonalPartition 2
    (crossBuckets x) y).2

/-- The subtrahend at place one reads the other cell's column 1, although
the recipient is in column 0. The other direction reads column 0. -/
example : sourceColumn 1 0 = 1 ∧ sourceColumn 0 0 = 0 := by
  decide +kernel

/-- There is one cross-list segment at each place and the second output
slot repeats the first column. Padding does not become a cross term. -/
example : rawCross.bucketCount = 2 ∧ sourceColumn 1 1 = 1 ∧ sourceColumn 0 1 = 0 ∧
    (diagonalPartition.crossList (1, 0)).length = 1 := by
  decide +kernel

private def diagonalChild : State 2 1 firstStep.next 2 :=
  crossChildUsing firstStep addresses parent diagonalPartition (by decide)



private theorem rawCrossRows (h : rawCross.History) :
    rawCross.rows h = ({⟨h.val, h.isLt⟩} : Finset (Fin 2)) := by
  have hh : ∀ h : Fin 2,
      splitRows (fullRowShape 2) uniformAddress 2 (finProdFinEquiv.symm h) = {h} := by
    simp only [splitFull (by decide : 0 < (2 : ℕ))]
    decide +kernel
  exact hh h

private theorem rawCrossBuckets (h : rawCross.History) :
    rawCross.buckets h = 1 := by
  have hh : ∀ h : Fin 2, (fullRowShape 2).buckets ((@finProdFinEquiv 1 2).symm h).1 *
      crossBucketsPerOriginal diagonalPartition 2 ((@finProdFinEquiv 1 2).symm h).2 = 1 := by
    decide +kernel
  exact hh h

private theorem crossLive : rawCross.liveHistories = Finset.univ := by
  ext h
  simp only [Shape.liveHistories, Finset.mem_filter, Finset.mem_univ, rawCrossRows,
    rawCrossBuckets, Finset.card_singleton, Nat.zero_lt_one, and_true]


private theorem orderIndexOfAll {M : ℕ} (xs : Finset (Fin M)) (hx : xs = Finset.univ)
    (i : Fin xs.card) : (xs.orderEmbOfFin rfl i).val = i.val := by
  subst xs
  rw [Finset.orderEmbOfFin_apply]
  have hi : i.val < ((Finset.univ : Finset (Fin M)).sort).length := by
    rw [Finset.length_sort]
    exact i.isLt
  change (((Finset.univ : Finset (Fin M)).sort)[i.val]'hi).val = i.val
  rw [List.getElem_of_eq (Fin.sort_univ M), List.getElem_finRange]
  rfl

private theorem liveIndexOfAll {M : ℕ} (sh : Shape M) (hlive : sh.liveHistories = Finset.univ)
    (h : Fin sh.liveHistories.card) : (sh.liveHistory h).val = h.val :=
  orderIndexOfAll sh.liveHistories hlive h

private theorem rowFull {M B : ℕ} {h : (fullRowShape M).History}
    (g : RowGroup (fullRowShape M) uniformAddress B h) (x : Fin B) :
    (g.row x).val.val = g.2.val * B + x.val := by
  change (g.classRow x).val.val = _
  have hr := orderIndexOfAll (rowClass (fullRowShape M) uniformAddress h g.address) (classFull h g.address) (g.rank x)
  exact hr

private def secondHistory : rawCross.reduce.History :=
  ⟨1, by change 1 < rawCross.liveHistories.card; rw [crossLive]; decide⟩

private def diagonalCell : diagonalChild.Cell :=
  ⟨⟨secondHistory, ⟨0, by
      change 0 < rawCross.buckets (rawCross.liveHistory secondHistory)
      rw [rawCrossBuckets]
      decide⟩⟩, ⟨1, by
    change (1 : Fin 2) ∈ rawCross.rows (rawCross.liveHistory secondHistory)
    rw [rawCrossRows]
    exact Finset.mem_singleton.mpr (Fin.ext (liveIndexOfAll rawCross crossLive secondHistory).symm)⟩, 0⟩


private theorem liftDiagonalBucket :
    rawCross.liftBucket diagonalCell.bucket = crossBuckets 1 := by
  have hfirst : (rawCross.liftBucket diagonalCell.bucket).1 = (crossBuckets 1).1 :=
    Fin.ext (liveIndexOfAll rawCross crossLive secondHistory)
  exact Sigma.ext hfirst ((Fin.heq_ext_iff (congrArg rawCross.buckets hfirst)).mpr rfl)

example : diagonalChild.value addresses diagonalCell = 42 := by
  have hv : diagonalChild.multiplier diagonalCell.bucket diagonalCell.row = 6 := by
    change 3 * parent.table ⟨firstStep.round, le_rfl⟩
      ⟨(crossRawBucket (rawCross.liftBucket diagonalCell.bucket)).1.1,
        (crossRawBucket (rawCross.liftBucket diagonalCell.bucket)).2.1⟩
      (crossRawBucket (rawCross.liftBucket diagonalCell.bucket)).2.2.1 0 = 6
    rw [liftDiagonalBucket]
    decide +kernel
  have htable (q : Remaining firstStep.next) (a : Fin 1) :
      diagonalChild.table q diagonalCell.bucket diagonalCell.column a = 7 := by
    change (if (firstStep.remaining q).val.val = 0 then
      (if (crossTableRecipe parent.shape (addresses firstStep.round) diagonalPartition 2
        (rawCross.liftBucket diagonalCell.bucket) 0).2.val = 0 then 2 else 3)
      else (if (crossTableRecipe parent.shape (addresses firstStep.round) diagonalPartition 2
        (rawCross.liftBucket diagonalCell.bucket) 0).2.val = 0 then 5 else 7)) = 7
    have hq : q.val.val = 1 := by
      have hp := q.property
      change 1 ≤ q.val.val at hp
      omega
    rw [liftDiagonalBucket]
    have hy : (crossTableRecipe parent.shape (addresses firstStep.round) diagonalPartition 2
        (crossBuckets 1) 0).2.val = 1 := by decide +kernel
    simp only [Step.remaining, hy, hq, Nat.one_ne_zero, ite_false]
  simp only [State.value, hv, htable, Finset.prod_const, Finset.card_univ]
  decide +kernel


private theorem cellMem {M w : ℕ} {sh : Shape M} (c : sh.Cell w) : c ∈ sh.cells w := by
  rcases c with ⟨⟨h, b⟩, i, y⟩
  refine List.mem_flatMap.mpr ⟨h, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_finRange _, ?_⟩
  have hi : i.val ∈ (sh.rows h).sort := (Finset.mem_sort _).mpr i.property
  refine List.mem_flatMap.mpr ⟨⟨i.val, hi⟩, List.mem_attach _ _, ?_⟩
  exact List.mem_map.mpr ⟨y, List.mem_finRange _, rfl⟩

private theorem findMappedOfUnique {α β : Type} (ls : List α) (p : α → Bool) (f : α → β)
    (w : α) (hw : w ∈ ls) (hp : p w = true)
    (unique : ∀ x, p x = true → f x = f w) :
    (ls.find? p).map f = some (f w) := by
  have hsome : (ls.find? p).isSome = true := List.isSome_find?.trans (List.any_eq_true.mpr ⟨w, hw, hp⟩)
  cases he : ls.find? p with
  | none => simp [he] at hsome
  | some x =>
    rw [Option.map_some, unique x (List.find?_some he)]

private def longCross : Partition 4 where
  exceptional := {(0, 0)}
  matchingOrder := [{(0, 1), (1, 0)}, {(0, 2), (2, 0)}, {(0, 3), (3, 0)}]

private abbrev longRaw : Shape 8 := crossRawShape (fullRowShape 8) uniformAddress longCross 2

private def longGrid : Grid (fullRowShape 8) uniformAddress 4 :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩⟩


private theorem eightRows (h : Fin 4) :
    splitRows (fullRowShape 8) uniformAddress 4 (finProdFinEquiv.symm h) =
      ({⟨h.val, Nat.lt_trans h.isLt (by decide)⟩,
        ⟨h.val + 4, Nat.add_lt_add_right h.isLt 4⟩} : Finset (Fin 8)) := by
  have hs : ∀ j : Fin 4, splitRows (fullRowShape 8) uniformAddress 4 (finProdFinEquiv.symm j) =
      ({⟨j.val, Nat.lt_trans j.isLt (by decide)⟩,
        ⟨j.val + 4, Nat.add_lt_add_right j.isLt 4⟩} : Finset (Fin 8)) := by
    simp only [splitFull (by decide : 0 < (4 : ℕ))]
    decide +kernel
  exact hs h

private theorem longRows (h : longRaw.History) :
    longRaw.rows h =
      ({⟨h.val, Nat.lt_trans (show h.val < 4 from h.isLt) (by decide)⟩,
        ⟨h.val + 4, Nat.add_lt_add_right (show h.val < 4 from h.isLt) 4⟩} : Finset (Fin 8)) :=
  eightRows h

private theorem longBuckets (h : longRaw.History) :
    longRaw.buckets h = if h.val = 0 then 2 else 0 := by
  have hb : ∀ j : Fin 4, crossBucketsPerOriginal longCross 2 ((@finProdFinEquiv 1 4).symm j).2 =
      if j.val = 0 then 2 else 0 := by decide +kernel
  change 1 * crossBucketsPerOriginal longCross 2 ((@finProdFinEquiv 1 4).symm h).2 = _
  rw [one_mul]
  exact hb h

private theorem longLive : longRaw.liveHistories = {⟨0, by decide⟩} := by
  ext h
  simp only [Shape.liveHistories, Finset.mem_filter, Finset.mem_univ, true_and, longRows,
    longBuckets]
  have hr : 0 < (longRaw.rows h).card := by
    apply Finset.card_pos.mpr
    exact ⟨⟨h.val, Nat.lt_trans (show h.val < 4 from h.isLt) (by decide)⟩, (longRows h).symm ▸ Finset.mem_insert_self ..⟩
  rw [longRows] at hr
  refine (and_iff_right hr).trans ?_
  have hmem : h ∈ ({⟨0, by decide⟩} : Finset (Fin 4)) ↔ h.val = 0 :=
    Finset.mem_singleton.trans Fin.ext_iff
  exact (by by_cases hz : h.val = 0 <;> simp [hz] :
    0 < (if h.val = 0 then 2 else 0) ↔ h.val = 0).trans hmem.symm

private theorem longLiveIndex (h : Fin longRaw.liveHistories.card) :
    longRaw.liveHistory h = ⟨0, by decide⟩ := by
  have hi : longRaw.liveHistory h ∈ longRaw.liveHistories := Finset.orderEmbOfFin_mem ..
  exact Finset.mem_singleton.mp ((congrArg (longRaw.liveHistory h ∈ ·) longLive).mp hi)

private theorem longHistoryZero (h : longRaw.reduce.History) : h.val = 0 := by
  have hh := h.isLt
  change h.val < longRaw.liveHistories.card at hh
  rw [longLive] at hh
  simp only [Finset.card_singleton] at hh
  omega

private def rawLongBucket (z : Fin 2) : longRaw.Bucket :=
  ⟨⟨0, by decide⟩, ⟨z.val, by simpa [longBuckets] using z.isLt⟩⟩

private theorem longReducedBuckets (h : longRaw.reduce.History) :
    longRaw.reduce.buckets h = 2 := by
  let h' : Fin longRaw.liveHistories.card := h
  change longRaw.buckets (longRaw.liveHistory h') = 2
  calc
    _ = longRaw.buckets ⟨0, by decide⟩ := congrArg longRaw.buckets (longLiveIndex h')
    _ = 2 := by simp [longBuckets]

private def longCell (z y : Fin 2) : longRaw.reduce.Cell 2 :=
  let h : longRaw.reduce.History := ⟨0, by
    change 0 < longRaw.liveHistories.card
    rw [longLive]
    decide⟩
  ⟨⟨h, ⟨z.val, by
    have hh := longReducedBuckets h
    exact hh.symm ▸ z.isLt⟩⟩, ⟨4, by
    change (4 : Fin 8) ∈ longRaw.rows (longRaw.liveHistory h)
    have hrow := longRows (longRaw.liveHistory h)
    have hh := congrArg Fin.val (longLiveIndex h)
    simp only [hrow, hh]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext rfl))⟩, y⟩

private theorem longDescriptor (b : longRaw.reduce.Bucket) :
    let d := crossRawBucket (longRaw.liftBucket b)
    d.1 = (longGrid.bucket.1, 0) ∧ d.2.1.val = longGrid.bucket.2.val ∧
      d.2.2.1 = 0 ∧ d.2.2.2.val = b.2.val := by
  have hh : (longRaw.liftBucket b).1 = (⟨0, by decide⟩ : longRaw.History) := longLiveIndex _
  have hb : b.2.val < 2 := by
    have h := longReducedBuckets b.1
    exact h ▸ b.2.isLt
  let z : Fin 2 := ⟨b.2.val, hb⟩
  have hz : longRaw.liftBucket b = rawLongBucket z :=
    Sigma.ext hh ((Fin.heq_ext_iff (congrArg longRaw.buckets hh)).mpr rfl)
  dsimp only
  rw [hz]
  change (crossRawBucket (rawLongBucket z)).1 = _ ∧ _
  have hfinite : ∀ z : Fin 2,
      let d := crossRawBucket (rawLongBucket z)
      d.1 = (longGrid.bucket.1, 0) ∧ d.2.1.val = longGrid.bucket.2.val ∧
        d.2.2.1 = 0 ∧ d.2.2.2.val = z.val := by decide +kernel
  exact hfinite z

private theorem longReadout (x : Fin 4) (segment offset : Fin 2)
    (hpos : (longCross.crossList (0, 0)).idxOf? x = some (2 * segment.val + offset.val)) :
    (crossCellUsing (fullRowShape 8) uniformAddress longCross 2 longGrid (x, 0) (0, x)).map Shape.Cell.code =
      some [0, segment.val, 4, offset.val] := by
  unfold crossCellUsing
  dsimp only
  rw [hpos]
  change ((longRaw.reduce.cells 2).find? _).map Shape.Cell.code = _
  have hr : (longGrid.group.row (0 : Fin 4)).val = 4 := Fin.ext (rowFull _ _)
  have hseg : (2 * segment.val + offset.val) / 2 = segment.val := by omega
  have hoff : (2 * segment.val + offset.val) % 2 = offset.val := by omega
  have hp (t : longRaw.reduce.Cell 2) :
      (let d := crossRawBucket (longRaw.liftBucket t.bucket)
       d.1 == (longGrid.bucket.1, 0) && d.2.1.val == longGrid.bucket.2.val &&
       d.2.2.1 == 0 && d.2.2.2.val == (2 * segment.val + offset.val) / 2 &&
       t.column.val == (2 * segment.val + offset.val) % 2 &&
       t.row.val == (longGrid.group.row (0 : Fin 4)).val) =
        true ↔ t.bucket.2.val = segment.val ∧ t.column.val = offset.val ∧ t.row.val = 4 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := longDescriptor t.bucket
    simp only [h₁, h₂, h₃, h₄, beq_self_eq_true, Bool.true_and, hseg, hoff, hr,
      Bool.and_eq_true, beq_iff_eq, and_assoc]
  let w := longCell segment offset
  have hw : w.code = [0, segment.val, 4, offset.val] := rfl
  rw [← hw]
  apply findMappedOfUnique _ _ _ w (cellMem w)
  · exact (hp w).2 ⟨rfl, rfl, rfl⟩
  · intro t ht
    obtain ⟨hseg, hoff, hrow⟩ := (hp t).1 ht
    simp only [Shape.Cell.code, longHistoryZero, hseg, hoff, hrow]
    exact hw.symm

-- These cross terms start at positions 1 and 2 of the same list.
example :
    (crossCellUsing (fullRowShape 8) uniformAddress longCross 2 longGrid (2, 0) (0, 2)).map Shape.Cell.code =
      some [0, 0, 4, 1] ∧
    (crossCellUsing (fullRowShape 8) uniformAddress longCross 2 longGrid (3, 0) (0, 3)).map Shape.Cell.code =
      some [0, 1, 4, 0] :=
  ⟨longReadout 2 0 1 (by decide), longReadout 3 1 0 (by decide)⟩


private abbrev weightedRaw : Shape 8 :=
  weightedRawShape (fullRowShape 8) uniformAddress 4 2

private theorem weightedRawRows (h : weightedRaw.History) :
    weightedRaw.rows h =
      ({⟨h.val, Nat.lt_trans (show h.val < 4 from h.isLt) (by decide)⟩,
        ⟨h.val + 4, Nat.add_lt_add_right (show h.val < 4 from h.isLt) 4⟩} : Finset (Fin 8)) :=
  eightRows h

private theorem weightedLive : weightedRaw.liveHistories = Finset.univ := by
  ext h
  have hr : 0 < (weightedRaw.rows h).card :=
    Finset.card_pos.mpr ⟨⟨h.val, Nat.lt_trans (show h.val < 4 from h.isLt) (by decide)⟩,
      (weightedRawRows h).symm ▸ Finset.mem_insert_self ..⟩
  have hb : 0 < weightedRaw.buckets h := by change 0 < 2; decide
  simp only [Shape.liveHistories, Finset.mem_filter, Finset.mem_univ, hr, hb, and_self]

private theorem weightedLiveIndex (h : weightedRaw.reduce.History) :
    (weightedRaw.liveHistory h).val = h.val :=
  liveIndexOfAll weightedRaw weightedLive h

private def chosenHistory : weightedRaw.reduce.History :=
  ⟨1, by change 1 < weightedRaw.liveHistories.card; rw [weightedLive]; decide⟩

private def weightedFixtureCell (g : Fin 2) : weightedRaw.reduce.Cell 2 :=
  ⟨⟨chosenHistory, ⟨1, by change 1 < 2; decide⟩⟩,
    ⟨⟨4 * g.val + 1, by have := g.isLt; omega⟩, by
      change (⟨4 * g.val + 1, _⟩ : Fin 8) ∈
        weightedRaw.rows (weightedRaw.liveHistory chosenHistory)
      have hr := weightedRawRows (weightedRaw.liveHistory chosenHistory)
      have hidx : (weightedRaw.liveHistory chosenHistory).val = 1 := weightedLiveIndex _
      simp only [hr, hidx, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have := g.isLt
      omega⟩, 1⟩

private def weightedGrid (g : Fin 2) : Grid (fullRowShape 8) uniformAddress 4 :=
  ⟨longGrid.bucket, ⟨0, ⟨g.val, g.isLt⟩⟩⟩

private theorem weightedLift (b : weightedRaw.reduce.Bucket) :
    weightedRaw.liftBucket b =
      ⟨⟨b.1.val, by
        have hp : (weightedRaw.liveHistory b.1).val < 4 := (weightedRaw.liveHistory b.1).isLt
        exact weightedLiveIndex b.1 ▸ hp⟩, ⟨b.2.val, b.2.isLt⟩⟩ := by
  have hh : (weightedRaw.liftBucket b).1.val = b.1.val := weightedLiveIndex _
  apply Sigma.ext (Fin.ext hh)
  exact (Fin.heq_ext_iff (congrArg weightedRaw.buckets (Fin.ext hh))).mpr rfl

private theorem weightedDescriptor (b : weightedRaw.reduce.Bucket) :
    let d := weightedRawBucket (weightedRaw.liftBucket b)
    d.1.1.val = 0 ∧ d.1.2.val = b.1.val ∧ d.2.1.val = 0 ∧ d.2.2.val = b.2.val := by
  have hfinite : ∀ (p : Fin 4) (z : Fin 2),
      let d := weightedRawBucket (⟨⟨p.val, p.isLt⟩, ⟨z.val, z.isLt⟩⟩ : weightedRaw.Bucket)
      d.1.1.val = 0 ∧ d.1.2.val = p.val ∧ d.2.1.val = 0 ∧ d.2.2.val = z.val := by
    decide +kernel
  dsimp only
  rw [weightedLift]
  exact hfinite ⟨b.1.val, by
    have hp : (weightedRaw.liveHistory b.1).val < 4 := (weightedRaw.liveHistory b.1).isLt
    exact weightedLiveIndex b.1 ▸ hp⟩ ⟨b.2.val, b.2.isLt⟩

-- Column 3 goes to chunk 1 and offset 1. The selected row depends on the group.
example (g : Fin 2) :
    (weightedCellUsing (B' := 2) (fullRowShape 8) uniformAddress (by decide) (weightedGrid g) (1, 3)).map
      Shape.Cell.code = some [1, 1, 4 * g.val + 1, 1] := by
  unfold weightedCellUsing
  dsimp only
  have hs : (weightedColumn 4 2 (by decide)).symm 3 = (1, 1) := by decide
  have hr : ((weightedGrid g).group.row (1 : Fin 4)).val.val = 4 * g.val + 1 := by
    rw [rowFull]
    change g.val * 4 + 1 = _
    omega
  rw [hs]
  let w := weightedFixtureCell g
  have hw : w.code = [1, 1, 4 * g.val + 1, 1] := rfl
  rw [← hw]
  have hpred (t : weightedRaw.reduce.Cell 2) :
      (let d := weightedRawBucket (weightedRaw.liftBucket t.bucket)
       d.1 == ((weightedGrid g).bucket.1, 1) && d.2.1.val == (weightedGrid g).bucket.2.val &&
         d.2.2 == (1 : Fin 2) && t.column == 1 && t.row.val == ((weightedGrid g).group.row 1).val) =
        true ↔ t.bucket.1.val = 1 ∧ t.bucket.2.val = 1 ∧ t.column.val = 1 ∧
          t.row.val.val = 4 * g.val + 1 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := weightedDescriptor t.bucket
    let d := weightedRawBucket (weightedRaw.liftBucket t.bucket)
    have hp : d.1 = ((weightedGrid g).bucket.1, 1) ↔ t.bucket.1.val = 1 := by
      change (d.1.1, d.1.2) = (⟨0, by decide⟩, 1) ↔ _
      simp only [Prod.mk.injEq, Fin.ext_iff]
      change (weightedRawBucket (weightedRaw.liftBucket t.bucket)).1.1.val = 0 ∧
        (weightedRawBucket (weightedRaw.liftBucket t.bucket)).1.2.val = 1 ↔ _
      rw [h₁, h₂]
      exact and_iff_right rfl
    have hb : (weightedGrid g).bucket.2.val = 0 := rfl
    simp only [d, Bool.and_eq_true, beq_iff_eq, hp, hb, h₃, Fin.ext_iff, h₄, hr, and_assoc,
      true_and]
    rfl
  apply findMappedOfUnique _ _ _ w (cellMem w)
  · exact (hpred w).2 ⟨rfl, rfl, rfl, rfl⟩
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hpred t).1 ht
    simp only [Shape.Cell.code, h₁, h₂, h₃, h₄]
    exact hw.symm

private abbrev firstOfThree : Step 3 := 0

private abbrev weightedAddresses : Addresses 3 8 1 := fun _ => uniformAddress

private def weightedParent : State 8 1 firstOfThree.round 4 where
  shape := fullRowShape 8
  width_pos := by decide
  multiplier _ i := 1 + i.val.val
  table q _ y _ := if q.val.val = 1 then 5 + y.val else 11 + y.val

private def weightedPartition : Partition 4 where
  exceptional := ∅
  matchingOrder := [{(0, 0), (1, 3), (2, 1), (3, 2)}]

private def groupWeights : Weights (fullRowShape 8) uniformAddress weightedPartition 2 :=
  ⟨fun g => if g.group.2.val = 0 then 1 else 2, fun _ => 2⟩

private theorem gridWeightByRow (b : (fullRowShape 8).Bucket) (i : (fullRowShape 8).Row b.1) :
    (rowGroupAt (fullRowShape 8) uniformAddress 4 b.1 i).elim 0
      (fun p => (groupWeights.grid ⟨b, p.1⟩).val) =
        if i.val.val < 4 then 1 else 2 := by
  unfold rowGroupAt
  rw [dite_eq_left (by decide)]
  dsimp only
  simp only [rankFull, classFull, Finset.card_univ, Fintype.card_fin]
  have hi : i.val.val / 4 < 8 / 4 := by have := i.val.isLt; omega
  rw [dite_eq_left hi]
  have hh : i.val.val / 4 = 0 ↔ i.val.val < 4 := by omega
  by_cases hb : i.val.val < 4 <;> simp [groupWeights, Grid.group, hh, hb]

private def weightedEntries (grid bit : Fin 2) : ℤ × ℤ × ℤ :=
  let C := weightedChildUsing (B' := 2) firstOfThree weightedAddresses weightedParent
    weightedPartition (by decide) (by decide) groupWeights 0 bit
  let c : C.Cell := weightedFixtureCell grid
  (C.multiplier c.bucket c.row, C.table ⟨1, by decide⟩ c.bucket c.column 0,
    C.table ⟨2, by decide⟩ c.bucket c.column 0)


private theorem weightedMultiplier (g bit : Fin 2) :
    (weightedEntries g bit).1 =
      (1 + (4 * g.val + 1 : ℕ) : ℤ) * intBit (if 4 * g.val + 1 < 4 then 1 else 2) 0 := by
  let c := weightedFixtureCell g
  let source := weightedRawBucket (weightedRaw.liftBucket c.bucket)
  let b : (fullRowShape 8).Bucket := ⟨source.1.1, source.2.1⟩
  let i : (fullRowShape 8).Row b.1 := originalRow c.row
  change (1 + i.val.val : ℤ) * intBit ((rowGroupAt (fullRowShape 8) uniformAddress 4 b.1 i).elim 0
    (fun p => (groupWeights.grid ⟨b, p.1⟩).val)) 0 = _
  rw [gridWeightByRow]
  rfl

private theorem weightedFixtureLift (g : Fin 2) :
    (weightedRawShape weightedParent.shape (weightedAddresses firstOfThree.round) 4 2).liftBucket
      (weightedFixtureCell g).bucket = (⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ : weightedRaw.Bucket) :=
  weightedLift _

private theorem weightedTables (g bit : Fin 2) :
    (weightedEntries g bit).2 = (8 * intBit 2 bit, 14) := by
  have he : (weightedFixtureCell g).column = 1 := rfl
  simp only [weightedEntries, weightedChildUsing, State.reduce, weightedFixtureLift, he]
  have hcurrent : (1 : Fin 3) = firstOfThree.next := by decide
  have hlater : (2 : Fin 3) ≠ firstOfThree.next := by decide
  simp only [hcurrent, hlater, ite_true, ite_false]
  simp only [weightedParent, Step.remaining]
  rfl

-- The low grid bit differs between the two groups. Only round 1's table uses the matching bit.
example : weightedEntries 0 0 = (2, 0, 14) ∧
    weightedEntries 1 0 = (0, 0, 14) ∧ weightedEntries 0 1 = (2, 8, 14) := by
  refine ⟨Prod.ext ?_ (weightedTables 0 0), Prod.ext ?_ (weightedTables 1 0),
    Prod.ext ?_ (weightedTables 0 1)⟩ <;> rw [weightedMultiplier] <;> decide

/-- Reading the first cell of chunk 1 crosses the original column boundary. -/
example : (weightedColumn 4 2 (by decide)).symm 2 = (1, 0) := by
  decide +kernel

private def oneAddress : Addresses 2 1 1 := fun _ _ => 0

private def unitParent : State 1 1 firstStep.round 1 :=
  State.root (by decide) (by decide) fun _ _ _ => 1

private def oneGrid : Grid unitParent.shape (oneAddress firstStep.round) 1 :=
  ⟨⟨⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩, ⟨0, ⟨0, by decide +kernel⟩⟩⟩

private def oneWeights : Weights unitParent.shape (oneAddress firstStep.round)
    (partition 1 1) 2 :=
  ⟨fun _ => 3, fun _ => 2⟩

private def weightedAt (j₁ j₂ : Fin 2) : ℤ :=
  intBit (oneWeights.grid oneGrid).val j₁ * intBit (oneWeights.cellWeight (0, 0)) j₂

/-- Matching weight 2 has its low bit clear and high bit set. The grid
weight 3 contributes at both bit positions. -/
example : weightedAt 0 0 = 0 ∧ weightedAt 0 1 = 1 ∧ weightedAt 1 1 = 1 := by
  decide +kernel

private def diagonalWeights : Weights parent.shape (addresses firstStep.round)
    diagonalPartition 2 :=
  ⟨fun _ => 3, fun _ => 2⟩

/-- A grid's weight does not give a nonzero matching weight to an exception. -/
example : diagonalWeights.cellWeight (1, 0) = 0 ∧
    diagonalWeights.cellWeight (1, 1) = 2 := by
  decide +kernel

private def twoRows : Shape 4 where
  historyCount := 1
  rows := fun _ => {0, 1}
  buckets := fun _ => 1
  disjointRows := fun _ _ h => (h (Subsingleton.elim _ _)).elim

private def oneClass : Fin 4 → Fin 2 := fun _ => 0
private def distinctClasses : Fin 4 → Fin 2 := fun i => if i.val = 0 then 0 else 1

private def onlyHistory : twoRows.History := ⟨0, by decide +kernel⟩

/-- The raw buckets stay fixed even when splitting the addresses leaves
no class big enough to form a full row group. -/
example :
    (weightedRawShape twoRows oneClass 2 1).bucketCount = 4 ∧
    (weightedRawShape twoRows distinctClasses 2 1).bucketCount = 4 ∧
    (rowClass twoRows oneClass onlyHistory 0).card = 2 ∧
    (rowClass twoRows distinctClasses onlyHistory 0).card = 1 ∧
    (rowClass twoRows distinctClasses onlyHistory 1).card = 1 := by
  decide +kernel

private def terminalShape : Shape 1 :=
  (State.root (by decide : 0 < 1) (by decide : 0 < 1) (fun _ _ _ => 1 : Arrays 1 1 1)).shape

private def terminalLayout : RealisationLayout 1 1 :=
  { count := 1
    round := fun _ => 0
    width := fun _ => 1
    shape := fun _ => terminalShape
    subtraction := fun _ => none }

private def terminalSchedule : Schedule 1 :=
  { beta := fun _ => 1
    rho := fun _ => 0
    gamma := 1
    beta_nonneg := by intro; norm_num
    rho_nonneg := by intro; norm_num
    gamma_pos := by norm_num }

private def terminalIndex : Fin terminalLayout.count := ⟨0, by decide +kernel⟩

private def terminalCell :
    (terminalLayout.shape terminalIndex).Cell (terminalLayout.width terminalIndex) :=
  ⟨⟨⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩, ⟨0, by decide +kernel⟩,
    ⟨0, by decide +kernel⟩⟩

/-- The terminal form uses the table address on the first side and the
multiplier on the second side. The first-side constant has a different key. -/
example :
    (terminalLayout.localExpansion terminalSchedule (fun _ _ => 0 : Addresses 1 1 1)
      terminalIndex terminalCell).map (fun e => (e.first, e.second, e.subtractions.length)) =
      some ([0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0], 0) := by
  decide +kernel

private abbrev matchingShape : Shape 4 := fullRowShape 4

private abbrev matchingAddresses : Addresses 2 4 1 := fun _ => uniformAddress

private abbrev matchingLayout : RealisationLayout 2 4 where
  count := 2
  round i := i
  width i := if i.val = 0 then 4 else 2
  shape i := if i.val = 0 then matchingShape
    else (crossRawShape matchingShape (matchingAddresses firstStep.round) (partition 4 2) 2).reduce
  subtraction i := if i.val = 0 then some 1 else none

private noncomputable def matchingSchedule : Schedule 2 where
  beta ν := if ν.val = 0 then 1 else 1 / 2
  rho _ := 1 / 2
  gamma := 1
  beta_nonneg _ := by split <;> norm_num
  rho_nonneg _ := by norm_num
  gamma_pos := by norm_num

private abbrev matchingIndex : Fin matchingLayout.count := ⟨0, by decide⟩

private def matchingCell : matchingShape.Cell 4 :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩

private def matchingGrid : Grid matchingShape uniformAddress 4 :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩⟩

private def matchingSet : ↥(partition 4 2).matchings :=
  ⟨{(0, 1), (1, 0)}, by decide +kernel⟩

private theorem matchingGridAt :
    gridAt matchingShape uniformAddress matchingCell = some (matchingGrid, (0, 1)) := by
  unfold gridAt rowGroupAt
  rw [dite_eq_left (by decide : 0 < (4 : ℕ))]
  dsimp only
  simp only [rankFull]
  rfl

private abbrev matchingRaw : Shape 4 := crossRawShape matchingShape uniformAddress (partition 4 2) 2

private theorem matchingRawRows (h : matchingRaw.History) : matchingRaw.rows h = {h} := by
  have hh : ∀ h : Fin 4, splitRows matchingShape uniformAddress 4 (finProdFinEquiv.symm h) = {h} := by
    simp only [splitFull (by decide : 0 < (4 : ℕ))]
    decide +kernel
  exact hh h

private theorem matchingRawBuckets (h : matchingRaw.History) : matchingRaw.buckets h = 1 := by
  have hh : ∀ h : Fin 4, crossBucketsPerOriginal (partition 4 2) 2
      ((@finProdFinEquiv 1 4).symm h).2 = 1 := by decide +kernel
  change 1 * crossBucketsPerOriginal (partition 4 2) 2 ((@finProdFinEquiv 1 4).symm h).2 = _
  rw [one_mul]
  exact hh h

private theorem matchingLive : matchingRaw.liveHistories = Finset.univ := by
  ext h
  simp [Shape.liveHistories, matchingRawRows, matchingRawBuckets]
  exact ⟨h, Finset.mem_singleton_self _⟩

private def matchingBucket (h : matchingRaw.History) : matchingRaw.Bucket :=
  ⟨h, ⟨0, by rw [matchingRawBuckets]; decide⟩⟩

private theorem matchingDescriptor (b : matchingRaw.reduce.Bucket) :
    let d := crossRawBucket (matchingRaw.liftBucket b)
    d.1.1 = matchingGrid.bucket.1 ∧ d.1.2.val = b.1.val ∧
      d.2.1.val = matchingGrid.bucket.2.val ∧ d.2.2.1.val = b.1.val ∧ d.2.2.2.val = 0 := by
  have hi := liveIndexOfAll matchingRaw matchingLive b.1
  have hb : b.2.val = 0 := by
    have hb := b.2.isLt
    change (b.2.val : ℕ) < matchingRaw.buckets (matchingRaw.liveHistory b.1) at hb
    rw [matchingRawBuckets] at hb
    omega
  have hlift : matchingRaw.liftBucket b = matchingBucket (matchingRaw.liveHistory b.1) :=
    Sigma.ext rfl (heq_of_eq (Fin.ext hb))
  dsimp only
  rw [hlift]
  have hd : ∀ h : matchingRaw.History,
      let d := crossRawBucket (matchingBucket h)
      d.1.1 = matchingGrid.bucket.1 ∧ d.1.2.val = h.val ∧
        d.2.1.val = matchingGrid.bucket.2.val ∧ d.2.2.1.val = h.val ∧ d.2.2.2.val = 0 := by
    decide +kernel
  simpa only [hi] using hd (matchingRaw.liveHistory b.1)

private def matchingTarget : matchingRaw.reduce.Cell 2 :=
  let h : matchingRaw.reduce.History := ⟨1, by
    change 1 < matchingRaw.liveHistories.card
    rw [matchingLive]
    decide⟩
  ⟨⟨h, ⟨0, by
    change 0 < matchingRaw.buckets (matchingRaw.liveHistory h)
    rw [matchingRawBuckets]
    decide⟩⟩, ⟨1, by
      change (1 : Fin 4) ∈ matchingRaw.rows (matchingRaw.liveHistory h)
      rw [matchingRawRows]
      exact Finset.mem_singleton.mpr (Fin.ext (liveIndexOfAll matchingRaw matchingLive h).symm)⟩, 0⟩

private theorem matchingCrossTarget :
    (crossCellUsing matchingShape uniformAddress (partition 4 2) 2 matchingGrid (0, 1) (1, 0)).map
      Shape.Cell.code = some [1, 0, 1, 0] := by
  unfold crossCellUsing
  dsimp only
  have hp : ((partition 4 2).crossList (1, 1)).idxOf? 0 = some 0 := by decide +kernel
  rw [hp]
  change ((matchingRaw.reduce.cells 2).find? _).map Shape.Cell.code = _
  have hr : (matchingGrid.group.row (1 : Fin 4)).val = 1 := Fin.ext (rowFull _ _)
  have htest (t : matchingRaw.reduce.Cell 2) :
      (let d := crossRawBucket (matchingRaw.liftBucket t.bucket)
       d.1 == (matchingGrid.bucket.1, 1) && d.2.1.val == matchingGrid.bucket.2.val &&
       d.2.2.1 == 1 && d.2.2.2.val == 0 / 2 &&
       t.column.val == 0 % 2 &&
       t.row.val == (matchingGrid.group.row (1 : Fin 4)).val) =
        true ↔ t.bucket.1.val = 1 ∧ t.column.val = 0 ∧ t.row.val = 1 := by
    obtain ⟨h₁, h₂, _, h₄, h₅⟩ := matchingDescriptor t.bucket
    have hpair : (crossRawBucket (matchingRaw.liftBucket t.bucket)).1 =
        (matchingGrid.bucket.1, 1) ↔ t.bucket.1.val = 1 := by
      rw [Prod.ext_iff]
      simp [h₁, Fin.ext_iff, h₂]
    have hcol : (crossRawBucket (matchingRaw.liftBucket t.bucket)).2.2.1 = 1 ↔
        t.bucket.1.val = 1 := by
      rw [Fin.ext_iff, h₄]
      rfl
    simp [Bool.and_eq_true, beq_iff_eq, hpair, hcol, h₅, hr, and_assoc]
  have hc : matchingTarget.code = [1, 0, 1, 0] := rfl
  rw [← hc]
  apply findMappedOfUnique _ _ _ matchingTarget (cellMem matchingTarget)
  · exact (htest matchingTarget).2 ⟨rfl, rfl, rfl⟩
  · intro t ht
    obtain ⟨hh, hy, hi⟩ := (htest t).1 ht
    have hb : t.bucket.2.val = 0 := by
      have ht := t.bucket.2.isLt
      change t.bucket.2.val < matchingRaw.buckets (matchingRaw.liveHistory t.bucket.1) at ht
      rw [matchingRawBuckets] at ht
      omega
    simp only [Shape.Cell.code, hh, hb, hy, hi]
    exact hc.symm

private theorem findOwnCellCode {M w : ℕ} {sh : Shape M} (c : sh.Cell w) :
    ((sh.cells w).find? (fun t => t.code == c.code)).map Shape.Cell.code = some c.code :=
  findMappedOfUnique _ _ _ c (cellMem c) (beq_self_eq_true _) (fun _ => beq_iff_eq.mp)

-- The first cell of {(0,1),(1,0)} pairs its current table with the private-sum key
-- and names one cross term at row 1, column 0 of the subtraction member.
example :
    (matchingLayout.localExpansion matchingSchedule matchingAddresses matchingIndex matchingCell).map
      (fun e => (e.first, e.second, e.subtractions.map fun u => (u.1.val, u.2.code))) =
      some ([0, 1, 0, 0, 1, 0], [0, 2, 0, 0, 0, 0, 0, 1, 1, 0], [(1, [1, 0, 1, 0])]) := by
  have hlog : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hr (ν : Step 2) : matchingSchedule.r 4 ν = 2 := by
    norm_num [Schedule.r, matchingSchedule, hlog]
  have hB (ν : Step 2) : matchingSchedule.B 4 ν.next = 2 := by
    norm_num [Schedule.B, matchingSchedule, Step.next, hlog]
  have hnt : (matchingLayout.round matchingIndex).val + 1 < 2 := by decide
  unfold RealisationLayout.localExpansion
  rw [dite_eq_left hnt]
  dsimp only
  generalize hcap : matchingSchedule.r 4 (RealisationLayout.asStep
    (matchingLayout.round matchingIndex) hnt) = cap
  generalize hwidth : matchingSchedule.B 4 (RealisationLayout.asStep
    (matchingLayout.round matchingIndex) hnt).next = width
  rw [hr] at hcap
  rw [hB] at hwidth
  subst cap
  subst width
  have hd : isDirectCell matchingShape uniformAddress (partition 4 2) matchingCell = false := by
    rw [isDirectCell, matchingGridAt]
    decide +kernel
  have hm : matchingAtCell matchingShape uniformAddress (partition 4 2) matchingCell =
      some (matchingGrid, (0, 1), matchingSet) := by
    rw [matchingAtCell, matchingGridAt]
    rfl
  have hterms : (gridCellOrder 4).filter
      (fun q => !decide (q = (0, 1)) && decide (q ∈ matchingSet.val)) = [(1, 0)] := by
    decide +kernel
  simp [hd, hm, hterms]
  have hx := matchingCrossTarget
  cases hxOption : crossCellUsing matchingShape uniformAddress (partition 4 2) 2 matchingGrid
      (0, 1) (1, 0) with
  | none => simp [hxOption] at hx
  | some target =>
    have hcode : target.code = [1, 0, 1, 0] := by simpa [hxOption] using hx
    have hfind := findOwnCellCode target
    cases htarget : (matchingRaw.reduce.cells 2).find? (fun x => x.code == target.code) with
    | none => simp [htarget] at hfind
    | some child =>
      have hchild : child.code = target.code := by simpa [htarget] using hfind
      simp only [Option.bind_some]
      have hf :
          ((crossRawShape matchingShape (matchingAddresses firstStep.round) (partition 4 2) 2).reduce.cells 2).find?
            (fun x => x.code == target.code) = some child := htarget
      rw [hf]
      simp only [Option.bind_some, List.map_cons, List.map_nil]
      have hresult : child.code = [1, 0, 1, 0] := hchild.trans hcode
      change some (matchingLayout.tableKey 0 matchingGrid.bucket 1 matchingGrid.group.address,
        matchingLayout.sumKey 0 matchingGrid matchingSet.val, [(1, child.code)]) = _
      rw [hresult]
      decide +kernel


-- Adding back the subtracted matrices recovers the local table–sum coefficient.
example (P : RealisationPlan matchingLayout matchingSchedule (fun _ => matchingAddresses))
    (hP : P.Valid) :
    ∃ (e : matchingLayout.Expansion) (p : Fin (matchingLayout.firstCount 1))
      (q : Fin (matchingLayout.secondCount matchingSchedule (fun _ => matchingAddresses))),
      matchingLayout.localExpansion matchingSchedule matchingAddresses matchingIndex matchingCell =
          some e ∧
        ∀ x y, P.coeff matchingIndex matchingCell x y +
          (e.subtractions.map fun u => P.coeff u.1 u.2 x y).sum =
          if x = p ∧ y = q then 1 else 0 := by
  obtain ⟨e, p, q, he, _, _, _, _, _, hc, _⟩ := hP matchingIndex matchingCell
  refine ⟨e, p, q, he, ?_⟩
  intro x y
  rw [hc, sub_add_cancel]

-- Column 0 is absent from the long cross list.
example :
    (crossCellUsing (fullRowShape 8) uniformAddress longCross 2 longGrid (0, 0) (0, 0)).isNone =
      true := by
  decide +kernel

end Obfuscation.Bilinear
