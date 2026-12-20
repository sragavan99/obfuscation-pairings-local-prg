module

public import Obfuscation.Defs.Bilinear.Layer
public import Obfuscation.Lib.Bilinear.RowGroupFacts
public import Obfuscation.Lib.Bilinear.RecipeKeys
public import Obfuscation.Lib.Bilinear.PartitionStructure
public import Obfuscation.Lib.Bilinear.ChildShapeFacts

/-!
Outside Lean: Mathlib.Data.Finset.Sort (`Finset.mem_sort`, `Finset.sort_nodup`),
Mathlib.Data.Fintype.Card (`Fintype.card_le_of_injective`, `Fintype.card_sigma`).

Checks the public coordinate lists, lookup laws and direct-storage count in lem:layer and cor:layer-realise.
-/

@[expose] public section

namespace Obfuscation.Bilinear

variable {M m B : ℕ} {sh : Shape M} {addr : Fin M → Fin m}

open scoped BigOperators

theorem gridCell_mem_order (c : GridCell B) : c ∈ gridCellOrder B := by
  exact List.mem_flatMap.mpr ⟨c.1, List.mem_finRange _, List.mem_map.mpr
    ⟨c.2, List.mem_finRange _, by cases c; rfl⟩⟩

theorem gridCellOrder_nodup (B : ℕ) : (gridCellOrder B).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (List.nodup_finRange B).map (fun y y' h => congrArg Prod.snd h), ?_⟩
  apply (List.nodup_finRange B).imp
  intro x x' hne
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨y, _, rfl⟩ ⟨y', _, h⟩
  exact hne ((congrArg Prod.fst h).symm)

theorem grid_mem_gridOrder (g : Grid sh addr B) : g ∈ gridOrder sh addr B := by
  unfold gridOrder rowGroupOrder
  refine List.mem_flatMap.mpr ⟨g.bucket.1, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.bucket.2, List.mem_finRange _, ?_⟩
  refine List.mem_map.mpr ⟨g.group, ?_, by cases g; rfl⟩
  exact List.mem_flatMap.mpr ⟨g.group.1, List.mem_finRange _, List.mem_map.mpr
    ⟨g.group.2, List.mem_finRange _, by cases g; rfl⟩⟩

theorem Shape.rowBucket_mem_rowBuckets (b : sh.Bucket) (row : sh.Row b.1) :
    (⟨b, row⟩ : Σ b : sh.Bucket, sh.Row b.1) ∈ sh.rowBuckets := by
  unfold Shape.rowBuckets
  refine List.mem_flatMap.mpr ⟨b.1, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨b.2, List.mem_finRange _, ?_⟩
  let i : {i // i ∈ (sh.rows b.1).sort (· ≤ ·)} :=
    ⟨row.val, Finset.mem_sort (· ≤ ·) |>.mpr row.property⟩
  exact List.mem_map.mpr ⟨i, List.mem_attach _ _, by cases b; rfl⟩

theorem gridAt_gridCell (g : Grid sh addr B) (p : GridCell B) :
    gridAt sh addr (g.cell p.1 p.2) = some (g, p) := by
  rw [gridAt]
  change (rowGroupAt sh addr B g.bucket.1 (g.group.row p.1)).map _ = _
  rw [rowGroupAt_groupRow]
  cases g
  cases p
  rfl

theorem gridAt_some_cell {c : sh.Cell B} {g : Grid sh addr B} {p : GridCell B}
    (hg : gridAt sh addr c = some (g, p)) : c = g.cell p.1 p.2 := by
  unfold gridAt at hg
  cases h : rowGroupAt sh addr B c.bucket.1 c.row with
  | none => simp [h] at hg
  | some r =>
    obtain ⟨R, x⟩ := r
    rw [h] at hg
    have he : (⟨c.bucket, R⟩, (x, c.column)) = (g, p) := Option.some.inj hg
    cases he
    exact congrArg (fun row : sh.Row c.bucket.1 => (⟨c.bucket, row, c.column⟩ : sh.Cell B))
      (groupAt_row h).symm

theorem gridAt_none_iff_leftover (c : sh.Cell B) :
    (gridAt sh addr c).isNone ↔ c.row.val ∈ leftoverRows sh addr B c.bucket.1 := by
  have h := rowGroupAt_eq_none_iff_leftover (addr := addr) c.row (hB := Nat.zero_lt_of_lt c.column.isLt)
  unfold gridAt
  cases hp : rowGroupAt sh addr B c.bucket.1 c.row <;> simp [hp] at h ⊢ <;> tauto

theorem directCells_mem_iff (P : Partition B) (c : sh.Cell B) :
    c ∈ directCells sh addr P ↔
      c.row.val ∈ leftoverRows sh addr B c.bucket.1 ∨
        ∃ (g : Grid sh addr B) (p : GridCell B), p ∈ P.exceptional ∧ c = g.cell p.1 p.2 := by
  rw [directCells, List.mem_filter]
  simp only [Shape.mem_cells, true_and, isDirectCell]
  constructor
  · intro hc
    cases h : gridAt sh addr c with
    | none => exact Or.inl ((gridAt_none_iff_leftover c).1 (by simp [h]))
    | some gp =>
      obtain ⟨g, p⟩ := gp
      exact Or.inr ⟨g, p, by simpa [h] using hc, gridAt_some_cell h⟩
  · rintro (hl | ⟨g, p, hp, rfl⟩)
    · have h := (gridAt_none_iff_leftover c).2 hl
      simp only [Option.isNone_iff_eq_none] at h
      simp [h]
    · simp [gridAt_gridCell, hp]

theorem matchingAtCell_of_not_direct (P : Partition B)
    (cover : ∀ p ∉ P.exceptional, ∃ C ∈ P.matchings, p ∈ C) (c : sh.Cell B)
    (h : isDirectCell sh addr P c = false) :
    ∃ (g : Grid sh addr B) (p : GridCell B) (C : ↥P.matchings), p ∈ C.val ∧
      c = g.cell p.1 p.2 ∧ matchingAtCell sh addr P c = some (g, p, C) := by
  cases hg : gridAt sh addr c with
  | none => simp [isDirectCell, hg] at h
  | some gp =>
    obtain ⟨g, p⟩ := gp
    have hp : p ∉ P.exceptional := by simpa [isDirectCell, hg] using h
    obtain ⟨T, hT, hmem⟩ := cover p hp
    cases hC : P.matchingAt p with
    | none => exact ((P.matchingAt_eq_none_iff p).mp hC T hT hmem).elim
    | some C =>
      exact ⟨g, p, C, Partition.matchingAt_some_mem hC, gridAt_some_cell hg,
        by simp [matchingAtCell, hg, hC]⟩

private abbrev DirectIndex (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) :=
  (Σ b : sh.Bucket, ↥(leftoverRows sh addr B b.1) × Fin B) ⊕ (Grid sh addr B × ↥P.exceptional)

private def directIndex (P : Partition B) (c : {c : sh.Cell B // isDirectCell sh addr P c}) :
    DirectIndex sh addr P :=
  match h : gridAt sh addr c.val with
  | none => .inl ⟨c.val.bucket, ⟨c.val.row.val, (gridAt_none_iff_leftover c.val).1 (by simp [h])⟩,
      c.val.column⟩
  | some (g, p) => .inr (g, ⟨p, by simpa [isDirectCell, h] using c.property⟩)

private def directIndexCell (P : Partition B) : DirectIndex sh addr P → sh.Cell B
  | .inl ⟨b, i, y⟩ => ⟨b, ⟨i.val, by
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp i.property
      unfold leftoverClass at ha
      rw [List.mem_toFinset] at ha
      have hclass := List.mem_of_mem_drop ha
      exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hclass)).1⟩, y⟩
  | .inr ⟨g, p⟩ => g.cell p.val.1 p.val.2

private theorem directIndexCell_directIndex (P : Partition B)
    (c : {c : sh.Cell B // isDirectCell sh addr P c}) : directIndexCell P (directIndex P c) = c.val := by
  unfold directIndex
  split
  · cases c with
    | mk c _ => cases c; rfl
  · rename_i g p h
    exact (gridAt_some_cell h).symm

theorem directCells_length_bound (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) :
    (directCells sh addr P).length ≤ leftoverCellCount sh addr B +
      (grids sh addr B).card * P.exceptional.card := by
  let ds := directCells sh addr P
  have hds : ds.Nodup := (shapeCells_nodup sh B).filter _
  let locate (i : Fin ds.length) : DirectIndex sh addr P :=
    directIndex P ⟨ds.get i, (List.mem_filter.mp (List.get_mem ds i)).2⟩
  have hi : Function.Injective locate := by
    intro i j h
    apply hds.injective_get
    simpa only [locate, directIndexCell_directIndex] using congrArg (directIndexCell P) h
  have hc := Fintype.card_le_of_injective locate hi
  have hl : Fintype.card (Σ b : sh.Bucket, ↥(leftoverRows sh addr B b.1) × Fin B) =
      leftoverCellCount sh addr B := by
    rw [Fintype.card_sigma, Fintype.sum_sigma, leftoverCellCount, Finset.mul_sum]
    simp [Nat.mul_comm, Nat.mul_assoc]
  simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    hl, grids, Finset.card_univ] using hc

private theorem sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

theorem rowBuckets_length (sh : Shape M) : sh.rowBuckets.length = sh.rowBucketCount := by
  simp [Shape.rowBuckets, List.length_flatMap, sum_finRange, Shape.rowBucketCount, Nat.mul_comm]

end Obfuscation.Bilinear

end
