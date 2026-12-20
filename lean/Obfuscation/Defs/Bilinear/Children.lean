module

public import Obfuscation.Defs.Bilinear.RowGroups
public import Obfuscation.Defs.Bilinear.Partition
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Provenance: new-here — `lem:cross-descent` and `lem:weighted-descent`.

Histories are indexed by a history and a row-group place. A bucket of that
history carries an original bucket and a local segment descriptor. Both
children are reduced. The bucket descriptors and table recipes before
reduction do not use the row groups. Weighted tables at the first remaining
round use the matching bit, with zero on exceptional cells. A bounded natural
number represents each nonnegative integer weight. The weighted child uses divisibility directly.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

section Split

variable {M m : ℕ}

def splitRows (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ)
    (h : sh.History × Fin B) : Finset (Fin M) :=
  (((sh.rows h.1).attach.filter fun i =>
    (rowGroupAt sh addr B h.1 i).map Prod.snd = some h.2).image Subtype.val)

theorem splitRows_mem {sh : Shape M} {addr : Fin M → Fin m} {B : ℕ}
    {h : sh.History × Fin B} {i : Fin M} (hi : i ∈ splitRows sh addr B h) :
    ∃ e : i ∈ sh.rows h.1, (rowGroupAt sh addr B h.1 ⟨i, e⟩).map Prod.snd = some h.2 := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨r.property, (Finset.mem_filter.mp hr).2⟩

theorem splitRows_disjoint (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ)
    {p q : sh.History × Fin B} (hpq : p ≠ q) :
    Disjoint (splitRows sh addr B p) (splitRows sh addr B q) := by
  rcases p with ⟨h, x⟩
  rcases q with ⟨h', x'⟩
  refine Finset.disjoint_left.mpr ?_
  intro i hi hi'
  obtain ⟨hr, hs⟩ := splitRows_mem hi
  obtain ⟨hr', hs'⟩ := splitRows_mem hi'
  by_cases hsame : h = h'
  · subst h'
    exact hpq (congrArg (Prod.mk h) (Option.some.inj (hs.symm.trans hs')))
  · exact Finset.disjoint_left.mp (sh.disjointRows hsame) hr hr'

def splitShape (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ)
    (buckets : sh.History × Fin B → ℕ) : Shape M where
  historyCount := sh.historyCount * B
  rows := splitRows sh addr B ∘ finProdFinEquiv.symm
  buckets := buckets ∘ finProdFinEquiv.symm
  disjointRows := fun _ _ hj => splitRows_disjoint sh addr B
    (fun heq => hj (finProdFinEquiv.symm.injective heq))

def splitHistory {sh : Shape M} {addr : Fin M → Fin m} {B : ℕ}
    {buckets : sh.History × Fin B → ℕ} (h : (splitShape sh addr B buckets).History) :
    sh.History × Fin B :=
  finProdFinEquiv.symm h

def originalRow {sh : Shape M} {addr : Fin M → Fin m} {B : ℕ}
    {buckets : sh.History × Fin B → ℕ} {h : (splitShape sh addr B buckets).History}
    (i : (splitShape sh addr B buckets).Row h) : sh.Row (splitHistory h).1 :=
  ⟨i.val, (splitRows_mem i.property).choose⟩

end Split

section Raw

variable {M m B : ℕ}

/-- The cross buckets of one parent bucket at place x. Only exceptional
cells have nonempty cross lists and hence segments. -/
def crossBucketsPerOriginal (P : Partition B) (B' : ℕ) (x : Fin B) : ℕ :=
  ∑ y : Fin B, P.segmentCount (x, y) B'

/-- The slicing and reduction use only the parent shape and the current
address map, including when all rows of a history are leftover. -/
def crossRawShape (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) (B' : ℕ) : Shape M :=
  splitShape sh addr B fun h => sh.buckets h.1 * crossBucketsPerOriginal P B' h.2

def crossRawBucket {sh : Shape M} {addr : Fin M → Fin m} {P : Partition B} {B' : ℕ}
    (b : (crossRawShape sh addr P B').Bucket) :
    Σ p : sh.History × Fin B, Fin (sh.buckets p.1) ×
      (Σ y : Fin B, Fin (P.segmentCount (p.2, y) B')) :=
  let p := (finProdFinEquiv.symm b.1 : sh.History × Fin B)
  let q : Fin (sh.buckets p.1) × Fin (crossBucketsPerOriginal P B' p.2) :=
    finProdFinEquiv.symm b.2
  ⟨p, q.1, finSigmaFinEquiv.symm q.2⟩

/-- Before reduction, each parent bucket yields B/B' buckets at every
row-group place. The enumeration of those buckets is public. -/
def weightedRawShape (sh : Shape M) (addr : Fin M → Fin m) (B B' : ℕ) : Shape M :=
  splitShape sh addr B fun h => sh.buckets h.1 * (B / B')

def weightedRawBucket {sh : Shape M} {addr : Fin M → Fin m} {B' : ℕ}
    (b : (weightedRawShape sh addr B B').Bucket) :
    Σ p : sh.History × Fin B, Fin (sh.buckets p.1) × Fin (B / B') :=
  let p := (finProdFinEquiv.symm b.1 : sh.History × Fin B)
  let q : Fin (sh.buckets p.1) × Fin (B / B') := finProdFinEquiv.symm b.2
  ⟨p, q⟩

/-- Split an original column into its chunk index and its position in the chunk. -/
def weightedColumn (B B' : ℕ) (hdiv : B' ∣ B) : Fin (B / B') × Fin B' ≃ Fin B :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hdiv))

/-- Shape cells are enumerable in history, bucket, row, column order. -/
def Shape.cells (sh : Shape M) (w : ℕ) : List (sh.Cell w) :=
  (List.finRange sh.historyCount).flatMap fun h =>
    (List.finRange (sh.buckets h)).flatMap fun b =>
      (sh.rows h).sort.attach.flatMap fun i =>
        (List.finRange w).map fun y => ⟨⟨h, b⟩, ⟨i.val, (Finset.mem_sort (· ≤ ·)).mp i.property⟩, y⟩

/-- The original table bucket and column for a cross-child entry.
The descriptor and column recipe do not use any row-group index. -/
def crossTableRecipe (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) (B' : ℕ)
    (b : (crossRawShape sh addr P B').Bucket) (y : Fin B') :
    sh.Bucket × Fin B :=
  let d := crossRawBucket (addr := addr) b
  (⟨d.1.1, d.2.1⟩, P.segmentEntry (d.1.2, d.2.2.1) B' d.2.2.2 y)

/-- The original table bucket and the grid cell indexing a matching weight. -/
def weightedTableRecipe (sh : Shape M) (addr : Fin M → Fin m) (B B' : ℕ)
    (hdiv : B' ∣ B) (b : (weightedRawShape sh addr B B').Bucket) (y : Fin B') :
    sh.Bucket × GridCell B :=
  let d := weightedRawBucket (addr := addr) b
  (⟨d.1.1, d.2.1⟩, (d.1.2, weightedColumn B B' hdiv (d.2.2, y)))

end Raw

section Concrete

variable {k M m B B' : ℕ} (ν : Step k) (a : Addresses k M m)

def crossChildUsing (S : State M m ν.round B) (P : Partition B) (hB' : 0 < B') :
    State M m ν.next B' :=
  let raw := crossRawShape S.shape (a ν.round) P B'
  let C : State M m ν.next B' :=
    { shape := raw
      width_pos := hB'
      multiplier := fun b i =>
        let d := crossRawBucket b
        let j := originalRow i
        let b' : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
        S.multiplier b' j * S.table ⟨ν.round, le_rfl⟩ b' d.2.2.1 (a ν.round j.val)
      table := fun q b y addr =>
        let source := crossTableRecipe S.shape (a ν.round) P B' b y
        S.table (ν.remaining q) source.1 source.2 addr }
  C.reduce

structure Weights (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) (n : ℕ) where
  grid : Grid sh addr B → Fin (2 ^ n)
  matching : ↥P.matchings → Fin (2 ^ n)

/-- An exceptional cell has weight zero. Membership in a named matching is
resolved using the same partition as the cross lists. -/
def Weights.cellWeight {sh : Shape M} {addr : Fin M → Fin m}
    {P : Partition B} {n : ℕ} (W : Weights sh addr P n) (c : GridCell B) : ℕ :=
  (P.matchingAt c).elim 0 fun p => (W.matching p).val

/-- Binary bit zero is the least significant bit. -/
def intBit (n j : ℕ) : ℤ :=
  if n.testBit j then 1 else 0

def weightedChildUsing (S : State M m ν.round B) (P : Partition B)
    (hB' : 0 < B') (hdiv : B' ∣ B) {n : ℕ}
    (W : Weights S.shape (a ν.round) P n) (j₁ j₂ : Fin n) : State M m ν.next B' :=
  let raw := weightedRawShape S.shape (a ν.round) B B'
  let C : State M m ν.next B' :=
    { shape := raw
      width_pos := hB'
      multiplier := fun b i =>
        let d := weightedRawBucket b
        let b' : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
        let r := originalRow i
        let φ := (rowGroupAt S.shape (a ν.round) B d.1.1 r).elim 0
          fun p => (W.grid ⟨b', p.1⟩).val
        S.multiplier b' r * intBit φ j₁
      table := fun q b y addr =>
        let source := weightedTableRecipe S.shape (a ν.round) B B' hdiv b y
        let v := S.table (ν.remaining q) source.1 source.2.2 addr
        if q.val = ν.next then v * intBit (W.cellWeight source.2) j₂ else v }
  C.reduce

def isCrossPadding (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) (B' : ℕ)
    (c : ((crossRawShape sh addr P B').reduce).Cell B') : Prop :=
  let raw := crossRawShape sh addr P B'
  let d := crossRawBucket (raw.liftBucket c.bucket)
  P.isPadding (d.1.2, d.2.2.1) B' d.2.2.2 c.column

/-- The canonical image of a cross term, when its column occurs in the
exceptional pair's list. Its chunk and offset come from the position in
that list. The search only converts public coordinates to reduced indices. -/
def crossCellUsing (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) (B' : ℕ)
    (g : Grid sh addr B) (c c' : GridCell B) :
    Option (((crossRawShape sh addr P B').reduce).Cell B') :=
  let raw := crossRawShape sh addr P B'
  let L := P.crossList (c'.1, c.2)
  (L.idxOf? c'.2).bind fun pos =>
    (raw.reduce.cells B').find? fun target =>
      let d := crossRawBucket (raw.liftBucket target.bucket)
      d.1 == (g.bucket.1, c'.1) && d.2.1.val == g.bucket.2.val &&
      d.2.2.1 == c.2 && d.2.2.2.val == pos / B' &&
      target.column.val == pos % B' &&
      target.row.val == (g.group.row c'.1).val

/-- The image of a weighted term uses the same chunk and offset for every
bit pair and every choice of weights. -/
def weightedCellUsing (sh : Shape M) (addr : Fin M → Fin m) (hdiv : B' ∣ B)
    (g : Grid sh addr B) (c : GridCell B) :
    Option (((weightedRawShape sh addr B B').reduce).Cell B') :=
  let raw := weightedRawShape sh addr B B'
  let p := (weightedColumn B B' hdiv).symm c.2
  (raw.reduce.cells B').find? fun target =>
    let d := weightedRawBucket (raw.liftBucket target.bucket)
    d.1 == (g.bucket.1, c.1) && d.2.1.val == g.bucket.2.val &&
    d.2.2 == p.1 && target.column == p.2 && target.row.val == (g.group.row c.1).val

end Concrete

noncomputable section Scheduled

variable {k M m : ℕ} (s : Schedule k) (ν : Step k) (a : Addresses k M m)

abbrev roundPartition : Partition (s.B M ν.round) :=
  partition (s.B M ν.round) (s.r M ν)

def crossShape (sh : Shape M) : Shape M :=
  (crossRawShape sh (a ν.round) (roundPartition (M := M) s ν) (s.B M ν.next)).reduce

def weightedShape (sh : Shape M) : Shape M :=
  (weightedRawShape sh (a ν.round) (s.B M ν.round) (s.B M ν.next)).reduce

def crossHistoryParent (sh : Shape M) (h : (crossShape s ν a sh).History) :
    sh.History × Fin (s.B M ν.round) :=
  finProdFinEquiv.symm ((crossRawShape sh (a ν.round)
    (roundPartition (M := M) s ν) (s.B M ν.next)).liveHistory h)

def weightedHistoryParent (sh : Shape M) (h : (weightedShape s ν a sh).History) :
    sh.History × Fin (s.B M ν.round) :=
  finProdFinEquiv.symm ((weightedRawShape sh (a ν.round)
    (s.B M ν.round) (s.B M ν.next)).liveHistory h)

def crossChild (S : State M m ν.round (s.B M ν.round)) :
    State M m ν.next (s.B M ν.next) :=
  crossChildUsing ν a S (roundPartition s ν) (s.B_pos M ν.next)

abbrev WeightInvocation (sh : Shape M) (n : ℕ) :=
  Weights sh (a ν.round) (roundPartition (M := M) s ν) n

def weightedChild (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) {n : ℕ}
    (W : WeightInvocation s ν a S.shape n) (j₁ j₂ : Fin n) :
    State M m ν.next (s.B M ν.next) :=
  weightedChildUsing ν a S (roundPartition s ν) (s.B_pos M ν.next) hdiv W j₁ j₂

def crossPadding (sh : Shape M) (c : (crossShape s ν a sh).Cell (s.B M ν.next)) : Prop :=
  isCrossPadding sh (a ν.round) (roundPartition s ν) (s.B M ν.next) c

def crossCell (sh : Shape M) (g : Grid sh (a ν.round) (s.B M ν.round))
    (c c' : GridCell (s.B M ν.round)) :
    Option ((crossShape s ν a sh).Cell (s.B M ν.next)) :=
  crossCellUsing sh (a ν.round) (roundPartition s ν) (s.B M ν.next) g c c'

def weightedCell (sh : Shape M) (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (g : Grid sh (a ν.round) (s.B M ν.round)) (c : GridCell (s.B M ν.round)) :
    Option ((weightedShape s ν a sh).Cell (s.B M ν.next)) :=
  weightedCellUsing sh (a ν.round) hdiv g c

end Scheduled

end Obfuscation.Bilinear

end
