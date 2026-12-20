module

public import Obfuscation.Defs.Bilinear.State
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-!
Provenance: new-here — `def:row-groups`, `eq:bd-grid`, `def:arith-node` and `lem:matching-identity`, adapted from [STD17, Sec. 2].

A row group is indexed by its common address and its full-block number.
A grid names a bucket and a row group of that bucket's history. These
indices depend on the shape, the current addresses and the width.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

abbrev GridCell (B : ℕ) := Fin B × Fin B

/-- The rows of one history with a given address in the current round. -/
def rowClass {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m)
    (h : sh.History) (address : Fin m) : Finset (Fin M) :=
  (sh.rows h).filter (fun i => aν i = address)

/-- An address and a full block of that address class. -/
abbrev RowGroup {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m)
    (B : ℕ) (h : sh.History) :=
  Σ address : Fin m, Fin ((rowClass sh aν h address).card / B)

namespace RowGroup

variable {M m B : ℕ} {sh : Shape M} {aν : Fin M → Fin m} {h : sh.History}

def address (g : RowGroup sh aν B h) : Fin m :=
  g.1

/-- The rank in the sorted address class, using zero-based coordinates. -/
def rank (g : RowGroup sh aν B h) (x : Fin B) :
    Fin (rowClass sh aν h g.address).card :=
  ⟨g.2.val * B + x.val, by
    have hg := g.2.isLt
    have hx := x.isLt
    have hblock := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at hblock
    exact lt_of_lt_of_le (Nat.add_lt_add_left hx _) (hblock.trans (Nat.div_mul_le_self ..))⟩

def classRow (g : RowGroup sh aν B h) (x : Fin B) :
    ↥(rowClass sh aν h g.address) :=
  (rowClass sh aν h g.address).orderIsoOfFin rfl (g.rank x)

def row (g : RowGroup sh aν B h) (x : Fin B) : sh.Row h :=
  ⟨(g.classRow x).val, (Finset.mem_filter.mp (g.classRow x).property).1⟩

theorem row_address (g : RowGroup sh aν B h) (x : Fin B) : aν (g.row x).val = g.address :=
  (Finset.mem_filter.mp (g.classRow x).property).2

theorem row_strictMono (g : RowGroup sh aν B h) :
    StrictMono (fun x : Fin B => (g.row x).val) := by
  intro x y hxy
  exact (rowClass sh aν h g.address).orderEmbOfFin rfl |>.strictMono
    (show g.rank x < g.rank y from Nat.add_lt_add_left hxy _)

end RowGroup

def rowGroups {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m)
    (B : ℕ) (h : sh.History) : Finset (RowGroup sh aν B h) :=
  Finset.univ

/-- The position of a row in its address class. -/
def rowRank {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m) (h : sh.History)
    (i : sh.Row h) : Fin (rowClass sh aν h (aν i.val)).card :=
  ((rowClass sh aν h (aν i.val)).orderIsoOfFin rfl).symm
    ⟨i.val, Finset.mem_filter.mpr ⟨i.property, rfl⟩⟩

/-- The row's group and place, if the row lies in a full block. -/
def rowGroupAt {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m)
    (B : ℕ) (h : sh.History) (i : sh.Row h) :
    Option (RowGroup sh aν B h × Fin B) :=
  if hB : 0 < B then
    let rank := (rowRank sh aν h i).val
    if hblock : rank / B < (rowClass sh aν h (aν i.val)).card / B then
      some (⟨aν i.val, ⟨rank / B, hblock⟩⟩, ⟨rank % B, Nat.mod_lt _ hB⟩)
    else none
  else none

/-- Rows remaining after the full blocks of this class. -/
def leftoverClass {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m)
    (B : ℕ) (h : sh.History) (address : Fin m) : Finset (Fin M) :=
  let rows := rowClass sh aν h address
  (rows.sort.drop (rows.card / B * B)).toFinset

def leftoverRows {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m)
    (B : ℕ) (h : sh.History) : Finset (Fin M) :=
  Finset.univ.biUnion (leftoverClass sh aν B h)

def leftoverCellCount {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m) (B : ℕ) : ℕ :=
  B * ∑ h : sh.History, (leftoverRows sh aν B h).card * sh.buckets h

/-- A bucket and a row group from its history. -/
abbrev Grid {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m) (B : ℕ) :=
  Σ b : sh.Bucket, RowGroup sh aν B b.1

namespace Grid

variable {M m B : ℕ} {sh : Shape M} {aν : Fin M → Fin m}

def bucket (g : Grid sh aν B) : sh.Bucket :=
  g.1

def group (g : Grid sh aν B) : RowGroup sh aν B g.bucket.1 :=
  g.2

def cell (g : Grid sh aν B) (x y : Fin B) : sh.Cell B :=
  ⟨g.bucket, g.group.row x, y⟩

end Grid

def grids {M m : ℕ} (sh : Shape M) (aν : Fin M → Fin m) (B : ℕ) :
    Finset (Grid sh aν B) :=
  Finset.univ

/-- Grid cells in a matching have distinct first and second coordinates. -/
def IsMatching {B : ℕ} (C : Finset (GridCell B)) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, c.1 = d.1 ∨ c.2 = d.2 → c = d

variable {k M m B : ℕ} {ν : Step k}

/-- The current table entry at the shared address of the row group. -/
def columnFactor (S : State M m ν.round B) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (y : Fin B) : ℤ :=
  S.table ⟨ν.round, le_rfl⟩ g.bucket y g.group.address

/-- The multiplier times the factors after the current round. -/
def remainder (S : State M m ν.round B) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (x y : Fin B) : ℤ :=
  S.multiplier g.bucket (g.group.row x) *
    ∏ q : Remaining ν.next, S.table (ν.remaining q) g.bucket y (a q.val (g.group.row x).val)

def privateSum (S : State M m ν.round B) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (C : Finset (GridCell B)) : ℤ :=
  ∑ c ∈ C, remainder S a g c.1 c.2

/-- The signed expansion of one cell of a matching. -/
def matchingValue (S : State M m ν.round B) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (C : Finset (GridCell B)) (c : GridCell B) : ℤ :=
  columnFactor S a g c.2 * privateSum S a g C -
    ∑ d ∈ C.erase c, columnFactor S a g c.2 * remainder S a g d.1 d.2

/-- One product of k − 1 array entries per matching cell. -/
def PrivateSumMonomial (S : State M m ν.round B) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) B) (C : Finset (GridCell B)) (X : Arrays k M m) : Prop :=
  ∃ entry : ↥C → Fin (k - 1) → Fin k × Fin m × Fin M,
    privateSum S a g C =
      ∑ c : ↥C, ∏ i : Fin (k - 1), X (entry c i).1 (entry c i).2.1 (entry c i).2.2

end Obfuscation.Bilinear

end
