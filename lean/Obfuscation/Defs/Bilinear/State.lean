module

public import Obfuscation.Defs.Bilinear.Schedule
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators

/-!
Provenance: new-here — `def:arith-node` and `eq:bd-value`.

Histories are enumerated, and a bucket name includes its history, so distinct
histories have disjoint bucket sets. The round and width are indices of the
state type. The entries are integers. Monomial multipliers take one entry
from each earlier array, as the paper specifies.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

abbrev Addresses (k M m : ℕ) := Fin k → Fin M → Fin m
abbrev Arrays (k M m : ℕ) := Fin k → Fin m → Fin M → ℤ

def IsBit (z : ℤ) : Prop := z = 0 ∨ z = 1

def BitArrays {k M m : ℕ} (X : Arrays k M m) : Prop :=
  ∀ q a j, IsBit (X q a j)

/-- The products requested by eq:bd-products. -/
def arrayProduct {k M m : ℕ} (a : Addresses k M m) (X : Arrays k M m)
    (i j : Fin M) : ℤ :=
  ∏ q : Fin k, X q (a q i) j

/-- For each history, the row set and an enumeration of its buckets. -/
structure Shape (M : ℕ) where
  historyCount : ℕ
  rows : Fin historyCount → Finset (Fin M)
  buckets : Fin historyCount → ℕ
  disjointRows : Pairwise (fun h h' => Disjoint (rows h) (rows h'))

namespace Shape

variable {M : ℕ} (S : Shape M)

abbrev History := Fin S.historyCount

abbrev Row (h : S.History) := ↥(S.rows h)

abbrev Bucket := Σ h : S.History, Fin (S.buckets h)

structure Cell (w : ℕ) where
  bucket : S.Bucket
  row : S.Row bucket.1
  column : Fin w

def rowBucketCount : ℕ :=
  ∑ h : S.History, (S.rows h).card * S.buckets h

def bucketCount : ℕ :=
  ∑ h : S.History, S.buckets h

def cellCount (w : ℕ) : ℕ :=
  w * S.rowBucketCount

def Reduced : Prop :=
  ∀ h : S.History, 0 < (S.rows h).card ∧ 0 < S.buckets h

/-- Histories discarded by reduction have no cells at any positive width. -/
def liveHistories : Finset S.History :=
  Finset.univ.filter fun h => 0 < (S.rows h).card ∧ 0 < S.buckets h

def liveHistory : Fin S.liveHistories.card ↪o S.History :=
  S.liveHistories.orderEmbOfFin rfl

def reduce : Shape M where
  historyCount := S.liveHistories.card
  rows h := S.rows (S.liveHistory h)
  buckets h := S.buckets (S.liveHistory h)
  disjointRows := by
    intro h h' hne
    exact S.disjointRows (fun heq => hne (S.liveHistory.injective heq))

def liftBucket (b : S.reduce.Bucket) : S.Bucket :=
  ⟨S.liveHistory b.1, b.2⟩

end Shape

/-- A state with arithmetic entries and fixed round and width. -/
structure State {k : ℕ} (M m : ℕ) (ν : Fin k) (w : ℕ) where
  shape : Shape M
  width_pos : 0 < w
  multiplier : ∀ b : shape.Bucket, shape.Row b.1 → ℤ
  table : Remaining ν → shape.Bucket → Fin w → Fin m → ℤ

namespace State

variable {k M m w : ℕ} {ν : Fin k} (S : State M m ν w)

abbrev Cell := S.shape.Cell w

abbrev cellCount := S.shape.cellCount w

abbrev Reduced := S.shape.Reduced

def value (a : Addresses k M m) (c : S.Cell) : ℤ :=
  S.multiplier c.bucket c.row *
    ∏ q : Remaining ν, S.table q c.bucket c.column (a q.val c.row.val)

def Bit : Prop :=
  (∀ b i, IsBit (S.multiplier b i)) ∧
  (∀ q b y a, IsBit (S.table q b y a))

def ColumnLabelled (X : Arrays k M m) : Prop :=
  ∃ J : S.shape.Bucket → Fin w → Fin M,
    ∀ q b y a, S.table q b y a = X q.val a (J b y)

def Monomial (X : Arrays k M m) : Prop :=
  S.ColumnLabelled X ∧
  ∀ b i, ∃ entry : Past ν → Fin m × Fin M,
    S.multiplier b i = ∏ q : Past ν, X q.val (entry q).1 (entry q).2

def Pop (s : Schedule k) : Prop :=
  ∀ h : S.shape.History,
    M - s.populationLoss M m ν ≤
      (S.shape.rows h).card * s.pi M ν

def reduce : State M m ν w where
  shape := S.shape.reduce
  width_pos := S.width_pos
  multiplier b i := S.multiplier (S.shape.liftBucket b) i
  table q b y a := S.table q (S.shape.liftBucket b) y a

/-- The original cell named by a cell of the reduced state. -/
def liftCell (c : S.reduce.Cell) : S.Cell :=
  ⟨S.shape.liftBucket c.bucket, c.row, c.column⟩

/-- The state with one history and bucket and all original columns. -/
def root (hk : 0 < k) (hM : 0 < M) (X : Arrays k M m) :
    State M m (firstRound hk) M where
  shape :=
    { historyCount := 1
      rows := fun _ => Finset.univ
      buckets := fun _ => 1
      disjointRows := fun _ _ h => (h (Subsingleton.elim _ _)).elim }
  width_pos := hM
  multiplier _ _ := 1
  table q _ j a := X q.val a j

end State

end Obfuscation.Bilinear

end
