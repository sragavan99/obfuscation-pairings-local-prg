module

public import Obfuscation.Defs.Bilinear.State
public import Mathlib.Algebra.Order.Floor.Div

/-!
Provenance: new-here — `lem:rebucket`, `def:arith-node` and `lem:layer`.

Bucket numbers enumerate the pair of the original bucket and the segment,
with the segment varying fastest. The last segment repeats its own first
column, as in the paper.
-/

@[expose] public section

namespace Obfuscation.Bilinear

/-- The source column of a segment position, with padding by the segment's first column. -/
def rebucketColumn {w B : ℕ} (hB : 0 < B) (z : Fin (w ⌈/⌉ B)) (y : Fin B) : Fin w :=
  if h : z.val * B + y.val < w then
    ⟨z.val * B + y.val, h⟩
  else
    ⟨z.val * B, by
      by_contra hColumn
      have hCeil : w ⌈/⌉ B ≤ z.val :=
        (ceilDiv_le_iff_le_mul hB).2 (by simpa [mul_comm] using Nat.le_of_not_gt hColumn)
      exact (Nat.not_lt_of_ge hCeil) z.isLt⟩

namespace State

variable {k M m w B : ℕ} {ν : Fin k} (S : State M m ν w)

def rebucketShape (B : ℕ) : Shape M where
  historyCount := S.shape.historyCount
  rows := S.shape.rows
  buckets h := S.shape.buckets h * (w ⌈/⌉ B)
  disjointRows := S.shape.disjointRows

def rebucket (hB : 0 < B) : State M m ν B where
  shape := S.rebucketShape B
  width_pos := hB
  multiplier b i := S.multiplier ⟨b.1, b.2.divNat⟩ i
  table q b y a := S.table q ⟨b.1, b.2.divNat⟩ (rebucketColumn hB b.2.modNat y) a

/-- The source cell of each new cell, including the repeated padding cells. -/
def rebucketCell (hB : 0 < B) (c : (S.rebucket hB).Cell) : S.Cell :=
  ⟨⟨c.bucket.1, c.bucket.2.divNat⟩, c.row, rebucketColumn hB c.bucket.2.modNat c.column⟩

/-- The segment position falls past the original width. -/
def rebucketPadding (hB : 0 < B) (c : (S.rebucket hB).Cell) : Prop :=
  w ≤ c.bucket.2.modNat.val * B + c.column.val

end State

end Obfuscation.Bilinear

end
