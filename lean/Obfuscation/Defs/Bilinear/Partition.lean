module

public import Obfuscation.Defs.Bilinear.RowGroups
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming

/-!
Provenance: new-here — `def:partition` and `lem:matching-partition`, adapted from [AMS12, Sec. 2.2].

Zero-based cell indices already are the integers represented by the paper's
binary words. Word order is increasing integer order and grid order is
row-major. The greedy colours are computed once per orientation length, as in the paper.

Caps beyond the number of grid cells leave each colour class uncut. The
construction uses this cap normalization when the input is encoded for (P4).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

/-- The low bits of two integers, compared as words of the specified length. -/
def wordDistance (s x y : ℕ) : ℕ :=
  hammingDist (fun i : Fin s => x.testBit i.val) (fun i : Fin s => y.testBit i.val)

def gridDistance {B : ℕ} (s : ℕ) (c : GridCell B) : ℕ :=
  wordDistance s c.1.val c.2.val

/-- The exception predicate with the two inequalities multiplied by sixteen. -/
def outsideBand {B : ℕ} (s : ℕ) (c : GridCell B) : Bool :=
  decide (16 * gridDistance s c < 7 * s ∨ 9 * s < 16 * gridDistance s c)

/-- The differing-coordinate mask and the common restriction off that mask. -/
def partitionClass {B : ℕ} (c : GridCell B) : ℕ × ℕ :=
  (c.1.val ^^^ c.2.val, c.1.val &&& c.2.val)

/-- The orientation packed into low bits in increasing support order. -/
def orientationWord {B : ℕ} (s : ℕ) (c : GridCell B) : ℕ :=
  let support := (List.range s).filter fun i => (partitionClass c).1.testBit i
  support.foldr (fun i word => (c.1.val.testBit i).toNat + 2 * word) 0

/-- The colour table in increasing order of q-bit words. -/
def greedyColours (q : ℕ) : List ℕ :=
  (List.range (2 ^ q)).foldl (fun earlier word =>
    let banned := earlier.zipIdx.filterMap fun (colour, other) =>
      if 4 * wordDistance q word other < q then some colour else none
    let colour := ((List.range (earlier.length + 1)).find? fun candidate =>
      !(banned.contains candidate)).getD earlier.length
    earlier ++ [colour]) []

/-- Grid cells in increasing row and then increasing column order. -/
def gridCellOrder (B : ℕ) : List (GridCell B) :=
  (List.finRange B).flatMap fun x => (List.finRange B).map fun y => (x, y)

def colouredClass {B : ℕ} (s : ℕ) (colours : List (List ℕ)) (c : GridCell B) :
    (ℕ × ℕ) × ℕ :=
  let q := gridDistance s c
  (partitionClass c, (colours.getD q []).getD (orientationWord s c) 0)

/-- A finite grid partition with the public order of its matchings. -/
structure Partition (B : ℕ) where
  exceptional : Finset (GridCell B)
  matchingOrder : List (Finset (GridCell B))

namespace Partition

variable {B : ℕ} (P : Partition B)

def matchings : Finset (Finset (GridCell B)) :=
  P.matchingOrder.toFinset

/-- The matching selected by a cell, when one exists. -/
def matchingAt (c : GridCell B) : Option ↥P.matchings :=
  (P.matchingOrder.attach.find? fun C => decide (c ∈ C.val)).map fun C =>
    ⟨C.val, List.mem_toFinset.mpr C.property⟩

/-- The ordered pairs of different cells of a common member of the family. -/
def crossTerms : Finset (GridCell B × GridCell B) :=
  Finset.univ.filter fun p =>
    p.1 ≠ p.2 ∧ ∃ C ∈ P.matchings, p.1 ∈ C ∧ p.2 ∈ C

/-- The cross pairs obtained by taking the second row and the first column. -/
def crossPairs : Finset (GridCell B) :=
  P.crossTerms.image fun (c, d) => (d.1, c.2)

/-- The increasing list attached to an exceptional cell. -/
def crossList (c : GridCell B) : List (Fin B) :=
  if c ∈ P.exceptional then
    (List.finRange B).filter fun y' =>
      decide (∃ C ∈ P.matchings, (c.1, y') ∈ C ∧ ∃ d ∈ C, d.2 = c.2)
  else []

def segmentCount (c : GridCell B) (B' : ℕ) : ℕ :=
  (P.crossList c).length ⌈/⌉ B'

def isPadding (c : GridCell B) (B' : ℕ) (z : Fin (P.segmentCount c B')) (y : Fin B') : Prop :=
  (P.crossList c).length ≤ z.val * B' + y.val

/-- Each segment starts at an actual list entry. -/
theorem segmentStart_lt (c : GridCell B) {B' : ℕ} (hB' : 0 < B')
    (z : Fin (P.segmentCount c B')) : z.val * B' < (P.crossList c).length := by
  by_contra! h
  rw [Nat.mul_comm] at h
  exact (not_le_of_gt z.isLt) ((ceilDiv_le_iff_le_mul hB').2 h)

/-- A column of a segment, with padding repeating the segment's first entry. -/
def segmentEntry (c : GridCell B) (B' : ℕ) (z : Fin (P.segmentCount c B'))
    (y : Fin B') : Fin B :=
  let entries := P.crossList c
  let start := z.val * B'
  if h : start + y.val < entries.length then
    entries[start + y.val]
  else
    entries[start]'(P.segmentStart_lt c (Fin.pos y) z)

end Partition

/-- The grid partition of def:partition. The first member of each class fixes its order. -/
def partition (B r : ℕ) : Partition B :=
  let s := Nat.log 2 B
  let cells := gridCellOrder B
  let ordinary := cells.filter fun c => !(outsideBand s c)
  let colours := (List.range (s + 1)).map greedyColours
  let key := colouredClass s colours
  let keys := (ordinary.map key).eraseDups
  let cap := max 1 (min r (B ^ 2))
  { exceptional := (cells.filter (outsideBand s)).toFinset
    matchingOrder := keys.flatMap fun colourClass =>
      let members := ordinary.filter fun c => decide (key c = colourClass)
      (List.range (members.length ⌈/⌉ cap)).map fun j =>
        ((members.drop (j * cap)).take cap).toFinset }

end Obfuscation.Bilinear

end
