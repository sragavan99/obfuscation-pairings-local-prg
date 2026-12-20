module

public import Obfuscation.Defs.Bilinear.LayerCounts
public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
Provenance: new-here — `lem:layer` (0), (i), (ii) and (vi).

Coordinates are computed from the grid and matching layout. The encoding of
public work uses the evaluated natural grid widths and matching cap, as in
(vi), rather than encoding real exponents. It records the weighted index map
once for all bit pairs, since it is the same at each pair. Before reduction, bucket names and table recipes are independent of the
row groups. In the reduced children the surviving histories, and thus their
bucket sets, can change when a row group ceases to exist.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Cslib.Encoding Turing.MultiTapeTM

section Natural

variable {M m B : ℕ}

/-- The grid and its coordinates at a cell with a full row group. -/
def gridAt (sh : Shape M) (addr : Fin M → Fin m) (c : sh.Cell B) :
    Option (Grid sh addr B × GridCell B) :=
  (rowGroupAt sh addr B c.bucket.1 c.row).map fun (group, x) =>
    (⟨c.bucket, group⟩, (x, c.column))

/-- The direct side stores a cell precisely when it is leftover or exceptional. -/
def isDirectCell (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B)
    (c : sh.Cell B) : Bool :=
  (gridAt sh addr c).elim true fun (_, p) => decide (p ∈ P.exceptional)

def directCells (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) :
    List (sh.Cell B) :=
  (sh.cells B).filter (isDirectCell sh addr P)

def matchingAtCell (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B)
    (c : sh.Cell B) : Option (Grid sh addr B × GridCell B × ↥P.matchings) :=
  (gridAt sh addr c).bind fun (g, p) =>
    (P.matchingAt p).map fun C => (g, p, C)

def rowGroupOrder (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ) (h : sh.History) :
    List (RowGroup sh addr B h) :=
  (List.finRange m).flatMap fun x =>
    (List.finRange ((rowClass sh addr h x).card / B)).map fun n => ⟨x, n⟩

def gridOrder (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ) :
    List (Grid sh addr B) :=
  (List.finRange sh.historyCount).flatMap fun h =>
    (List.finRange (sh.buckets h)).flatMap fun b =>
      (rowGroupOrder sh addr B h).map fun g => ⟨⟨h, b⟩, g⟩

/-- The row-bucket positions at a terminal node, one per multiplier. -/
def Shape.rowBuckets (sh : Shape M) : List (Σ b : sh.Bucket, sh.Row b.1) :=
  (List.finRange sh.historyCount).flatMap fun h =>
    (List.finRange (sh.buckets h)).flatMap fun b =>
      (sh.rows h).sort.attach.map fun i =>
        ⟨⟨h, b⟩, ⟨i.val, (Finset.mem_sort (· ≤ ·)).mp i.property⟩⟩

def Shape.code (sh : Shape M) : List (List ℕ) :=
  (List.finRange sh.historyCount).map fun h =>
    sh.buckets h :: (sh.rows h).sort.map Fin.val

def Shape.Cell.code {sh : Shape M} (c : sh.Cell B) : List ℕ :=
  [c.bucket.1.val, c.bucket.2.val, c.row.val.val, c.column.val]

def Grid.code {sh : Shape M} {addr : Fin M → Fin m} (g : Grid sh addr B) : List ℕ :=
  [g.bucket.1.val, g.bucket.2.val, g.group.address.val, g.group.2.val]

/-- The machine input has the public dimensions, the history/bucket
layout and the current address of each row of the layout. -/
abbrev RoundPublicInput := ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × List (ℕ × ℕ))

def roundPublicInputEncoding : RoundPublicInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
    (encList (encProd encUnary (encList (encProd encUnary encUnary))))))))

def roundPublicInput (sh : Shape M) (addr : Fin M → Fin m) (B B' r : ℕ) : RoundPublicInput :=
  (M, m, B, B', r, (List.finRange sh.historyCount).map fun h =>
    (sh.buckets h, (sh.rows h).sort.map fun i => (i.val, (addr i).val)))

/-- Output sections are row groups, direct cells, matching cells, the two
reduced shapes, the cross-term index map and the weighted index map. Each
row group record includes its ordered rows. A matching cell record includes
the grid, matching number and its coordinates. Each index map record keeps
its source and the child cell address. -/
abbrev RoundPublicOutput := List (List (List ℕ))

def roundPublicOutputEncoding : RoundPublicOutput ↪ List Bool :=
  encList (encList (encList encUnary))

def roundPublicData (sh : Shape M) (addr : Fin M → Fin m) (B B' r : ℕ)
    (hdiv : B' ∣ B) : RoundPublicOutput :=
  let P := partition B r
  let cells := gridCellOrder B
  let gs := gridOrder sh addr B
  let pieces := P.matchingOrder.zipIdx
  let groupData := (List.finRange sh.historyCount).flatMap fun h =>
    (rowGroupOrder sh addr B h).map fun g =>
      [h.val, g.address.val, g.2.val] ++
        (List.finRange B).map fun x => (g.row x).val.val
  let directData := (directCells sh addr P).map Shape.Cell.code
  let matchingData := gs.flatMap fun g => pieces.flatMap fun (C, j) =>
    (cells.filter fun c => decide (c ∈ C)).map fun c =>
      g.code ++ [j, c.1.val, c.2.val]
  let crossData := gs.flatMap fun g => pieces.flatMap fun (C, j) =>
    (cells.filter fun c => decide (c ∈ C)).flatMap fun c =>
      (cells.filter fun c' => decide (c' ∈ C.erase c)).map fun c' =>
        g.code ++ [j, c.1.val, c.2.val, c'.1.val, c'.2.val] ++
          (crossCellUsing sh addr P B' g c c').elim [] Shape.Cell.code
  let weightedData := gs.flatMap fun g => pieces.flatMap fun (C, j) =>
    (cells.filter fun c => decide (c ∈ C)).map fun c =>
      g.code ++ [j, c.1.val, c.2.val] ++
        (weightedCellUsing sh addr hdiv g c).elim [] Shape.Cell.code
  [groupData, directData, matchingData, (crossRawShape sh addr P B').reduce.code,
    (weightedRawShape sh addr B B').reduce.code, crossData, weightedData]

end Natural

/-- The descriptor counts and the source of every table entry are
independent of the grouping on a retained history. The equality is stated
before reduction since groups determine which histories are discarded.
Fixing the matching weights also fixes the weight at every table slot. -/
def LayerBucketRecipesPublic : Prop :=
  ∀ (M m B B' : ℕ) (sh : Shape M) (addr addr' : Fin M → Fin m)
    (P : Partition B) (hdiv : B' ∣ B),
    let X := crossRawShape sh addr P B'
    let Y := weightedRawShape sh addr B B'
    (∀ h : X.History, X.buckets h = (crossRawShape sh addr' P B').buckets h) ∧
    (∀ (b : X.Bucket) (y : Fin B'),
      crossRawBucket (addr := addr) (P := P) (B' := B') b =
        crossRawBucket (addr := addr') (P := P) (B' := B') b ∧
      crossTableRecipe sh addr P B' b y = crossTableRecipe sh addr' P B' b y) ∧
    (∀ h : Y.History, Y.buckets h = (weightedRawShape sh addr' B B').buckets h) ∧
    (∀ (b : Y.Bucket) (y : Fin B'),
      weightedRawBucket (addr := addr) b = weightedRawBucket (addr := addr') b ∧
      weightedTableRecipe sh addr B B' hdiv b y =
        weightedTableRecipe sh addr' B B' hdiv b y) ∧
    (∀ (n : ℕ) (W : Weights sh addr P n) (W' : Weights sh addr' P n),
      W.matching = W'.matching → ∀ c : GridCell B, W.cellWeight c = W'.cellWeight c)

noncomputable section

/-- This is one machine for every admissible input. The encoding bound puts
its polynomial running time in units of cells plus M. The explicit data
function has no argument for entries or weights. -/
def LayerPublicUniform : Prop :=
  ∃ run : RoundPublicInput → RoundPublicOutput,
    ComputableInPolyTime run roundPublicInputEncoding roundPublicOutputEncoding ∧
    ∃ C A : ℕ,
      ∀ k M m : ℕ, ∀ α : ℝ, Setup k M m α →
      ∀ (s : Schedule k) (ν : Step k) (addr : Fin M → Fin m) (sh : Shape M),
      s.Admissible → sh.Reduced →
        let B := s.B M ν.round
        let B' := s.B M ν.next
        let r := s.r M ν
        let input := roundPublicInput sh addr B B' r
        (roundPublicInputEncoding input).length ≤ C * (1 + sh.cellCount B + M) ^ A ∧
        ∃ hd : B' ∣ B, run input = roundPublicData sh addr B B' r hd

end

end Obfuscation.Bilinear

end
