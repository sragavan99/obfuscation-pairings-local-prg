module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Sort

/-!
Provenance: new-here — `def:routing-network`.

For a positive binary address width `q` in each coordinate, `M = 2^q`,
`b_M = 2q` and `n_trk = 1 + 4b_M`, the value of `Routing.D q`.
An address `y = row * M + column` has the column bits below
the row bits. The tracks are H, O(r,a) and I(r,a), numbered 0, 1+4r+a and 3+4r+a.
In addition to the two same-site computation interfaces (R0), the candidate
edges turn from the low to the high half (R1), ascend (R2), or descend (R3) at
one address bit. The use indices are fixed and the lists order tracks by
number, then by site. A signed lexicographic key orders all candidate edges,
including those absent from a selected layout. The Lean graph is generated
from bounded incident lists at each position. Its definitions include `q = 0`.
The paper proves the layout assertions for `q > 0`.
The pairing recursion follows Beneš [Ben64] and Waksman [Wak68], with the
hypercube embedding described by Leighton [Lei92, §3.2]. The forward turn
(R1) within each pair is in the spirit of Valiant's universal circuits ([Val76],
credit only).
-/

@[expose] public section

namespace Obfuscation.Routing

abbrev M (q : ℕ) : ℕ := 2 ^ q
abbrev bM (q : ℕ) : ℕ := 2 * q
abbrev siteCount (q : ℕ) : ℕ := 2 ^ bM q
abbrev D (q : ℕ) : ℕ := 1 + 4 * bM q
abbrev Site (q : ℕ) := Fin (siteCount q)
abbrev Port := Fin 2

/-- The address space has one site for each row and column pair. -/
theorem siteCount_eq (q : ℕ) : siteCount q = M q * M q := by
  change 2 ^ (2 * q) = 2 ^ q * 2 ^ q
  rw [show 2 * q = q + q by omega, Nat.pow_add]

def Site.row {q : ℕ} (y : Site q) : Fin (M q) :=
  ⟨y.val / M q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).2
    (siteCount_eq q ▸ y.isLt)⟩

def Site.column {q : ℕ} (y : Site q) : Fin (M q) :=
  ⟨y.val % M q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩

def gridSite {q : ℕ} (row column : Fin (M q)) : Site q :=
  ⟨row.val * M q + column.val, by
    rw [siteCount_eq]
    calc
      row.val * M q + column.val < (row.val + 1) * M q := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left column.isLt _
      _ ≤ M q * M q := Nat.mul_le_mul_right _ row.isLt⟩

/-- Code zero is the identity. Code `r + 1` flips the zero-based address bit `r`. -/
abbrev Offset (q : ℕ) := Option (Fin (bM q))

def offsetCode {q : ℕ} : Offset q → Fin (1 + bM q)
  | none => 0
  | some r => ⟨r.val + 1, by omega⟩

def flipSite {q : ℕ} (r : Fin (bM q)) (y : Site q) : Site q :=
  ⟨y.val ^^^ 2 ^ r.val, Nat.xor_lt_two_pow y.isLt
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) r.isLt)⟩

def applyOffset {q : ℕ} (offset : Offset q) (y : Site q) : Site q :=
  match offset with
  | none => y
  | some r => flipSite r y

/-- The member of `y`'s level-`r` pair whose bit `r` is `upper`. -/
def pairSite {q : ℕ} (r : Fin (bM q)) (upper : Bool) (y : Site q) : Site q :=
  if y.val.testBit r.val == upper then y else flipSite r y

inductive Track (q : ℕ) where
  | computation
  | outgoing (level : Fin (bM q)) (port : Port)
  | incoming (level : Fin (bM q)) (port : Port)
  deriving DecidableEq

def Track.number {q : ℕ} : Track q → Fin (D q)
  | .computation => 0
  | .outgoing r a => ⟨1 + 4 * r.val + a.val, by
      have := r.isLt
      have := a.isLt
      change _ < 1 + 4 * bM q
      omega⟩
  | .incoming r a => ⟨3 + 4 * r.val + a.val, by
      have := r.isLt
      have := a.isLt
      change _ < 1 + 4 * bM q
      omega⟩

/-- Inverse of the public track numbering. -/
def Track.ofNumber {q : ℕ} (i : Fin (D q)) : Track q :=
  if hz : i.val = 0 then .computation else
    let level : Fin (bM q) := ⟨(i.val - 1) / 4, by
      have hi := i.isLt
      change i.val < 1 + 4 * bM q at hi
      omega⟩
    let port : Port := ⟨(i.val - 1) % 2, Nat.mod_lt _ (by decide)⟩
    if (i.val - 1) % 4 < 2 then .outgoing level port else .incoming level port

@[simp] theorem Track.ofNumber_number {q : ℕ} (t : Track q) : ofNumber t.number = t := by
  cases t with
  | computation => rfl
  | outgoing r a =>
    unfold number ofNumber
    dsimp
    have ha := a.isLt
    split <;> try omega
    split <;> try omega
    congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  | incoming r a =>
    unfold number ofNumber
    dsimp
    have ha := a.isLt
    split <;> try omega
    split <;> try omega
    congr 1 <;> apply Fin.ext <;> dsimp <;> omega

@[simp] theorem Track.number_ofNumber {q : ℕ} (i : Fin (D q)) : (ofNumber i).number = i := by
  unfold ofNumber
  apply Fin.ext
  split
  · rename_i h
    change 0 = i.val
    exact h.symm
  · split <;> simp only [number] <;> omega

def tracks (q : ℕ) : List (Track q) :=
  .computation :: (List.finRange (bM q)).flatMap fun r =>
    [.outgoing r 0, .outgoing r 1, .incoming r 0, .incoming r 1]

structure Position (q : ℕ) where
  track : Track q
  site : Site q
  deriving DecidableEq

def Position.number {q : ℕ} (v : Position q) : Fin (D q * siteCount q) :=
  ⟨v.track.number.val * siteCount q + v.site.val, by
    calc
      _ < (v.track.number.val + 1) * siteCount q := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left v.site.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ v.track.number.isLt⟩

def positions (q : ℕ) : List (Position q) :=
  (tracks q).flatMap fun t => (List.finRange (siteCount q)).map (Position.mk t)

def blockLow (r : ℕ) (y : ℕ) : ℕ := y / 2 ^ r * 2 ^ r

def blockHigh (r : ℕ) (y : ℕ) : ℕ := blockLow r y + (2 ^ r - 1)

def Position.blockKey {q : ℕ} (v : Position q) : ℕ × ℕ × ℤ :=
  match v.track with
  | .incoming r _ => (blockLow r.val v.site.val, 0, -(r.val : ℤ))
  | .computation => (v.site.val, 1, 0)
  | .outgoing r _ => (blockHigh r.val v.site.val, 2, r.val)

def Position.orderKey {q : ℕ} (v : Position q) : (ℕ × ℕ × ℤ) × ℕ × ℕ :=
  (v.blockKey, v.track.number.val, v.site.val)

def compareBlockKeys (a b : ℕ × ℕ × ℤ) : Ordering :=
  (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

def comparePositions {q : ℕ} (u v : Position q) : Ordering :=
  let a := u.orderKey
  let b := v.orderKey
  (compareBlockKeys a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

def precedes {q : ℕ} (u v : Position q) : Prop := comparePositions u v = .lt

/-- The sites of the level-`r` block containing `y`, in increasing order. -/
def blockSites {q : ℕ} (r : Fin (bM q)) (y : Site q) : List (Site q) :=
  (List.range (2 ^ r.val)).map fun i =>
    ⟨(blockLow r.val y.val + i) % siteCount q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Enumerate the block order by endpoints. Each block is visited once on each side. -/
def orderedPositions (q : ℕ) : List (Position q) :=
  let levels := List.finRange (bM q)
  let descending := levels.reverse
  (List.finRange (siteCount q)).flatMap fun y =>
    let incoming := descending.flatMap fun r =>
      if blockLow r.val y.val = y.val then
        let sites := blockSites r y
        sites.map (Position.mk (.incoming r 0)) ++ sites.map (Position.mk (.incoming r 1))
      else []
    let outgoing := levels.flatMap fun r =>
      if blockHigh r.val y.val = y.val then
        let sites := blockSites r y
        sites.map (Position.mk (.outgoing r 0)) ++ sites.map (Position.mk (.outgoing r 1))
      else []
    incoming ++ [⟨.computation, y⟩] ++ outgoing

structure Incident (q : ℕ) where
  position : Position q
  useIndex : Fin 6
  deriving DecidableEq

def pairUse (half port : Port) : Fin 6 :=
  ⟨2 * half.val + port.val, by have := half.isLt; have := port.isLt; omega⟩

def turnUse (port : Port) : Fin 6 :=
  ⟨4 + port.val, by have := port.isLt; omega⟩

def halfOfBit (b : Bool) : Port := if b then 1 else 0

def twoPorts {α : Type} (f : Port → α) : List α := [f 0, f 1]

def fourPorts {α : Type} (f : Port → Port → α) : List α :=
  (twoPorts fun e => twoPorts (f e)).flatten

def incidentOrder {q : ℕ} (links : List (Incident q)) : List (Incident q) :=
  links.insertionSort (fun u v => u.position.number.val ≤ v.position.number.val)

/-- Edges (R0)–(R3) generated at their tail, with fixed use indices. -/
def successorTable {q : ℕ} (u : Position q) : List (Incident q) :=
  match u.track with
  | .computation =>
    if h : 0 < bM q then
      twoPorts fun a => ⟨⟨.outgoing ⟨0, h⟩ a, u.site⟩, a.castLE (by decide)⟩
    else []
  | .outgoing r a =>
    let ascent := if h : r.val + 1 < bM q then
      fourPorts fun e p =>
        ⟨⟨.outgoing ⟨r.val + 1, h⟩ p, pairSite r (e == 1) u.site⟩, pairUse e p⟩
      else []
    let turn := if u.site.val.testBit r.val then [] else
      twoPorts fun p => ⟨⟨.incoming r p, flipSite r u.site⟩, turnUse p⟩
    ascent ++ turn
  | .incoming r a =>
    if h : 0 < r.val then
      let level : Fin (bM q) := ⟨r.val - 1, by have := r.isLt; omega⟩
      fourPorts fun e p =>
        ⟨⟨.incoming level p, pairSite level (e == 1) u.site⟩, pairUse e p⟩
    else [⟨⟨.computation, u.site⟩, 0⟩]

/-- The same edges generated at their head. -/
def predecessorTable {q : ℕ} (v : Position q) : List (Incident q) :=
  match v.track with
  | .computation =>
    if h : 0 < bM q then
      twoPorts fun a => ⟨⟨.incoming ⟨0, h⟩ a, v.site⟩, 0⟩
    else []
  | .outgoing r a =>
    if h : 0 < r.val then
      let level : Fin (bM q) := ⟨r.val - 1, by have := r.isLt; omega⟩
      let half := halfOfBit (v.site.val.testBit level.val)
      fourPorts fun e p =>
        ⟨⟨.outgoing level p, pairSite level (e == 1) v.site⟩, pairUse half a⟩
    else [⟨⟨.computation, v.site⟩, a.castLE (by decide)⟩]
  | .incoming r a =>
    let descent := if h : r.val + 1 < bM q then
      let half := halfOfBit (v.site.val.testBit r.val)
      fourPorts fun e p =>
        ⟨⟨.incoming ⟨r.val + 1, h⟩ p, pairSite r (e == 1) v.site⟩, pairUse half a⟩
      else []
    let turn := if v.site.val.testBit r.val then
      twoPorts fun p => ⟨⟨.outgoing r p, flipSite r v.site⟩, turnUse a⟩
      else []
    descent ++ turn

/-- Candidate successors in the fixed order. -/
def successors {q : ℕ} (u : Position q) : List (Incident q) := incidentOrder (successorTable u)

/-- Candidate predecessors in the fixed gate-argument order. -/
def predecessors {q : ℕ} (v : Position q) : List (Incident q) := incidentOrder (predecessorTable v)

/-- The candidate graph as an adjacency relation. -/
def Candidate {q : ℕ} (u v : Position q) : Prop :=
  ∃ a ∈ successors u, a.position = v

/-- The fixed occurrence on the edge from `u` to `v`, if present. -/
def useIndex {q : ℕ} (u v : Position q) : Option (Fin 6) :=
  ((successors u).find? fun edge => decide (edge.position = v)).map Incident.useIndex

/-- The incidence table, written independently of the two adjacency enumerations. -/
inductive W6Edge (q : ℕ) : Position q → Position q → Fin 6 → Prop where
  | computeToPort (h : 0 < bM q) (y : Site q) (a : Port) :
      W6Edge q ⟨.computation, y⟩ ⟨.outgoing ⟨0, h⟩ a, y⟩ (a.castLE (by decide))
  | portToCompute (h : 0 < bM q) (y : Site q) (a : Port) :
      W6Edge q ⟨.incoming ⟨0, h⟩ a, y⟩ ⟨.computation, y⟩ 0
  | turn (r : Fin (bM q)) (y : Site q) (a p : Port) (low : y.val.testBit r.val = false) :
      W6Edge q ⟨.outgoing r a, y⟩ ⟨.incoming r p, flipSite r y⟩ (turnUse p)
  | ascent (r : Fin (bM q)) (h : r.val + 1 < bM q) (y : Site q)
      (e a f p : Port) (low : y.val.testBit r.val = false) :
      W6Edge q ⟨.outgoing r a, pairSite r (e == 1) y⟩
        ⟨.outgoing ⟨r.val + 1, h⟩ p, pairSite r (f == 1) y⟩ (pairUse f p)
  | descent (r : Fin (bM q)) (h : r.val + 1 < bM q) (y : Site q)
      (e a f p : Port) (low : y.val.testBit r.val = false) :
      W6Edge q ⟨.incoming ⟨r.val + 1, h⟩ p, pairSite r (f == 1) y⟩
        ⟨.incoming r a, pairSite r (e == 1) y⟩ (pairUse e a)

/-- Closed RAM-charge proxy `512 · siteCount q · (3 + 10 · bM q)` for the public shape.
The formula uses the lengths of both lists of positions. -/
def shapeWordWork (q : ℕ) : ℕ :=
  512 * (siteCount q * (1 + 2 * bM q) + (positions q).length + (orderedPositions q).length)

/-- Every position is scheduled once and every candidate predecessor is earlier. -/
structure OrderedCandidateGraph (q : ℕ) : Prop where
  enumerates : ∀ v, v ∈ orderedPositions q
  nodup : (orderedPositions q).Nodup
  earlier : ∀ v edge, edge ∈ predecessors v →
    (orderedPositions q).idxOf edge.position < (orderedPositions q).idxOf v

end Obfuscation.Routing

end
