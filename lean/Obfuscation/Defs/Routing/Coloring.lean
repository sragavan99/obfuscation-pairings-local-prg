module

public import Mathlib.Data.Nat.Basic

/-!
Provenance: new-here — `lem:routing` (B).

At a recursion level the crossing requests give a bipartite multigraph,
one edge per occurrence. Pad both sides to degree four by matching deficits.
Split each even graph by alternating colours along closed trails, once for
the child bit and again in its two parts for the port bit. Retaining edge
ordinals keeps parallel edges separate. This is the degree-four case of
König's bipartite edge-colouring theorem [Kőn16]. The construction uses
Gabow's Euler-partition method [Gab76] and charges linear word work for
the split.
-/

@[expose] public section

namespace Obfuscation.Routing

/-- A position in this array is an edge occurrence, even for parallel edges. -/
abbrev PairEdges := Array (ℕ × ℕ)

/-- Count edge occurrences at every endpoint on each side. -/
def pairDegrees (m : ℕ) (edges : PairEdges) : Array ℕ × Array ℕ :=
  edges.foldl (init := (Array.replicate m 0, Array.replicate m 0))
    fun (left, right) (i, j) => (left.modify i (· + 1), right.modify j (· + 1))

def pairDeficits (m : ℕ) (counts : Array ℕ) : List ℕ :=
  (List.range m).flatMap fun i => List.replicate (4 - counts.getD i 0) i

/-- Complete both sides of size `m` to degree four, appending dummy edge occurrences. -/
def padPairEdges (m : ℕ) (edges : PairEdges) : PairEdges :=
  let (left, right) := pairDegrees m edges
  edges ++ ((pairDeficits m left).zip (pairDeficits m right)).toArray

structure EulerState where
  incident : Array (List ℕ)
  color : Array (Option Bool)
  inspected : ℕ

/-- Remove used adjacency entries on this side until reaching an unused one. -/
def takeUnused (colors : Array (Option Bool)) : List ℕ → List ℕ × Option ℕ × ℕ
  | [] => ([], none, 1)
  | edge :: rest =>
    if (colors.getD edge none).isNone then (rest, some edge, 1)
    else
      let (tail, found, visits) := takeUnused colors rest
      (tail, found, visits + 1)

/-- Follow a trail until its current endpoint has no uncoloured incident edge. -/
def colorTrail (m : ℕ) (edges : PairEdges) : ℕ → ℕ → Bool → EulerState → EulerState
  | 0, _, _, state => state
  | fuel + 1, cursor, nextColor, state =>
    let (rest, edge, visits) := takeUnused state.color (state.incident.getD cursor [])
    let state := { state with
      incident := state.incident.setIfInBounds cursor rest
      inspected := state.inspected + visits }
    match edge with
    | none => state
    | some k =>
      let (i, j) := edges.getD k (0, 0)
      let next := if cursor < m then m + j else i
      colorTrail m edges fuel next (!nextColor)
        { state with color := state.color.setIfInBounds k (some nextColor) }

/-- Store each edge ordinal at its two ends. -/
def pairIncidence (m : ℕ) (edges : PairEdges) : Array (List ℕ) :=
  edges.zipIdx.foldl (init := Array.replicate (2 * m) [])
    fun incident ((i, j), k) => (incident.modify i (k :: ·)).modify (m + j) (k :: ·)

/-- One Euler split. The counter includes adjacency entries and end-of-trail checks. -/
def splitEven (m : ℕ) (edges : PairEdges) : Array (Option Bool) × ℕ :=
  let state := (List.range (2 * m)).foldl
    (fun state cursor => colorTrail m edges (edges.size + 1) cursor false state)
    (EulerState.mk (pairIncidence m edges) (Array.replicate edges.size none) 0)
  (state.color, state.inspected)

/-- Retain the padded edges of a first colour with their original ordinals. -/
def colorPart (padded : PairEdges) (colors : Array (Option Bool)) (child : Bool) :
    Array ((ℕ × ℕ) × ℕ) :=
  padded.zipIdx.filter fun (_, i) => colors.getD i none == some child

def colorChild (m : ℕ) (padded : PairEdges) (firstColor : Array (Option Bool)) (child : Bool)
    (colors : Array ℕ) : Array ℕ × ℕ :=
  let part := colorPart padded firstColor child
  let (lastColor, visits) := splitEven m (part.map Prod.fst)
  let colors := part.zipIdx.foldl (init := colors) fun colors ((_, i), k) =>
    let port := (lastColor.getD k none).getD false
    colors.setIfInBounds i (2 * child.toNat + port.toNat)
  (colors, visits)

/-- Use the first colour as the child bit and the second as that child's port number.
The work count charges degree scans, adjacency construction and each inspected entry. -/
def colorPairs (m : ℕ) (edges : PairEdges) : Array ℕ × ℕ :=
  let padded := padPairEdges m edges
  let (firstColor, firstVisits) := splitEven m padded
  let (low, lowVisits) := colorChild m padded firstColor false (Array.replicate edges.size 0)
  let (colors, highVisits) := colorChild m padded firstColor true low
  (colors, 64 * (m + padded.size + firstVisits + lowVisits + highVisits + 1))

end Obfuscation.Routing

end
