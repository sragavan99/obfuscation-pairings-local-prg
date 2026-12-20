module

public import Obfuscation.Lib.Routing.NetworkTimeData
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.List`
(`mapConst`, `cons'`, `listAppend'`) and `.List.Sort` (`insertionSortWithInput`),
`.Nat` (`bool_toUnary`, `unary_add'`, `unary_mul'`, `unary_sub'`, `unary_lt'`),
`.Nat.Binary` (`binary_le'`), `Internal.PolyTimeNatFrontends` (`unary_to_binary`,
`binary_testBit`), `Internal.EqualityPrimitives` (`decide_eq'`) and
`Internal.PolyTimePrimitives` (`ite`, `ite_decide`).
The comparison after encoding uses `Mathlib.Data.List.Sort` (`List.map_insertionSort`).

The bounded R0–R3 incident tables, their stable ordering and the
ordinal-preserving predecessor lookup by serialized vertex number.
-/

public section

namespace Obfuscation.Routing.NetworkTime

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev IncidentData := ℕ × ℕ

abbrev encIncident : IncidentData ↪ List Bool := encProd encNat encNat

abbrev encLinks : List IncidentData ↪ List Bool := encList encIncident

@[expose] def incidentData {q : ℕ} (edge : Incident q) : IncidentData :=
  (edge.position.number.val, edge.useIndex.val)

private def edgeRecord (sites : ℕ) (track : TrackData) (site use : ℕ) : IncidentData :=
  (vertexNumber sites (track, site), use)

private theorem edgeRecord_polyTime {α : Type} {input : α ↪ List Bool}
    {sites : α → ℕ} {track : α → TrackData} {site use : α → ℕ}
    (hSites : ComputableInPolyTime sites input encUnary)
    (hTrack : ComputableInPolyTime track input encTrackData)
    (hSite : ComputableInPolyTime site input encNat)
    (hUse : ComputableInPolyTime use input encUnary) :
    ComputableInPolyTime (fun a => edgeRecord (sites a) (track a) (site a) (use a))
      input encIncident :=
  (vertexNumber_polyTime.comp (hSites.prod (hTrack.prod hSite))).prod (unary_to_binary.comp hUse)

private def twoLinks (sites kind level site : ℕ) (useIndex : ℕ → ℕ) : List IncidentData :=
  [0, 1].map fun port => edgeRecord sites (kind, level, port) site (useIndex port)

private theorem twoLinks_polyTime {α : Type} {input : α ↪ List Bool}
    {sites kind level site : α → ℕ} {useIndex : α → ℕ → ℕ}
    (hSites : ComputableInPolyTime sites input encUnary)
    (hKind : ComputableInPolyTime kind input encUnary)
    (hLevel : ComputableInPolyTime level input encUnary)
    (hSite : ComputableInPolyTime site input encNat)
    (hUse : ∀ port, ComputableInPolyTime (fun a => useIndex a port) input encUnary) :
    ComputableInPolyTime (fun a => twoLinks (sites a) (kind a) (level a) (site a) (useIndex a))
      input encLinks :=
  mapConst [0, 1] fun port _ =>
    edgeRecord_polyTime hSites (hKind.prod (hLevel.prod (const port))) hSite (hUse port)

private def pairedLinks (sites kind level flipLevel site : ℕ)
    (useIndex : Bool × ℕ → ℕ) : List IncidentData :=
  [(false, 0), (false, 1), (true, 0), (true, 1)].map fun p =>
    edgeRecord sites (kind, level, p.2) (pairAddress flipLevel p.1 site) (useIndex p)

private theorem pairedLinks_polyTime {α : Type} {input : α ↪ List Bool}
    {sites kind level flipLevel site : α → ℕ} {useIndex : α → Bool × ℕ → ℕ}
    (hSites : ComputableInPolyTime sites input encUnary)
    (hKind : ComputableInPolyTime kind input encUnary)
    (hLevel : ComputableInPolyTime level input encUnary)
    (hFlipLevel : ComputableInPolyTime flipLevel input encUnary)
    (hSite : ComputableInPolyTime site input encNat)
    (hUse : ∀ p, ComputableInPolyTime (fun a => useIndex a p) input encUnary) :
    ComputableInPolyTime
      (fun a => pairedLinks (sites a) (kind a) (level a) (flipLevel a) (site a) (useIndex a))
      input encLinks :=
  mapConst [(false, 0), (false, 1), (true, 0), (true, 1)] fun p _ =>
    edgeRecord_polyTime hSites (hKind.prod (hLevel.prod (const p.2)))
      (pairAddress_polyTime.comp (hFlipLevel.prod ((const p.1).prod hSite))) (hUse p)

private def predecessorRecords (i : VertexInput) : List IncidentData :=
  let (width, sites) := i.1
  let (t, y) := i.2
  let (kind, level, port) := t
  if kind = 1 then
    if 0 < width then twoLinks sites 0 0 y (fun _ => 0) else []
  else if kind = 2 then
    if 0 < level then
      let previous := level - 1
      pairedLinks sites 2 previous previous y (fun _ => 2 * (y.testBit previous).toNat + port)
    else [edgeRecord sites (1, 0, 0) y port]
  else
    let descent := if level + 1 < width then
      pairedLinks sites 0 (level + 1) level y (fun _ => 2 * (y.testBit level).toNat + port)
      else []
    let turn := if y.testBit level then twoLinks sites 2 level (flipAddress level y) (fun _ => 4 + port)
      else []
    descent ++ turn

private def successorRecords (i : VertexInput) : List IncidentData :=
  let (width, sites) := i.1
  let (t, y) := i.2
  let (kind, level, _) := t
  if kind = 1 then
    if 0 < width then twoLinks sites 2 0 y id else []
  else if kind = 2 then
    let ascent := if level + 1 < width then
      pairedLinks sites 2 (level + 1) level y (fun p => 2 * p.1.toNat + p.2)
      else []
    let turn := if y.testBit level then [] else
      twoLinks sites 0 level (flipAddress level y) (fun p => 4 + p)
    ascent ++ turn
  else
    if 0 < level then
      let previous := level - 1
      pairedLinks sites 0 previous previous y (fun p => 2 * p.1.toNat + p.2)
    else [edgeRecord sites (1, 0, 0) y 0]

private theorem predecessorRecords_polyTime :
    ComputableInPolyTime predecessorRecords encVertexInput encLinks := by
  let dims := fst encDimensions encVertex
  let width := dims.fst'
  let sites := dims.snd'
  let vertex := snd encDimensions encVertex
  let track := vertex.fst'
  let kind := track.fst'
  let level := track.snd'.fst'
  let port := track.snd'.snd'
  let site := vertex.snd'
  let previous := unary_sub' level (const 1)
  let next := unary_add' level (const 1)
  let bit := binary_testBit site level
  let usePrevious := unary_add'
    (unary_mul' (const 2) (bool_toUnary.comp (binary_testBit site previous))) port
  let useCurrent := unary_add' (unary_mul' (const 2) (bool_toUnary.comp bit)) port
  let descend := ite_decide (unary_lt' next width)
    (pairedLinks_polyTime sites (const 0) next level site (fun _ => useCurrent)) (const [])
  let turn := ComputableInPolyTime.ite bit
    (twoLinks_polyTime sites (const 2) level (flipAddress_polyTime.comp (level.prod site))
      (fun _ => unary_add' (const 4) port)) (const [])
  exact ite_decide (decide_eq' kind (const 1))
    (ite_decide (unary_lt' (const 0) width)
      (twoLinks_polyTime sites (const 0) (const 0) site (fun _ => const 0)) (const []))
    (ite_decide (decide_eq' kind (const 2))
      (ite_decide (unary_lt' (const 0) level)
        (pairedLinks_polyTime sites (const 2) previous previous site (fun _ => usePrevious))
        (cons' (edgeRecord_polyTime sites (const (1, 0, 0)) site port) (const [])))
      (listAppend' descend turn))

private theorem successorRecords_polyTime :
    ComputableInPolyTime successorRecords encVertexInput encLinks := by
  let dims := fst encDimensions encVertex
  let width := dims.fst'
  let sites := dims.snd'
  let vertex := snd encDimensions encVertex
  let track := vertex.fst'
  let kind := track.fst'
  let level := track.snd'.fst'
  let site := vertex.snd'
  let previous := unary_sub' level (const 1)
  let next := unary_add' level (const 1)
  let bit := binary_testBit site level
  have uses : ∀ p : Bool × ℕ, ComputableInPolyTime (fun _ : VertexInput => 2 * p.1.toNat + p.2)
      encVertexInput encUnary := fun p => const (2 * p.1.toNat + p.2)
  let ascend := ite_decide (unary_lt' next width)
    (pairedLinks_polyTime sites (const 2) next level site uses) (const [])
  let turn := ComputableInPolyTime.ite bit (const [])
    (twoLinks_polyTime sites (const 0) level (flipAddress_polyTime.comp (level.prod site))
      (fun p => const (4 + p)))
  exact ite_decide (decide_eq' kind (const 1))
    (ite_decide (unary_lt' (const 0) width)
      (twoLinks_polyTime sites (const 2) (const 0) site (fun p => const p)) (const []))
    (ite_decide (decide_eq' kind (const 2)) (listAppend' ascend turn)
      (ite_decide (unary_lt' (const 0) level)
        (pairedLinks_polyTime sites (const 0) previous previous site uses)
        (cons' (edgeRecord_polyTime sites (const (1, 0, 0)) site (const 0)) (const []))))

private theorem predecessorRecords_eq {q : ℕ} (v : Position q) :
    predecessorRecords ((bM q, siteCount q), vertexData v) =
      (predecessorTable v).map incidentData := by
  rcases v with ⟨track, y⟩
  cases track with
  | computation =>
    by_cases h : 0 < bM q <;>
      simp [predecessorRecords, predecessorTable, h, vertexData, trackData, twoPorts, twoLinks,
        incidentData, edgeRecord, vertexNumber, trackNumber, Position.number, Track.number]
  | outgoing r a =>
    by_cases h : 0 < r.val <;> cases hbit : y.val.testBit (r.val - 1) <;>
      simp [predecessorRecords, predecessorTable, h, hbit, vertexData, trackData, pairedLinks,
        twoPorts, fourPorts, incidentData, edgeRecord, vertexNumber, trackNumber, Position.number,
        Track.number, ← pairAddress_data, pairUse, halfOfBit, Nat.add_comm, Nat.add_left_comm]
  | incoming r a =>
    by_cases h : r.val + 1 < bM q <;> cases hbit : y.val.testBit r.val <;>
      simp [predecessorRecords, predecessorTable, h, hbit, vertexData, trackData, pairedLinks,
        twoPorts, fourPorts, twoLinks, incidentData, edgeRecord, vertexNumber, trackNumber, Position.number,
        Track.number, ← pairAddress_data, flipAddress, flipSite, pairUse, halfOfBit, turnUse,
        Nat.add_comm, Nat.add_left_comm]

private theorem successorRecords_eq {q : ℕ} (v : Position q) :
    successorRecords ((bM q, siteCount q), vertexData v) =
      (successorTable v).map incidentData := by
  rcases v with ⟨track, y⟩
  cases track with
  | computation =>
    by_cases h : 0 < bM q <;>
      simp [successorRecords, successorTable, h, vertexData, trackData, twoPorts, twoLinks,
        incidentData, edgeRecord, vertexNumber, trackNumber, Position.number, Track.number]
  | outgoing r a =>
    by_cases h : r.val + 1 < bM q <;> cases hbit : y.val.testBit r.val <;>
      simp [successorRecords, successorTable, h, hbit, vertexData, trackData, pairedLinks,
        twoPorts, fourPorts, twoLinks, incidentData, edgeRecord, vertexNumber, trackNumber, Position.number,
        Track.number, ← pairAddress_data, flipAddress, flipSite, pairUse, turnUse,
        Nat.add_comm, Nat.add_left_comm]
  | incoming r a =>
    by_cases h : 0 < r.val <;>
      simp [successorRecords, successorTable, h, vertexData, trackData, pairedLinks,
        twoPorts, fourPorts, incidentData, edgeRecord, vertexNumber, trackNumber, Position.number,
        Track.number, ← pairAddress_data, pairUse, Nat.add_comm, Nat.add_left_comm]

private def sortRecords (list : List IncidentData) : List IncidentData :=
  list.insertionSort (fun a b => a.1 ≤ b.1)

private theorem sortRecords_polyTime : ComputableInPolyTime sortRecords encLinks encLinks := by
  apply insertionSortWithInput id'
  let input := fst (encProd encLinks encIncident) encIncident
  let a := input.snd'.fst'
  let b := (snd (encProd encLinks encIncident) encIncident).fst'
  exact binary_le' a b

private theorem sortRecords_eq {q : ℕ} (xs : List (Incident q)) :
    sortRecords (xs.map incidentData) = (incidentOrder xs).map incidentData := by
  symm
  exact List.map_insertionSort
    (fun a b : Incident q => a.position.number.val ≤ b.position.number.val)
    (fun a b : IncidentData => a.1 ≤ b.1) incidentData xs (fun _ _ _ _ => Iff.rfl)

def predecessorData (i : VertexInput) : List IncidentData := sortRecords (predecessorRecords i)

theorem predecessorData_polyTime :
    ComputableInPolyTime predecessorData encVertexInput encLinks :=
  sortRecords_polyTime.comp predecessorRecords_polyTime

theorem predecessorData_eq {q : ℕ} (v : Position q) :
    predecessorData ((bM q, siteCount q), vertexData v) = (predecessors v).map incidentData := by
  unfold predecessorData predecessors
  rw [predecessorRecords_eq, sortRecords_eq]

def successorData (i : VertexInput) : List IncidentData := sortRecords (successorRecords i)

theorem successorData_polyTime : ComputableInPolyTime successorData encVertexInput encLinks :=
  sortRecords_polyTime.comp successorRecords_polyTime

theorem successorData_eq {q : ℕ} (v : Position q) :
    successorData ((bM q, siteCount q), vertexData v) = (successors v).map incidentData := by
  unfold successorData successors
  rw [successorRecords_eq, sortRecords_eq]

/-- The public predecessor list from a numbered vertex. The list preserves the
predecessor ordinal, with pairs of predecessor vertex number and use index. -/
def numberedPredecessors (p : Dimensions × ℕ) : List IncidentData :=
  predecessorData (p.1, vertexOfNumber p.1.2 p.2)

theorem numberedPredecessors_polyTime :
    ComputableInPolyTime numberedPredecessors (encProd encDimensions encUnary) encLinks := by
  let dims := fst encDimensions encUnary
  exact predecessorData_polyTime.comp
    (dims.prod (vertexOfNumber_polyTime.comp (dims.snd'.prod (snd encDimensions encUnary))))

theorem numberedPredecessors_eq {q : ℕ} (v : Position q) :
    numberedPredecessors ((bM q, siteCount q), v.number.val) =
      (predecessors v).map incidentData := by
  unfold numberedPredecessors
  rw [vertexOfNumber_data, predecessorData_eq]

end Obfuscation.Routing.NetworkTime

end
