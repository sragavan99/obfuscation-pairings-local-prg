module

public import Obfuscation.Lib.Routing.NetworkTimeEdges
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.List`
(`mapWith`, `mapConst`, `flatMapWith`, `flatMapConst`, `listReverse`, `cons'`,
`listAppend'`), `.List.Range` (`range_binary`), `.Nat.Binary`
(`binary_two_pow`, `binary_min_unary'`, `binary_add'`),
`.Nat.BinaryDiv` (`binary_mod'`), `.Nat.Eq` (`decide_eq'`),
`.Plain` (`encoding_comp`), `Internal.EqualityPrimitives` (`decide_eq'`, `beq`),
`Internal.PolyTimePrimitives` (`ite`, `ite_decide`, `bool_and'`) and
`Internal.PolyTimeNatFrontends` (`unary_to_binary`).
Uses Lean's `List.ext_getElem`, `List.map_flatMap`, `List.flatMap_map`,
`List.map_reverse`, `Nat.pow_le_pow_right` and `Int.natAbs_neg`.

Prints the full routing network word, including the bounded incident tables, the
signed block keys and the exact public endpoint traversal.
-/

public section

namespace Obfuscation.Routing.NetworkTime

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.finRange]

private def trackList (width : ℕ) : List TrackData :=
  (1, 0, 0) :: (List.range width).flatMap fun r => [(2, r, 0), (2, r, 1), (0, r, 0), (0, r, 1)]

private theorem trackList_polyTime :
    ComputableInPolyTime trackList encUnary (encList encTrackData) := by
  have entries :
      ComputableInPolyTime (fun p : Bool × ℕ => [(2, p.2, 0), (2, p.2, 1), (0, p.2, 0), (0, p.2, 1)])
        (encProd encBool encUnary) (encList encTrackData) := by
    let level := snd encBool encUnary
    exact cons' ((const 2).prod (level.prod (const 0)))
      (cons' ((const 2).prod (level.prod (const 1)))
        (cons' ((const 0).prod (level.prod (const 0)))
          (cons' ((const 0).prod (level.prod (const 1))) (const []))))
  exact cons' (const (1, 0, 0)) (flatMapWith entries (const false) range)

private theorem trackList_eq (q : ℕ) : trackList (bM q) = (tracks q).map trackData := by
  unfold trackList tracks
  rw [← finRange_values, List.flatMap_map]
  simp only [List.map_cons, List.map_flatMap, trackData, List.map_nil]
  rfl

private def vertices (d : Dimensions) : List Vertex :=
  (trackList d.1).flatMap fun track => (List.range d.2).map fun y => (track, y)

private theorem vertices_polyTime : ComputableInPolyTime vertices encDimensions (encList encVertex) := by
  have group :
      ComputableInPolyTime (fun p : ℕ × TrackData => (List.range p.1).map fun y => (p.2, y))
        (encProd encUnary encTrackData) (encList encVertex) :=
    mapWith id' (snd encUnary encTrackData)
      (range_binary.comp (fst encUnary encTrackData))
  exact flatMapWith group (snd encUnary encUnary) (trackList_polyTime.comp (fst encUnary encUnary))

private theorem vertices_eq (q : ℕ) :
    vertices (bM q, siteCount q) = (positions q).map vertexData := by
  unfold vertices positions
  simp only [trackList_eq, ← finRange_values (siteCount q), List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, vertexData]

/-- Enumerate a single block only when the current site is its requested endpoint.
The cap makes this procedure polynomial on every unary site budget, and the
cap is inactive on a routing instance. -/
private def endpointVertices (sites : ℕ) (upper : Bool) (level y : ℕ) : List Vertex :=
  let endpoint := if upper then blockHigh level y else blockLow level y
  if endpoint = y then
    let kind := if upper then 2 else 0
    [0, 1].flatMap fun port =>
      (List.range (min sites (2 ^ level))).map fun i =>
        ((kind, level, port), (blockLow level y + i) % sites)
  else []

private theorem endpointVertices_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × Bool × ℕ) × ℕ => endpointVertices p.1.1 p.1.2.1 p.2 p.1.2.2)
      (encProd (encProd encUnary (encProd encBool encNat)) encUnary) (encList encVertex) := by
  let encContext := encProd encUnary (encProd encBool encNat)
  let encInput := encProd encContext encUnary
  let context := fst encContext encUnary
  let sites := context.fst'
  let upper := context.snd'.fst'
  let site := context.snd'.snd'
  let level := snd encContext encUnary
  let address := level.prod site
  let low := blockLow_polyTime.comp address
  let high := blockHigh_polyTime.comp address
  let endpoint := ComputableInPolyTime.ite upper high low
  let kind := ComputableInPolyTime.ite (encMid := encUnary) upper (const 2) (const 0)
  let cap := binary_min_unary' sites (binary_two_pow.comp level)
  have body (port : ℕ) :
      ComputableInPolyTime (fun p : (ℕ × Bool × ℕ) × ℕ =>
        (List.range (min p.1.1 (2 ^ p.2))).map fun i =>
          ((if p.1.2.1 then 2 else 0, p.2, port),
            (blockLow p.2 p.1.2.2 + i) % p.1.1)) encInput
        (encList encVertex) := by
    exact mapWith
      (f := fun p : ((ℕ × Bool × ℕ) × ℕ) × ℕ =>
        ((if p.1.1.2.1 then 2 else 0, p.1.2, port),
          (blockLow p.1.2 p.1.1.2.2 + p.2) % p.1.1.1))
      (let inp := fst encInput encNat
       ((kind.comp inp).prod ((level.comp inp).prod (const port))).prod
         (binary_mod' (binary_add' (low.comp inp) (snd encInput encNat))
           (unary_to_binary.comp (sites.comp inp))))
      id' (range_binary.comp cap)
  exact ite_decide (decide_eq' endpoint site) (flatMapConst [0, 1] fun p _ => body p) (const [])

private def atEndpoint (d : Dimensions) (y : ℕ) : List Vertex :=
  let incoming := (List.range d.1).reverse.flatMap fun r => endpointVertices d.2 false r y
  let outgoing := (List.range d.1).flatMap fun r => endpointVertices d.2 true r y
  incoming ++ [((1, 0, 0), y)] ++ outgoing

private theorem atEndpoint_polyTime :
    ComputableInPolyTime (fun p : Dimensions × ℕ => atEndpoint p.1 p.2)
      (encProd encDimensions encNat) (encList encVertex) := by
  let e := encProd encDimensions encNat
  let dims := fst encDimensions encNat
  let site := snd encDimensions encNat
  let levels := range.comp dims.fst'
  let descending := (listReverse encUnary).comp levels
  have side (upper : Bool) :
      ComputableInPolyTime (fun p : (Dimensions × ℕ) × ℕ =>
        endpointVertices p.1.1.2 upper p.2 p.1.2) (encProd e encUnary) (encList encVertex) :=
    let p := fst e encUnary
    endpointVertices_polyTime.comp
      (((dims.snd'.comp p).prod ((const upper).prod (site.comp p))).prod (snd e encUnary))
  exact listAppend' (listAppend' (flatMapWith (side false) id' descending)
    (cons' ((const (1, 0, 0)).prod site) (const []))) (flatMapWith (side true) id' levels)

private def orderedVertices (d : Dimensions) : List Vertex :=
  (List.range d.2).flatMap fun y => atEndpoint d y

private theorem orderedVertices_polyTime :
    ComputableInPolyTime orderedVertices encDimensions (encList encVertex) :=
  flatMapWith atEndpoint_polyTime id' (range_binary.comp (snd encUnary encUnary))

private theorem endpointVertices_eq {q : ℕ} (upper : Bool) (r : Fin (bM q)) (y : Site q) :
    endpointVertices (siteCount q) upper r.val y.val =
      (if (if upper then blockHigh r.val y.val else blockLow r.val y.val) = y.val then
        let track (p : Port) := if upper then Track.outgoing r p else Track.incoming r p
        (blockSites r y).map (Position.mk (track 0)) ++ (blockSites r y).map (Position.mk (track 1))
       else []).map vertexData := by
  have bound : 2 ^ r.val ≤ siteCount q := Nat.pow_le_pow_right (by decide) r.isLt.le
  cases upper with
  | false =>
    by_cases h : blockLow r.val y.val = y.val <;>
      simp [endpointVertices, Nat.min_eq_right bound, h, blockSites, vertexData, trackData,
        List.map_map, Function.comp_def]
  | true =>
    by_cases h : blockHigh r.val y.val = y.val <;>
      simp [endpointVertices, Nat.min_eq_right bound, h, blockSites, vertexData, trackData,
        List.map_map, Function.comp_def]

private theorem atEndpoint_eq {q : ℕ} (y : Site q) :
    atEndpoint (bM q, siteCount q) y.val =
      (let levels := List.finRange (bM q)
       let incoming := levels.reverse.flatMap fun (r : Fin (bM q)) =>
        if blockLow r.val y.val = y.val then
          (blockSites r y).map (Position.mk (.incoming r 0)) ++
            (blockSites r y).map (Position.mk (.incoming r 1))
        else []
       let outgoing := levels.flatMap fun (r : Fin (bM q)) =>
        if blockHigh r.val y.val = y.val then
          (blockSites r y).map (Position.mk (.outgoing r 0)) ++
            (blockSites r y).map (Position.mk (.outgoing r 1))
        else []
       incoming ++ [Position.mk .computation y] ++ outgoing).map vertexData := by
  unfold atEndpoint
  simp only [← finRange_values (bM q), ← List.map_reverse, List.flatMap_map,
    List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    endpointVertices_eq, Bool.false_eq_true, ite_false, ite_true]
  rfl

private theorem orderedVertices_eq (q : ℕ) :
    orderedVertices (bM q, siteCount q) = (orderedPositions q).map vertexData := by
  unfold orderedVertices orderedPositions
  simp only [← finRange_values (siteCount q), List.flatMap_map, List.map_flatMap, atEndpoint_eq]

private abbrev BlockKeyData := ℕ × ℕ × Bool × ℕ

private abbrev encBlockKeyData : BlockKeyData ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encBool encNat))

private def blockKeyData (v : Vertex) : BlockKeyData :=
  let (t, y) := v
  let (kind, level, _) := t
  let address := if kind = 1 then y else if kind = 2 then blockHigh level y else blockLow level y
  (address, kind, kind == 0 && 0 < level, level)

private theorem blockKeyData_polyTime : ComputableInPolyTime blockKeyData encVertex encBlockKeyData := by
  let track := fst encTrackData encNat
  let kind := track.fst'
  let level := track.snd'.fst'
  let site := snd encTrackData encNat
  let address := ite_decide (decide_eq' kind (const 1)) site
    (ite_decide (decide_eq' kind (const 2)) (blockHigh_polyTime.comp (level.prod site))
      (blockLow_polyTime.comp (level.prod site)))
  let negative := bool_and' (beq kind (const 0)) (unary_lt' (const 0) level)
  exact address.prod ((unary_to_binary.comp kind).prod
    (negative.prod (unary_to_binary.comp level)))

private theorem blockKeyData_eq {q : ℕ} (v : Position q) :
    blockKeyData (vertexData v) =
      (v.blockKey.1, v.blockKey.2.1, decide (v.blockKey.2.2 < 0), v.blockKey.2.2.natAbs) := by
  rcases v with ⟨t, y⟩
  cases t with
  | computation => rfl
  | outgoing level port =>
    have h : ¬ (level.val : ℤ) < 0 := not_lt_of_ge (Int.natCast_nonneg level.val)
    simp [blockKeyData, vertexData, trackData, Position.blockKey, h]
  | incoming level port =>
    by_cases h : 0 < level.val <;> simp [blockKeyData, vertexData, trackData, Position.blockKey, h]

private abbrev RecordData := ℕ × BlockKeyData × List IncidentData × List IncidentData

private abbrev encRecord : RecordData ↪ List Bool :=
  encProd encNat (encProd encBlockKeyData (encProd encLinks encLinks))

private def networkRecord (i : VertexInput) : RecordData :=
  (vertexNumber i.1.2 i.2, blockKeyData i.2, predecessorData i, successorData i)

private theorem networkRecord_polyTime : ComputableInPolyTime networkRecord encVertexInput encRecord := by
  let sites := (fst encDimensions encVertex).snd'
  let vertex := snd encDimensions encVertex
  exact (vertexNumber_polyTime.comp (sites.prod vertex)).prod
    ((blockKeyData_polyTime.comp vertex).prod (predecessorData_polyTime.prod successorData_polyTime))

private theorem networkRecord_eq {q : ℕ} (v : Position q) :
    networkRecord ((bM q, siteCount q), vertexData v) =
      (v.number.val, (v.blockKey.1, v.blockKey.2.1, decide (v.blockKey.2.2 < 0), v.blockKey.2.2.natAbs),
        (predecessors v).map incidentData, (successors v).map incidentData) := by
  simp only [networkRecord, vertexNumber_data, blockKeyData_eq, predecessorData_eq, successorData_eq]

private abbrev encNetwork : (List RecordData × List ℕ) ↪ List Bool :=
  encProd (encList encRecord) (encList encNat)

/-- The unary side length funds a square site range. The printer applies to every side length and agrees with `networkWord` at powers of two. -/
def generateNetwork (side : ℕ) : List Bool :=
  let d := dimensions side
  encNetwork ((vertices d).map fun v => networkRecord (d, v),
    (orderedVertices d).map (vertexNumber d.2))

theorem generateNetwork_polyTime : ComputableInPolyTime generateNetwork encUnary encBits := by
  let d := dimensions_polyTime
  exact encoding_comp ((mapWith networkRecord_polyTime d (vertices_polyTime.comp d)).prod
    (mapWith vertexNumber_polyTime d.snd' (orderedVertices_polyTime.comp d)))

theorem generateNetwork_eq (q : ℕ) : generateNetwork (M q) = networkWord q := by
  unfold generateNetwork networkWord
  simp only [dimensions_eq, vertices_eq, orderedVertices_eq, List.map_map, Function.comp_def,
    networkRecord_eq, vertexNumber_data]
  rfl

end Obfuscation.Routing.NetworkTime

end
