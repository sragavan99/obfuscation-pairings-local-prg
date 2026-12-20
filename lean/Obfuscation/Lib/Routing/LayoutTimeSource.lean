module

public import Obfuscation.Lib.Routing.LayoutTimePorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.List`
(`mapWith`) and `Complexity.PolyTime.Nat.Div` (`unary_div'`), and Lean's
`Array.foldlM_toList`, `List.foldlM_cons` and `Option.bind_eq_some_iff`.
Checks the layout compiler's pass connecting computation sites to outgoing
level-zero ports.
-/

public section

namespace Obfuscation.Routing

open Obfuscation.Universal (DemandData encDemandData WireDemand WireDemand.asData)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def sourceWrite (dimensions : NetworkTime.Dimensions) (w : DemandData) : DemandData :=
  (w.1 / 2, framePortNumber (dimensions, 0, 0) w.1 true)

private theorem sourceWrite_polyTime : ComputableInPolyTime
    (fun p : NetworkTime.Dimensions × DemandData => sourceWrite p.1 p.2)
    (encProd NetworkTime.encDimensions encDemandData) encDemandData := by
  let hDimensions := fst NetworkTime.encDimensions encDemandData
  let hSource := (snd NetworkTime.encDimensions encDemandData).fst'
  let hContext := hDimensions.prod (const (encOut := encFramePoint) (0, 0))
  exact (unary_div' hSource (const 2)).prod
    (framePortNumber_polyTime.comp (hContext.prod (hSource.prod (const true))))

abbrev SourcePassInput := NetworkTime.Dimensions × PortTable × List DemandData

abbrev encSourcePass : SourcePassInput ↪ List Bool :=
  encProd NetworkTime.encDimensions (encProd encPortTable (encList encDemandData))

/-- Add the start of every request's route in compiler order. -/
def connectSourceData (p : SourcePassInput) : PortTable :=
  routeWrites (framePositionCount p.1, p.2.1, p.2.2.map (sourceWrite p.1))

theorem connectSourceData_polyTime : ComputableInPolyTime connectSourceData
    encSourcePass encPortTable := by
  let hDims := fst NetworkTime.encDimensions (encProd encPortTable (encList encDemandData))
  let hArgs := snd NetworkTime.encDimensions (encProd encPortTable (encList encDemandData))
  let hWrites := mapWith sourceWrite_polyTime hDims hArgs.snd'
  exact routeWrites_polyTime.comp ((framePositionCount_polyTime.comp hDims).prod
    (hArgs.fst'.prod hWrites))

private theorem computePosition_number {q site : ℕ} {p : Position q}
    (run : computePosition q site = some p) : p.number.val = site := by
  unfold computePosition at run
  split at run
  · cases run
    simp [Position.number, Track.number]
  · contradiction

private theorem sourceWrite_eq {q : ℕ} (hq : 0 < bM q) (w : WireDemand)
    (before after : PortRouting q) (run : connectSource hq before w = some after) :
    routeWrite (framePositionCount (bM q, siteCount q)) before.numbered
      (sourceWrite (bM q, siteCount q) w.asData) = after.numbered := by
  unfold connectSource at run
  obtain ⟨u, atSource, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨v, atPort, eq⟩ := Option.bind_eq_some_iff.mp run
  change some (before.connect u v) = some after at eq
  cases eq
  have first := computePosition_number atSource
  have second := framePortNumber_eq atPort
  change framePortNumber ((bM q, siteCount q), 0, 0) w.source true = v.number.val at second
  unfold sourceWrite
  change routeWrite (framePositionCount (bM q, siteCount q)) before.numbered
      (w.source / 2, framePortNumber ((bM q, siteCount q), 0, 0) w.source true) = _
  rw [← first, second]
  exact routeWrite_eq before u v

theorem connectSourceData_eq {q : ℕ} (hq : 0 < bM q) (wires : Array WireDemand)
    {before after : PortRouting q} (run : wires.foldlM (connectSource hq) before = some after) :
    connectSourceData ((bM q, siteCount q), before.numbered, wires.toList.map WireDemand.asData) =
      after.numbered := by
  have fold (ws : List WireDemand) (state : PortRouting q)
      (h : ws.foldlM (connectSource hq) state = some after) :
      ws.foldl (fun prev w => routeWrite (framePositionCount (bM q, siteCount q)) prev
        (sourceWrite (bM q, siteCount q) w.asData)) state.numbered = after.numbered := by
    induction ws generalizing state with
    | nil => exact congrArg PortRouting.numbered (Option.some.inj h)
    | cons w tail ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨next, step, remaining⟩ := Option.bind_eq_some_iff.mp h
      rw [List.foldl_cons, sourceWrite_eq hq w state next step]
      exact ih next remaining
  rw [← Array.foldlM_toList] at run
  simpa only [connectSourceData, routeWrites, List.foldl_map, List.map_map, Function.comp_def] using
    fold wires.toList before run

end Obfuscation.Routing

end
