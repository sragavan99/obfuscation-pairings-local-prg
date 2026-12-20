module

public import Obfuscation.Lib.Routing.LayoutTimeEmission
public import Obfuscation.Lib.Routing.LayoutTimeSource
public import Obfuscation.Lib.Routing.LayoutTimeStackBounds
import Obfuscation.Lib.Routing.SourceRouting

/-!
Outside Lean: the cslib-frontier multi-tape PolyTime composition and product
rules (`ComputableInPolyTime.comp`, `prod`, `fst`, `snd`), and Lean's
`Option.bind_eq_some_iff`.
Checks the end-to-end layout printer against the frozen routing compiler.
-/

public section

namespace Obfuscation.Routing

open Obfuscation.Universal (DemandData encDemandData WireDemand WireDemand.asData)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Parse the request, run the placement and numbered routing passes, and print both layouts. -/
def printLayoutData (p : ℕ × List Bool) : List Bool :=
  let dims := NetworkTime.dimensions p.1
  let code := readLayoutCode (dims.2, p.2)
  let demands := layoutDemandList (dims.2, code)
  let routed := routeFrameTable (dims, demands)
  emitLayoutWord (dims, code, connectSourceData (dims, routed, demands))

theorem printLayoutData_polyTime :
    ComputableInPolyTime printLayoutData (encProd encUnary encBits) encBits := by
  let hDims := NetworkTime.dimensions_polyTime.comp (fst encUnary encBits)
  let hRequest := snd encUnary encBits
  let hCode := readLayoutCode_polyTime.comp (hDims.snd'.prod hRequest)
  let hDemands := layoutDemandList_polyTime.comp (hDims.snd'.prod hCode)
  let hRouted := routeFrameTable_polyTime.comp (hDims.prod hDemands)
  let hSources := connectSourceData_polyTime.comp (hDims.prod (hRouted.prod hDemands))
  exact emitLayoutWord_polyTime.comp (hDims.prod (hCode.prod hSources))

theorem printLayoutData_eq {q n o : ℕ} (C : NormalCircuit n o) (positive : 0 < q)
    (formed : C.WellFormed) (enough : C.siteDemand ≤ siteCount q) :
    ∃ compiled, compile q C = some compiled ∧
      printLayoutData (M q, normalCircuitWord C) = compilationWord compiled := by
  have hq : 0 < bM q := by
    change 0 < 2 * q
    omega
  obtain ⟨plan, allocated⟩ := PlacementPlan.forCircuit C enough
  obtain ⟨cells, writeCells, placed⟩ := placementCells plan hq
  obtain ⟨assigned, assignReads, wires⟩ := plan.assign formed
  let requests := assigned.wires
  have placedRun : placeCircuit C plan.fits = some (cells, requests) := by
    rw [placeCircuit, allocated]
    simp only [ite_eq_right (Nat.not_lt.2 plan.enough), dite_eq_left plan.length]
    exact Option.bind_eq_some_iff.2 ⟨cells, writeCells, Option.bind_eq_some_iff.2 ⟨assigned, assignReads, rfl⟩⟩
  have valid : ForwardDemands (siteCount q) requests.toList := wires.symm ▸ plan.forward formed
  obtain ⟨routed, routing, runFrame, runSource, routes⟩ := routeDemands_spec hq requests valid
  obtain ⟨selected, complete, runWrite, built⟩ :=
    writeLayout_spec cells routing placed.size routes.candidate
  let work := routing.wordWork + 512 * ((positions q).length + requests.size + C.size + siteCount q)
  let compiled : Compilation q n o := ⟨⟨readCell selected, outputPosition plan.fits⟩,
    ⟨readCell complete, outputPosition plan.fits⟩, work⟩
  refine ⟨compiled, ?_, ?_⟩
  · rw [compile, dite_eq_left hq, dite_eq_left plan.fits]
    refine Option.bind_eq_some_iff.2 ⟨(cells, requests), placedRun, ?_⟩
    change (if forwardMatching (siteCount q) requests then _ else none) = _
    rw [ite_eq_left ((forwardMatching_iff requests).2 valid)]
    exact Option.bind_eq_some_iff.2 ⟨routed, runFrame, Option.bind_eq_some_iff.2
      ⟨routing, runSource, Option.bind_eq_some_iff.2 ⟨(selected, complete), runWrite, rfl⟩⟩⟩
  · have hWires : C.wireCount ≤ siteCount q := by
      have h := enough
      unfold NormalCircuit.siteDemand at h
      omega
    have hDecoded := readLayoutCode_spec formed hWires
    have hDemand := layoutDemandList_eq formed enough placedRun
    unfold printLayoutData
    rw [NetworkTime.dimensions_eq]
    dsimp only
    rw [hDecoded, hDemand, routeFrameTable_eq runFrame, connectSourceData_eq hq _ runSource]
    exact emitLayoutWord_eq positive allocated placed
      (compiled := compiled) (fun v => (built v).1) (fun v => (built v).2) rfl rfl

end Obfuscation.Routing

end
