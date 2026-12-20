module

public import Obfuscation.Lib.Routing.LayoutTimeInput
public import Obfuscation.Lib.Routing.PlacementCorrect
public import Obfuscation.Lib.Univ.NormalizationAgreement
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-!
Outside Lean: cslib-frontier's `Complexity.PolyTime.List` and `Captured`
(`mapWith`, `flatMapWith`, `zipIdx`, `listGetDWithInput`), and Lean's
`List.getElem_zipIdx`, `List.getElem_finRange` and `Array.getElem_toList`, and
Mathlib's `Data.List.GetD` (`List.getD_eq_getElem`).

This file checks the occurrence counts, allocation, and ordered wire requests
for the routing layout printer.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def layoutSourceCount (code : NormalLayoutCode) : ℕ := code.1.length + 2

def layoutWireCount (code : NormalLayoutCode) : ℕ := layoutSourceCount code + code.2.1.length

def layoutCodeReads (code : NormalLayoutCode) : List ℕ :=
  code.2.1.flatMap Prod.fst ++ code.2.2

theorem layoutSourceCount_polyTime :
    ComputableInPolyTime layoutSourceCount encUnaryLayoutCode encUnary :=
  unary_add' (length_list' (fst (encList encNat)
    (encProd (encList encUnaryGateData) (encList encUnary)))) (const 2)

theorem layoutWireCount_polyTime :
    ComputableInPolyTime layoutWireCount encUnaryLayoutCode encUnary := by
  let hGates := fst (encList encUnaryGateData) (encList encUnary)
  let hTail := snd (encList encNat) (encProd (encList encUnaryGateData) (encList encUnary))
  exact unary_add' layoutSourceCount_polyTime (length_list' (hGates.comp hTail))

theorem layoutCodeReads_polyTime :
    ComputableInPolyTime layoutCodeReads encUnaryLayoutCode (encList encUnary) := by
  let h := snd (encList encNat) (encProd (encList encUnaryGateData) (encList encUnary))
  let hArgs := fst (encList encUnary) encBits
  exact listAppend' (flatMapWith (hArgs.comp (snd encBool encUnaryGateData))
    (const false) h.fst') h.snd'

def layoutFanout (code : NormalLayoutCode) : List ℕ :=
  (List.range (layoutWireCount code)).map (countUses (layoutCodeReads code))

theorem layoutFanout_polyTime :
    ComputableInPolyTime layoutFanout encUnaryLayoutCode (encList encUnary) :=
  mapWith countUses_polyTime layoutCodeReads_polyTime (range.comp layoutWireCount_polyTime)

theorem layoutFanout_eq {N o : ℕ} (C : NormalCircuit N o) :
    layoutFanout C.asData = C.demands.toList := by
  have hCount : layoutWireCount C.asData = C.wireCount := by
    simp [layoutWireCount, layoutSourceCount, NormalCircuit.asData,
      NormalCircuit.wireCount, NormalCircuit.sourceCount]
  have hReads : layoutCodeReads C.asData = C.reads := by
    simp [layoutCodeReads, NormalCircuit.asData, NormalCircuit.reads, List.flatMap_map,
      NormalGate.asData]
  rw [layoutFanout, hCount, hReads]
  apply List.ext_getElem
  · simp [C.demands_size]
  · intro i hi hj
    have hb : i < C.wireCount := by simpa using hi
    rw [List.getElem_map, List.getElem_range]
    have hd := C.demands_read hb
    have he : i < C.demands.size := by simpa [C.demands_size] using hb
    simpa [countUses, Array.getD_eq_getD_getElem?, he] using hd.symm

def layoutSources (code : NormalLayoutCode) : List SourceSiteData :=
  (allocateSitesList (layoutSourceCount code) (layoutFanout code)).2

theorem layoutSources_polyTime :
    ComputableInPolyTime layoutSources encUnaryLayoutCode (encList encSourceSiteData) :=
  (allocateSitesList_polyTime.comp (layoutSourceCount_polyTime.prod layoutFanout_polyTime)).snd'

theorem layoutSources_eq {q N o : ℕ} {C : NormalCircuit N o} {plan : PlacementPlan q C}
    (allocated : allocateSites C.sourceCount C.demands = (plan.occupied, plan.locations)) :
    layoutSources C.asData = plan.locations.toList.map SourceSites.asData := by
  have hCount : layoutSourceCount C.asData = C.sourceCount := by
    simp [layoutSourceCount, NormalCircuit.asData, NormalCircuit.sourceCount]
  rw [layoutSources, hCount, layoutFanout_eq, allocateSitesList_eq, allocated]

def layoutRoot (sites : List SourceSiteData) (w : ℕ) : ℕ :=
  (sites.getD w (0, 0, 0)).1

theorem layoutRoot_polyTime : ComputableInPolyTime
    (fun p : List SourceSiteData × ℕ => layoutRoot p.1 p.2)
    (encProd (encList encSourceSiteData) encUnary) encUnary :=
  (listGetDWithInput (fst (encList encSourceSiteData) encUnary)
    (snd (encList encSourceSiteData) encUnary) (0, 0, 0)).fst'

theorem layoutRoot_eq {q N o : ℕ} {C : NormalCircuit N o} {plan : PlacementPlan q C}
    (i : Fin C.wireCount) :
    layoutRoot (plan.locations.toList.map SourceSites.asData) i.val = (plan.location i).root := by
  have bound : i.val < (plan.locations.toList.map SourceSites.asData).length := by
    simpa only [List.length_map, Array.length_toList, plan.length] using i.isLt
  rw [layoutRoot, List.getD_eq_getElem _ _ bound]
  simp [SourceSites.asData]

/-- Use the compact gate ordinals for reads, retaining every repeated argument. -/
def layoutGateRequests (n : ℕ) (sources : List SourceSiteData) (gates : List NormalGateData) :
    List DemandData :=
  gates.zipIdx.flatMap fun (gate, i) =>
    let root := layoutRoot sources (n + i)
    gate.1.zipIdx.map fun (source, port) => (source, 2 * root + port)

abbrev encLayoutGates : (ℕ × List SourceSiteData × List NormalGateData) ↪ List Bool :=
  encProd encUnary (encProd (encList encSourceSiteData) (encList encUnaryGateData))

theorem layoutGateRequests_polyTime : ComputableInPolyTime
    (fun p : ℕ × List SourceSiteData × List NormalGateData => layoutGateRequests p.1 p.2.1 p.2.2)
    encLayoutGates (encList encDemandData) := by
  let eItem := encProd encUnaryGateData encUnary
  let h := fst encLayoutGates eItem
  let hItem := snd encLayoutGates eItem
  let hRoot := layoutRoot_polyTime.comp (h.snd'.fst'.prod (unary_add' h.fst' hItem.snd'))
  let hArgs := (zipIdx encUnary).comp hItem.fst'.fst'
  let hSite := fst encUnary encDemandData
  let hArg := snd encUnary encDemandData
  let hRead := hArg.fst'.prod (unary_add' (unary_mul' (const 2) hSite) hArg.snd')
  exact flatMapWith (mapWith hRead hRoot hArgs) id'
    ((zipIdx encUnaryGateData).comp (snd
      (encList encSourceSiteData) (encList encUnaryGateData) |>.comp
      (snd encUnary (encProd (encList encSourceSiteData) (encList encUnaryGateData)))))

abbrev encPlacementInput : (ℕ × NormalLayoutCode) ↪ List Bool :=
  encProd encUnary encUnaryLayoutCode

def layoutRequests (s : ℕ) (code : NormalLayoutCode) (sources : List SourceSiteData) : List DemandData :=
  layoutGateRequests (layoutSourceCount code) sources code.2.1 ++ outputRequests s code.2.2

theorem layoutRequests_polyTime : ComputableInPolyTime
    (fun p : (ℕ × NormalLayoutCode) × List SourceSiteData =>
      layoutRequests p.1.1 p.1.2 p.2)
    (encProd encPlacementInput (encList encSourceSiteData)) (encList encDemandData) := by
  let p := fst encPlacementInput (encList encSourceSiteData)
  let hSources := snd encPlacementInput (encList encSourceSiteData)
  let hGates := layoutGateRequests_polyTime.comp
    ((layoutSourceCount_polyTime.comp p.snd').prod (hSources.prod p.snd'.snd'.fst'))
  let hOutputs := outputRequests_polyTime.comp (p.fst'.prod p.snd'.snd'.snd')
  exact listAppend' hGates hOutputs

/-- Return the copy links followed by the wires for gates and outputs, in compiler order. -/
def layoutDemandList (p : ℕ × NormalLayoutCode) : List DemandData :=
  let sources := layoutSources p.2
  copyDemandsData sources ++ assignDemandSlots sources (layoutRequests p.1 p.2 sources)

theorem layoutDemandList_polyTime :
    ComputableInPolyTime layoutDemandList encPlacementInput (encList encDemandData) := by
  let hSources := layoutSources_polyTime.comp (snd encUnary encUnaryLayoutCode)
  let hRequests := layoutRequests_polyTime.comp (id'.prod hSources)
  exact listAppend' (copyDemandsData_polyTime.comp hSources)
    (assignDemandSlots_polyTime.comp (hSources.prod hRequests))

theorem layoutRequests_eq {q N o : ℕ} {C : NormalCircuit N o} (plan : PlacementPlan q C) :
    layoutRequests (siteCount q) C.asData (plan.locations.toList.map SourceSites.asData) =
      plan.reads := by
  have source (i : Fin C.sourceCount) :
      (placementRoot C plan.location (i.castLE (Nat.le_add_right _ _))).reads = [] := by
    by_cases h : i.val < C.inputs.size
    · rw [placementRoot_input _ _ _ h]
      rfl
    · rw [placementRoot_const _ _ _ (Nat.le_of_not_lt h) i.isLt]
      rfl
  have copies :
      ((List.finRange C.wireCount).flatMap fun i =>
        (List.range (plan.location i).copyCount).map
          (fun j => (⟨(plan.location i).firstCopy + j, .copy⟩ : PlacementNode N))).flatMap
            PlacementNode.reads = [] := by
    simp [List.flatMap_assoc, List.flatMap_map, PlacementNode.reads]
  have gates :
      (C.gates.toList.map NormalGate.asData).zipIdx =
        (List.finRange C.gates.size).map fun i => (C.gates[i].asData, i.val) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_zipIdx]
  have outputs :
      (List.ofFn C.output).zipIdx = (List.finRange o).map fun i => (C.output i, i.val) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_zipIdx]
  change layoutRequests (siteCount q) C.asData (plan.locations.toList.map SourceSites.asData) =
    (placementNodes C plan.location plan.fits).flatMap PlacementNode.reads
  simp only [placementNodes, List.flatMap_append, copies, List.append_nil, List.flatMap_map,
    source, List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl), List.nil_append, placementRoot_gate,
    layoutRequests, layoutGateRequests, NormalCircuit.asData, layoutSourceCount,
    List.length_map, Array.length_toList, outputRequests, List.length_ofFn, gates, outputs,
    List.map_map, Function.comp_def]
  congr 1
  · apply List.flatMap_congr
    intro i _
    have root := layoutRoot_eq (i.natAdd C.sourceCount) (plan := plan)
    change layoutRoot (plan.locations.toList.map SourceSites.asData) (C.sourceCount + i.val) = _ at root
    rw [← NormalCircuit.sourceCount, root]
    rfl
  · simp only [PlacementNode.reads, outputPosition, ← List.map_eq_flatMap]

private theorem sourceData_getD (sources : Array SourceSites) {i : ℕ} (hi : i < sources.size) :
    (sources.toList.map SourceSites.asData).getD i (0, 0, 0) = sources[i].asData := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, Array.getElem_toList]

-- Array agreement for the same assignment loop used by Universal.normalizeProgramCode_eq.
private theorem layoutAssignment_eq (sources : Array SourceSites) (copies : Array WireDemand)
    (requests : List DemandData) {result : DemandAssignment}
    (h : requests.foldlM (fun a r => a.add sources r.1 r.2)
      ⟨Array.replicate sources.size 0, copies⟩ = some result) :
    result.usedSlots.size = sources.size ∧
      (∀ i < sources.size, result.usedSlots[i]? = some ((requests.map Prod.fst).count i)) ∧
      result.wires.toList.map WireDemand.asData = copies.toList.map WireDemand.asData ++
        assignDemandSlots (sources.toList.map SourceSites.asData) requests := by
  induction requests using List.reverseRecOn generalizing result with
  | nil =>
    cases h
    exact ⟨by simp, fun i hi => by simp [hi], by simp [assignDemandSlots]⟩
  | append_singleton earlier r ih =>
    rw [List.foldlM_append] at h
    cases hEarlier : earlier.foldlM (fun (a : DemandAssignment) r => a.add sources r.1 r.2)
        ⟨Array.replicate sources.size 0, copies⟩ with
    | none => simp [hEarlier] at h
    | some mid =>
      have hAdd : mid.add sources r.1 r.2 = some result := by simpa [hEarlier] using h
      obtain ⟨hSize, hCounts, hWires⟩ := ih hEarlier
      have hSrc : r.1 < sources.size := by
        by_contra hn
        simp [DemandAssignment.add, Array.getElem?_eq_none (Nat.le_of_not_gt hn)] at hAdd
      have hFound := Array.getElem?_eq_getElem hSrc
      have hUsed := hCounts r.1 hSrc
      let ordinal := (earlier.map Prod.fst).count r.1
      let demand : WireDemand := ⟨sources[r.1].slotForDemand ordinal, r.2⟩
      have hResult : result = ⟨mid.usedSlots.setIfInBounds r.1 (ordinal + 1),
          mid.wires.push demand⟩ := by
        unfold DemandAssignment.add at hAdd
        rw [hFound, hUsed] at hAdd
        exact (Option.some.inj hAdd).symm
      subst result
      refine ⟨by simp [hSize], ?_, ?_⟩
      · intro i hi
        by_cases he : i = r.1
        · subst i
          rw [Array.getElem?_setIfInBounds_self_of_lt (by rwa [hSize]), List.map_append,
            List.count_append]
          simp [ordinal]
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm he), hCounts i hi, List.map_append, List.count_append]
          simp [Ne.symm he]
      · rw [assignDemandSlots_snoc, sourceData_getD sources hSrc, sourceSlotData_eq]
        simp only [Array.toList_push, List.map_append, hWires, List.map_singleton, List.append_assoc]
        rfl

theorem layoutDemandList_eq {q N o : ℕ} {C : NormalCircuit N o}
    (formed : C.WellFormed) (enough : C.siteDemand ≤ siteCount q)
    {fits : o ≤ siteCount q} {cells : CellArray q N} {requests : Array WireDemand}
    (run : placeCircuit C fits = some (cells, requests)) :
    layoutDemandList (siteCount q, C.asData) = requests.toList.map WireDemand.asData := by
  obtain ⟨plan, allocated⟩ := PlacementPlan.forCircuit C enough
  obtain ⟨assignment, assigned, _⟩ := plan.assign formed
  have assigned' := (layoutAssignment_eq plan.locations
    (plan.locations.flatMap SourceSites.copyWires) plan.reads (result := assignment) assigned).2.2
  unfold placeCircuit at run
  rw [allocated] at run
  simp only [ite_eq_right (Nat.not_lt.2 plan.enough), dite_eq_left plan.length] at run
  obtain ⟨placed, _, run⟩ := Option.bind_eq_some_iff.1 run
  change (plan.reads.foldlM (fun state (source, target) => state.add plan.locations source target)
    plan.initial >>= _) = some (cells, requests) at run
  rw [assigned] at run
  cases run
  simp only [layoutDemandList, layoutSources_eq allocated,
    layoutRequests_eq plan, copyDemandsData_eq]
  exact assigned'.symm

end Obfuscation.Routing

end
