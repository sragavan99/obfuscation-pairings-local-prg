module

public import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
public import Obfuscation.Lib.Routing.LayoutTimePlacement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.List`
(`range`, `mapWith`, `flatMapWith`, `listAppend'`, `findWith`),
`.Captured` (`listGetDWithInput`), `.Nat` (`unary_lt'`, `unary_sub'`, `unary_add'`)
and `Internal.PolyTimeOptionPrimitives` (`optionElimWithInput`).
Uses `Mathlib.Data.List.GetD` (`List.getD_eq_getElem`) and Lean's
`List.find?_eq_none`, `List.find?_some`, `List.mem_of_find?_eq_some`
and `Array.getElem_toList`.

Reconstructs the materialized computation cells from the placement plan and
original input labels. Port vertices without a routed predecessor use zero.
-/

public section

namespace Obfuscation.Routing

open Obfuscation.Universal (SourceSiteData encSourceSiteData SourceSites allocateSites)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def gateDataOfNormalGate (gate : NormalGateData) : LayoutCellData :=
  gateCellData (List.range gate.1.length) gate.2

private theorem gateDataOfNormalGate_polyTime :
    ComputableInPolyTime gateDataOfNormalGate encUnaryGateData encLayoutCellData := by
  let args := fst (encList encUnary) encBits
  exact (const 3).prod ((const 0).prod
    ((range.comp (length_list' args)).prod (snd (encList encUnary) encBits)))

private def opLayoutData {N : ℕ} : PlacementOp N → LayoutCellData
  | .input i => inputCellData i.val
  | .const bit => constCellData bit
  | .compute g => gateDataOfNormalGate g.asData
  | .copy | .output _ => copyCellData 0

private theorem prefixCellData_eq {q N k : ℕ} {v : Position q}
    {bounded : k ≤ 6} {table : (Fin k → Bool) → Bool} {cell : Cell N v}
    (built : (Gate.fromPrefix v k bounded table).map Cell.gate = some cell) :
    cell.asLayoutData = gateCellData (List.range k)
      ((List.range (2 ^ k)).map fun r => table fun i => r.testBit i.val) := by
  unfold Gate.fromPrefix at built
  split at built
  · simp only [Option.map_some, Option.some.injEq] at built
    subst cell
    simp only [Cell.asLayoutData, Fin.val_castLE, ofFn_val_eq_range]
  · simp at built

private theorem opLayoutData_eq {q N : ℕ} {v : Position q} {op : PlacementOp N} {cell : Cell N v}
    (built : op.cell v = some cell) : opLayoutData op = cell.asLayoutData := by
  cases op with
  | input i =>
    obtain rfl : Cell.input i = cell := Option.some.inj built
    rfl
  | const bit =>
    obtain rfl : Cell.const bit = cell := Option.some.inj built
    rfl
  | compute gate =>
    cases gate with
    | unary w f =>
      have h := prefixCellData_eq (v := v) (k := 1) (table := fun args => f (args 0)) built
      rw [h]
      rfl
    | binary u w f =>
      have h := prefixCellData_eq (v := v) (k := 2) (table := fun args => f (args 0) (args 1)) built
      rw [h]
      rfl
  | copy =>
    have h := prefixCellData_eq (v := v) (k := 1) (table := fun args => args 0) built
    rw [h]
    rfl
  | output u =>
    have h := prefixCellData_eq (v := v) (k := 1) (table := fun args => args 0) built
    rw [h]
    rfl

abbrev PlacementRecord := ℕ × LayoutCellData

abbrev encPlacementRecord : PlacementRecord ↪ List Bool := encProd encUnary encLayoutCellData

private def rootRecord (code : NormalLayoutCode) (locations : List SourceSiteData)
    (w : ℕ) : PlacementRecord :=
  (layoutRoot locations w,
    if w < code.1.length then inputCellData (code.1.getD w 0)
    else if w < layoutSourceCount code then constCellData (w == code.1.length + 1)
    else gateDataOfNormalGate (code.2.1.getD (w - layoutSourceCount code) ([], [])))

private theorem rootRecord_polyTime :
    ComputableInPolyTime
      (fun p : (NormalLayoutCode × List SourceSiteData) × ℕ => rootRecord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnaryLayoutCode (encList encSourceSiteData)) encUnary) encPlacementRecord := by
  let dataEnc := encProd encUnaryLayoutCode (encList encSourceSiteData)
  let context := fst dataEnc encUnary
  let code := context.fst'
  let labels := code.fst'
  let gates := code.snd'.fst'
  let w := snd dataEnc encUnary
  let sources := layoutSourceCount_polyTime.comp code
  let n := length_list' labels
  let root := layoutRoot_polyTime.comp (context.snd'.prod w)
  let label := listGetDWithInput labels w 0
  let bit := unary_beq w (unary_add' n (const 1))
  let gate := listGetDWithInput gates (unary_sub' w sources) ([], [])
  have input : ComputableInPolyTime (fun p : (NormalLayoutCode × List SourceSiteData) × ℕ =>
      inputCellData (p.1.1.1.getD p.2 0)) (encProd dataEnc encUnary) encLayoutCellData :=
    (const 2).prod (label.prod (const ([], [])))
  have constant : ComputableInPolyTime (fun p : (NormalLayoutCode × List SourceSiteData) × ℕ =>
      constCellData (p.2 == p.1.1.1.length + 1)) (encProd dataEnc encUnary) encLayoutCellData :=
    (const 1).prod ((const 0).prod ((const []).prod (bitsCons bit (const []))))
  exact root.prod (ite_decide (unary_lt' w n) input
    (ite_decide (unary_lt' w sources) constant (gateDataOfNormalGate_polyTime.comp gate)))

private def copyRecords (location : SourceSiteData) : List PlacementRecord :=
  (List.range location.2.2).map fun j => (location.2.1 + j, copyCellData 0)

private theorem copyRecords_polyTime :
    ComputableInPolyTime copyRecords encSourceSiteData (encList encPlacementRecord) := by
  let fields := snd encUnary (encProd encUnary encUnary)
  let firstCopy := fst encUnary encUnary
  let offset := snd encUnary encUnary
  exact mapWith ((unary_add' firstCopy offset).prod (const (copyCellData 0))) fields.fst'
    (range.comp fields.snd')

/-- The computation-track numbers of the ordered output copies. -/
def layoutOutputNumbers (sites outputs : ℕ) : List ℕ :=
  (List.range outputs).map fun i => sites - outputs + i

theorem layoutOutputNumbers_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => layoutOutputNumbers p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) :=
  mapWith (unary_add' (fst encUnary encUnary) (snd encUnary encUnary))
    (unary_sub' (fst encUnary encUnary) (snd encUnary encUnary)) (range.comp (snd encUnary encUnary))

theorem layoutOutputNumbers_eq {q o : ℕ} (fits : o ≤ siteCount q) :
    layoutOutputNumbers (siteCount q) o = List.ofFn (fun i => (outputPosition fits i).number.val) := by
  unfold layoutOutputNumbers
  rw [← ofFn_val_eq_range, List.map_ofFn]
  simp [Function.comp_def, Position.number, outputPosition, Track.number]

def placementRecords (sites : ℕ) (code : NormalLayoutCode) : List PlacementRecord :=
  let locations := layoutSources code
  (List.range (layoutWireCount code)).map (rootRecord code locations) ++
    locations.flatMap copyRecords ++
    (layoutOutputNumbers sites code.2.2.length).map fun i => (i, copyCellData 0)

theorem placementRecords_polyTime :
    ComputableInPolyTime (fun p : ℕ × NormalLayoutCode => placementRecords p.1 p.2)
      encPlacementInput (encList encPlacementRecord) := by
  let code := snd encUnary encUnaryLayoutCode
  let locs := layoutSources_polyTime.comp code
  let roots := mapWith rootRecord_polyTime (code.prod locs)
    (range.comp (layoutWireCount_polyTime.comp code))
  let copies := flatMapWith (copyRecords_polyTime.comp (snd encBool encSourceSiteData)) (const false) locs
  let outs := layoutOutputNumbers_polyTime.comp
    ((fst encUnary encUnaryLayoutCode).prod (length_list' code.snd'.snd'))
  exact listAppend' (listAppend' roots copies)
    (mapWith ((snd encBool encUnary).prod (const (copyCellData 0))) (const false) outs)

private theorem layoutWireCount_eq {N o : ℕ} (C : NormalCircuit N o) :
    layoutWireCount C.asData = C.wireCount := by
  simp [layoutWireCount, layoutSourceCount, NormalCircuit.asData,
    NormalCircuit.wireCount, NormalCircuit.sourceCount]

private theorem layoutSourceCount_eq {N o : ℕ} (C : NormalCircuit N o) :
    layoutSourceCount C.asData = C.sourceCount := by
  simp [layoutSourceCount, NormalCircuit.asData, NormalCircuit.sourceCount]

private theorem outputLength_eq {N o : ℕ} (C : NormalCircuit N o) : C.asData.2.2.length = o := by
  simp [NormalCircuit.asData]

private theorem rootRecord_eq {q N o : ℕ} {C : NormalCircuit N o} (plan : PlacementPlan q C)
    (i : Fin C.wireCount) :
    rootRecord C.asData (plan.locations.toList.map SourceSites.asData) i.val =
      let root := placementRoot C plan.location i
      (root.site, opLayoutData root.op) := by
  rw [rootRecord, layoutRoot_eq (plan := plan) i, layoutSourceCount_eq]
  by_cases h : i.val < C.inputs.size
  · simp [placementRoot, h, NormalCircuit.asData, opLayoutData]
  · by_cases hs : i.val < C.sourceCount
    · simp [placementRoot, h, hs, NormalCircuit.asData, opLayoutData]
    · have hj : i.val - C.sourceCount < C.gates.size := by
        have hi := i.isLt
        simp only [NormalCircuit.wireCount] at hi
        omega
      simp [placementRoot, h, hs, NormalCircuit.asData, opLayoutData, Array.getElem?_eq_getElem hj]

private theorem locationOf_mem {q N o : ℕ} {C : NormalCircuit N o} (plan : PlacementPlan q C)
    {d : SourceSiteData} (mem : d ∈ plan.locations.toList.map SourceSites.asData) :
    ∃ i : Fin C.wireCount, d = (plan.location i).asData := by
  rcases List.mem_map.mp mem with ⟨site, hs, rfl⟩
  obtain ⟨i, hi⟩ := List.get_of_mem hs
  let w : Fin C.wireCount := ⟨i.val, by simpa [plan.length] using i.isLt⟩
  exact ⟨w, congrArg SourceSites.asData (by simpa using hi.symm)⟩

private theorem location_mem {q N o : ℕ} {C : NormalCircuit N o} (plan : PlacementPlan q C)
    (w : Fin C.wireCount) :
    (plan.location w).asData ∈ plan.locations.toList.map SourceSites.asData := by
  let i : Fin plan.locations.toList.length := ⟨w.val, by simp [plan.length]⟩
  exact List.mem_map.mpr ⟨plan.location w, by simp, rfl⟩

private theorem placementRecord_mem {q N o : ℕ} {C : NormalCircuit N o} (plan : PlacementPlan q C)
    (allocated : allocateSites C.sourceCount C.demands = (plan.occupied, plan.locations))
    (entry : PlacementRecord) :
    entry ∈ placementRecords (siteCount q) C.asData ↔
      ∃ a ∈ plan.nodes, (a.site, opLayoutData a.op) = entry := by
  unfold placementRecords
  rw [layoutSources_eq allocated, layoutWireCount_eq, outputLength_eq, layoutOutputNumbers_eq plan.fits]
  simp only [List.mem_append]
  constructor
  · rintro ((root | copies) | output)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp root
      let i : Fin C.wireCount := ⟨w, List.mem_range.mp hw⟩
      exact ⟨_, plan.root_mem i, (rootRecord_eq plan i).symm⟩
    · obtain ⟨loc, hloc, hit⟩ := List.mem_flatMap.mp copies
      obtain ⟨w, rfl⟩ := locationOf_mem plan hloc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
      exact ⟨_, plan.copy_mem w j (List.mem_range.mp hj), rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp output
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      exact ⟨_, plan.output_mem j, by simp [opLayoutData, outputPosition, Position.number, Track.number]⟩
  · rintro ⟨a, ha, rfl⟩
    rcases plan.node_cases ha with ⟨i, rfl⟩ | ⟨i, j, hj, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rootRecord_eq plan i⟩))
    · exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨_, location_mem plan i,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩))
    · exact Or.inr (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩,
        by simp [opLayoutData, outputPosition, Position.number, Track.number]⟩)

def placedCellData (records : List PlacementRecord) (sites number : ℕ) : LayoutCellData :=
  if number < sites then
    (records.find? (fun entry => entry.1 == number)).elim zeroCellData Prod.snd
  else zeroCellData

theorem placedCellData_polyTime :
    ComputableInPolyTime (fun p : List PlacementRecord × ℕ × ℕ => placedCellData p.1 p.2.1 p.2.2)
      (encProd (encList encPlacementRecord) (encProd encUnary encUnary)) encLayoutCellData := by
  let e := encList encPlacementRecord
  let x := encProd e (encProd encUnary encUnary)
  let records := fst e (encProd encUnary encUnary)
  let scalar := snd e (encProd encUnary encUnary)
  let test := unary_beq (snd encUnary encPlacementRecord).fst' (fst encUnary encPlacementRecord)
  let found := findWith test scalar.snd' records
  exact ite_decide (unary_lt' scalar.snd' scalar.fst')
    (optionElimWithInput (fallback := fun _ => zeroCellData) (body := fun _ e => e.2)
      found (const zeroCellData) (snd x encPlacementRecord).snd')
    (const zeroCellData)

private theorem position_number_lt_sites_iff {q : ℕ} (v : Position q) :
    v.number.val < siteCount q ↔ v.track = .computation := by
  rcases v with ⟨t, y⟩
  cases t with
  | computation => simp [Position.number, Track.number]
  | outgoing level port =>
    have h : 0 < (Track.outgoing level port).number.val := by simp [Track.number]
    have b := Nat.le_mul_of_pos_left (siteCount q) h
    exact ⟨fun hn => (Nat.not_lt.mpr (b.trans (Nat.le_add_right _ _)) hn).elim, fun hn => by cases hn⟩
  | incoming level port =>
    have h : 0 < (Track.incoming level port).number.val := by simp [Track.number]
    have b := Nat.le_mul_of_pos_left (siteCount q) h
    exact ⟨fun hn => (Nat.not_lt.mpr (b.trans (Nat.le_add_right _ _)) hn).elim, fun hn => by cases hn⟩

theorem placedCellData_eq {q N o : ℕ} {C : NormalCircuit N o} {plan : PlacementPlan q C} {cells : CellArray q N}
    (allocated : allocateSites C.sourceCount C.demands = (plan.occupied, plan.locations))
    (placed : PlacementCells plan cells) (v : Position q) :
    placedCellData (placementRecords (siteCount q) C.asData) (siteCount q) v.number.val =
      (readCell cells v).asLayoutData := by
  by_cases track : v.track = .computation
  · let recs := placementRecords (siteCount q) C.asData
    have hNum : v.number.val = v.site.val := by simp [Position.number, track, Track.number]
    unfold placedCellData
    rw [ite_eq_left ((position_number_lt_sites_iff v).mpr track)]
    cases found : recs.find? (fun entry => entry.1 == v.number.val) with
    | none =>
      rw [placed.remaining]
      · rfl
      · intro a ha atNode
        have key := (computePosition_info atNode).2
        have mem := (placementRecord_mem plan allocated (a.site, opLayoutData a.op)).mpr ⟨a, ha, rfl⟩
        exact List.find?_eq_none.mp found _ mem (by simp [hNum, key])
    | some entry =>
      have atSite : entry.1 = v.site.val := by
        simpa [hNum] using List.find?_some found
      obtain ⟨a, ha, hEntry⟩ := (placementRecord_mem plan allocated entry).mp (List.mem_of_find?_eq_some found)
      have key : a.site = v.site.val := (congrArg Prod.fst hEntry).trans atSite
      have vEq : v = computationAt v.site := by cases v; simp_all
      have atNode : computePosition q a.site = some v := by
        rw [key, vEq]
        exact computePosition_at _
      change entry.2 = _
      rw [← hEntry]
      exact opLayoutData_eq (placed.contains a ha v atNode)
  · rw [placedCellData, ite_eq_right ((position_number_lt_sites_iff v).not.mpr track), placed.remaining]
    · rfl
    · intro a ha atNode
      exact track (computePosition_info atNode).1

end Obfuscation.Routing

end
