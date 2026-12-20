module

public import Obfuscation.Lib.Univ.LayoutTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev DemandData := ℕ × ℕ

abbrev encDemandData : DemandData ↪ List Bool := encProd encUnary encUnary

def WireDemand.asData (w : WireDemand) : DemandData := (w.source, w.target)

def sourceSlotData (s : SourceSiteData) (ordinal : ℕ) : ℕ :=
  if ordinal = 0 then 2 * s.1
  else if ordinal ≤ s.2.2 then 2 * (s.2.1 + (ordinal - 1))
  else if s.2.2 = 0 then 2 * s.1 + 1
  else 2 * (s.2.1 + (s.2.2 - 1)) + 1

theorem sourceSlotData_eq (s : SourceSites) (k : ℕ) :
    sourceSlotData s.asData k = s.slotForDemand k := rfl

private theorem sourceSlotData_polyTime : ComputableInPolyTime
    (fun p : SourceSiteData × ℕ => sourceSlotData p.1 p.2)
    (encProd encSourceSiteData encUnary) encUnary := by
  let hs := fst encSourceSiteData encUnary
  let hi := snd encSourceSiteData encUnary
  let hc := hs.snd'.snd'
  let hr := unary_mul' (const 2) hs.fst'
  let hBase := hs.snd'.fst'
  let hCopy := unary_mul' (const 2) (unary_add' hBase (unary_sub' hi (const 1)))
  let hLast := unary_mul' (const 2) (unary_add' hBase (unary_sub' hc (const 1)))
  have h := ite' (unary_beq hi (const 0)) hr
    (ite_decide (unary_le.comp (hi.prod hc)) hCopy (ite' (unary_beq hc (const 0))
      (unary_add' hr (const 1)) (unary_add' hLast (const 1))))
  exact h.of_enc_eq fun p => by simp [sourceSlotData, beq_iff_eq]

def copiesOfSourceData (s : SourceSiteData) : List DemandData :=
  (List.range s.2.2).map fun i =>
    let src := if i = 0 then s.1 else s.2.1 + (i - 1)
    (2 * src + 1, 2 * (s.2.1 + i))

theorem copiesOfSourceData_eq (s : SourceSites) :
    copiesOfSourceData s.asData = s.copyWires.toList.map WireDemand.asData := by
  apply List.ext_getElem (by simp [copiesOfSourceData, SourceSites.asData, SourceSites.copyWires])
  intro i hi hj
  simp [copiesOfSourceData, SourceSites.asData, SourceSites.copyWires, WireDemand.asData]

private theorem copiesOfSourceData_polyTime :
    ComputableInPolyTime copiesOfSourceData encSourceSiteData (encList encDemandData) := by
  let hs := fst encSourceSiteData encUnary
  let hi := snd encSourceSiteData encUnary
  let hsrc := ite' (unary_beq hi (const 0)) hs.fst'
    (unary_add' hs.snd'.fst' (unary_sub' hi (const 1)))
  let hdst := unary_add' hs.snd'.fst' hi
  let hPair := (unary_add' (unary_mul' (const 2) hsrc) (const 1)).prod (unary_mul' (const 2) hdst)
  have h := mapWith hPair id' (range.comp (snd encUnary (encProd encUnary encUnary)).snd')
  exact h.of_enc_eq fun s => by simp [copiesOfSourceData, beq_iff_eq]

def copyDemandsData (sources : List SourceSiteData) : List DemandData :=
  sources.flatMap copiesOfSourceData

theorem copyDemandsData_polyTime :
    ComputableInPolyTime copyDemandsData (encList encSourceSiteData) (encList encDemandData) :=
  flatMapWith (copiesOfSourceData_polyTime.comp (snd encBool encSourceSiteData)) (const false) id'

theorem copyDemandsData_eq (sources : Array SourceSites) :
    copyDemandsData (sources.toList.map SourceSites.asData) =
      (sources.flatMap SourceSites.copyWires).toList.map WireDemand.asData := by
  simp only [copyDemandsData, List.flatMap_map, Array.toList_flatMap, List.map_flatMap,
    copiesOfSourceData_eq]

/-- A gate-input request retains its source index until the occurrence number is assigned. -/
def gateRequests (n : ℕ) (sources : List SourceSiteData) (gates : List (Boolean.Op × List ℕ)) :
    List DemandData :=
  gates.zipIdx.flatMap fun (gate, i) =>
    let root := (sources.getD (n + i) (0, 0, 0)).1
    gate.2.zipIdx.map fun (source, slot) => (source, 2 * root + slot)

def outputRequests (siteCount : ℕ) (outputs : List ℕ) : List DemandData :=
  outputs.zipIdx.map fun (source, i) => (source, 2 * (siteCount - outputs.length + i))

abbrev GateLayout := ℕ × List SourceSiteData × List (Boolean.Op × List ℕ)

abbrev encGateLayout : GateLayout ↪ List Bool :=
  encProd encUnary (encProd (encList encSourceSiteData) (encList encAssemblyGate))

theorem gateRequests_polyTime : ComputableInPolyTime
    (fun p : GateLayout => gateRequests p.1 p.2.1 p.2.2) encGateLayout (encList encDemandData) := by
  let eItem := encProd encAssemblyGate encUnary
  let hLayout := fst encGateLayout eItem
  let hItem := snd encGateLayout eItem
  let hRoot := (listGetDWithInput hLayout.snd'.fst'
    (unary_add' hLayout.fst' hItem.snd') (0, 0, 0)).fst'
  let hArgs := (zipIdx encUnary).comp hItem.fst'.snd'
  let hp := fst encUnary encDemandData
  let hDemand := snd encUnary encDemandData
  let hPair := hDemand.fst'.prod (unary_add' (unary_mul' (const 2) hp) hDemand.snd')
  have hRequests := mapWith hPair hRoot hArgs
  exact flatMapWith hRequests id'
    ((zipIdx encAssemblyGate).comp (snd encUnary
      (encProd (encList encSourceSiteData) (encList encAssemblyGate))).snd')

theorem outputRequests_polyTime : ComputableInPolyTime
    (fun p : ℕ × List ℕ => outputRequests p.1 p.2)
    (encProd encUnary (encList encUnary)) (encList encDemandData) := by
  let hOut := snd encUnary (encList encUnary)
  let hStart := unary_sub' (fst encUnary (encList encUnary)) ((length_list encUnary).comp hOut)
  let hs := fst encUnary encDemandData
  let hPair := snd encUnary encDemandData
  exact mapWith (hPair.fst'.prod (unary_mul' (const 2) (unary_add' hs hPair.snd')))
    hStart ((zipIdx encUnary).comp hOut)

/-- Compute each occurrence number by counting its source in the prefix of requests. -/
def assignDemandSlots (sources : List SourceSiteData) (requests : List DemandData) :
    List DemandData :=
  requests.zipIdx.map fun (req, i) =>
    let ordinal := countUses ((requests.take i).map Prod.fst) req.1
    (sourceSlotData (sources.getD req.1 (0, 0, 0)) ordinal, req.2)

theorem assignDemandSlots_polyTime : ComputableInPolyTime
    (fun p : List SourceSiteData × List DemandData => assignDemandSlots p.1 p.2)
    (encProd (encList encSourceSiteData) (encList encDemandData)) (encList encDemandData) := by
  let eCtx := encProd (encList encSourceSiteData) (encList encDemandData)
  let eItem := encProd encDemandData encUnary
  let hCtx := fst eCtx eItem
  let hReq := (snd eCtx eItem).fst'
  let hIdx := (snd eCtx eItem).snd'
  let hPrefix := listTakeWithInput hCtx.snd' hIdx
  let hSources := mapWith (fst encUnary encUnary |>.comp (snd encBool encDemandData)) (const false) hPrefix
  let hCount := countUses_polyTime.comp (hSources.prod hReq.fst')
  let hSite := listGetDWithInput hCtx.fst' hReq.fst' (0, 0, 0)
  let hSlot := sourceSlotData_polyTime.comp (hSite.prod hCount)
  exact mapWith (hSlot.prod hReq.snd') id'
    ((zipIdx encDemandData).comp (snd (encList encSourceSiteData) (encList encDemandData)))

/-- Use `none` for the copy truth table. A gate write records the original De Morgan operation. -/
abbrev TableWrite := ℕ × Option Boolean.Op

abbrev encTableWrite : TableWrite ↪ List Bool :=
  encProd encUnary (encSilentOption circuitGateEncoding)

def tableWord (op : Option Boolean.Op) : List Bool :=
  op.elim (List.ofFn copyTable) (List.ofFn ∘ gateTable)

private theorem tableWord_polyTime :
    ComputableInPolyTime tableWord (encSilentOption circuitGateEncoding) encBits :=
  of_finite _

def copyTableWrites (sources : List SourceSiteData) : List TableWrite :=
  sources.flatMap fun s => (List.range s.2.2).map fun i => (s.2.1 + i, none)

def gateTableWrites (n : ℕ) (sources : List SourceSiteData) (gates : List (Boolean.Op × List ℕ)) :
    List TableWrite :=
  gates.zipIdx.map fun (g, i) => ((sources.getD (n + i) (0, 0, 0)).1, some g.1)

def outputTableWrites (siteCount o : ℕ) : List TableWrite :=
  (List.range o).map fun i => (siteCount - o + i, none)

theorem copyTableWrites_polyTime :
    ComputableInPolyTime copyTableWrites (encList encSourceSiteData) (encList encTableWrite) := by
  let hSite := fst encSourceSiteData encUnary
  let hIdx := snd encSourceSiteData encUnary
  let hWrite := (unary_add' hSite.snd'.fst' hIdx).prod (const (encOut := encSilentOption circuitGateEncoding) none)
  have h := mapWith hWrite id' (range.comp (snd encUnary (encProd encUnary encUnary)).snd')
  exact flatMapWith (h.comp (snd encBool encSourceSiteData)) (const false) id'

theorem gateTableWrites_polyTime : ComputableInPolyTime
    (fun p : GateLayout => gateTableWrites p.1 p.2.1 p.2.2) encGateLayout (encList encTableWrite) := by
  let eItem := encProd encAssemblyGate encUnary
  let hLayout := fst encGateLayout eItem
  let hItem := snd encGateLayout eItem
  let hRoot := (listGetDWithInput hLayout.snd'.fst'
    (unary_add' hLayout.fst' hItem.snd') (0, 0, 0)).fst'
  let hWrite := hRoot.prod ((optionSome circuitGateEncoding).comp hItem.fst'.fst')
  exact mapWith hWrite id'
    ((zipIdx encAssemblyGate).comp (snd encUnary
      (encProd (encList encSourceSiteData) (encList encAssemblyGate))).snd')

theorem outputTableWrites_polyTime : ComputableInPolyTime
    (fun p : ℕ × ℕ => outputTableWrites p.1 p.2)
    (encProd encUnary encUnary) (encList encTableWrite) := by
  let hi := snd encUnary encUnary
  let hStart := unary_sub' (fst encUnary encUnary) hi
  let hWrite := (unary_add' (fst encUnary encUnary) hi).prod
    (const (encOut := encSilentOption circuitGateEncoding) none)
  exact mapWith hWrite hStart (range.comp hi)

def writeTableList (bits : List Bool) (write : TableWrite) : List Bool :=
  (List.range 4).foldl (fun acc i =>
    acc.set (4 * write.1 + i) ((tableWord write.2).getD i false)) bits

theorem writeTableList_length (bits : List Bool) (write : TableWrite) :
    (writeTableList bits write).length = bits.length := by
  have h (xs : List ℕ) (acc : List Bool) :
      (xs.foldl (fun acc i => acc.set (4 * write.1 + i)
        ((tableWord write.2).getD i false)) acc).length = acc.length := by
    induction xs generalizing acc with
    | nil => rfl
    | cons i xs ih => rw [List.foldl_cons, ih, List.length_set]
  exact h _ _

abbrev encTableBits : List Bool ↪ List Bool := encList encBool

private theorem writeTableList_polyTime : ComputableInPolyTime
    (fun p : List Bool × TableWrite => writeTableList p.1 p.2)
    (encProd encTableBits encTableWrite) encTableBits := by
  let hBoth := fst (encProd encTableWrite encTableBits) encUnary
  let hw := hBoth.fst'
  let hi := snd (encProd encTableWrite encTableBits) encUnary
  let hiWrite := unary_add' (unary_mul' (const 4) hw.fst') hi
  let hb := bitsGetDWithInput (tableWord_polyTime.comp hw.snd') hi false
  let hStep := listSetWithInput encBool hBoth.snd' hiWrite hb
  let hBits := fst encTableBits encTableWrite
  let hWord := snd encTableBits encTableWrite
  have hLen := unary_mul' (const 3) ((length_list encBool).comp hBits)
  refine foldlWith_inv (encA := encUnary) (encL := encList encUnary) (step := fun w acc i =>
    acc.set (4 * w.1 + i) ((tableWord w.2).getD i false))
    hWord (const (List.range 4)) hBits hStep
    (fun p bits => bits.length = p.1.length) (fun _ => rfl)
    (fun p acc i _ h => by rw [List.length_set, h]) hLen.polyBounded ?_
  intro p acc h
  have hSize := length_encList_le_mul (b := 1) encBool h.le (fun b (_ : b ∈ acc) => by simp [encBool_apply])
  change (encList encBool acc).length ≤ 3 * p.1.length
  exact hSize.trans_eq (Nat.mul_comm p.1.length 3)

def buildTableList (siteCount : ℕ) (writes : List TableWrite) : List Bool :=
  writes.foldl writeTableList (List.replicate (4 * siteCount) false)

theorem buildTableList_polyTime : ComputableInPolyTime
    (fun p : ℕ × List TableWrite => buildTableList p.1 p.2)
    (encProd encUnary (encList encTableWrite)) encTableBits := by
  let hCount := unary_mul' (const 4) (fst encUnary (encList encTableWrite))
  let hWrites := snd encUnary (encList encTableWrite)
  let hInit := replicate hCount (const false) (encA := encBool)
  let hLen := unary_mul' (const 3) hCount
  refine foldl_inv hWrites hInit writeTableList_polyTime (fun p bits => bits.length = 4 * p.1)
    (fun p => by simp) (fun p acc write _ h => by rw [writeTableList_length, h])
    hLen.polyBounded ?_
  intro p acc h
  have hSize := length_encList_le_mul (b := 1) encBool h.le (fun b (_ : b ∈ acc) => by simp [encBool_apply])
  simpa only [Nat.mul_comm 3] using hSize

/-- List operations for the two parts of normalization. The circuit decoder supplies bounded wire
numbers before these operations run. -/
def normalizeProgramCode (siteCount n : ℕ) (code : CircuitCode) :
    List DemandData × List Bool :=
  let sources := (allocateSitesList n (sourceFanoutList (n + code.1.length) code)).2
  let requests := gateRequests n sources code.1 ++ outputRequests siteCount code.2
  let writes := copyTableWrites sources ++ gateTableWrites n sources code.1 ++
    outputTableWrites siteCount code.2.length
  (copyDemandsData sources ++ assignDemandSlots sources requests, buildTableList siteCount writes)

abbrev encNormalizationInput : (ℕ × ℕ × CircuitCode) ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnaryProgramCode)

abbrev encNormalizationOutput : (List DemandData × List Bool) ↪ List Bool :=
  encProd (encList encDemandData) encTableBits

theorem normalizeProgramCode_polyTime : ComputableInPolyTime
    (fun p : ℕ × ℕ × CircuitCode => normalizeProgramCode p.1 p.2.1 p.2.2)
    encNormalizationInput encNormalizationOutput := by
  let hCap := fst encUnary (encProd encUnary encUnaryProgramCode)
  let hRaw := snd encUnary (encProd encUnary encUnaryProgramCode)
  let hN := hRaw.fst'
  let hCode := hRaw.snd'
  let hGateCount := (length_list encAssemblyGate).comp hCode.fst'
  let hFanout := sourceFanoutList_polyTime.comp ((unary_add' hN hGateCount).prod hCode)
  let hSites := (allocateSitesList_polyTime.comp (hN.prod hFanout)).snd'
  let hCtx := hN.prod (hSites.prod hCode.fst')
  let hRequests := listAppend' (gateRequests_polyTime.comp hCtx)
    (outputRequests_polyTime.comp (hCap.prod hCode.snd'))
  let hWires := listAppend' (copyDemandsData_polyTime.comp hSites)
    (assignDemandSlots_polyTime.comp (hSites.prod hRequests))
  let hWrites := listAppend' (listAppend' (copyTableWrites_polyTime.comp hSites)
    (gateTableWrites_polyTime.comp hCtx))
    (outputTableWrites_polyTime.comp (hCap.prod ((length_list encUnary).comp hCode.snd')))
  exact hWires.prod (buildTableList_polyTime.comp (hCap.prod hWrites))

end Obfuscation.Universal

end
