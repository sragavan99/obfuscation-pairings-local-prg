module

public import Obfuscation.Lib.Univ.RouteTables
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem boolAnd_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun p => f p && g p) enc encBool := by
  exact (of_finite (fun p : Bool × Bool => p.1 && p.2)).comp (hf.prod hg)

def validDemandList (width : ℕ) (ds : List DemandData) : Bool :=
  ds.all fun w => (w.1 / 2 < w.2 / 2 && w.2 < width) &&
    (countUses (ds.map Prod.fst) w.1 == 1 && countUses (ds.map Prod.snd) w.2 == 1)

theorem validDemandList_polyTime : ComputableInPolyTime
    (fun p : ℕ × List DemandData => validDemandList p.1 p.2)
    (encProd encUnary (encList encDemandData)) encBool := by
  let eDs := encList encDemandData
  let eIn := encProd encUnary eDs
  let hCtx := fst eIn encDemandData
  let hW := snd eIn encDemandData
  let hS := hW.fst'
  let hT := hW.snd'
  let hFw := unary_lt' (unary_div' hS (const 2)) (unary_div' hT (const 2))
  let hFit := unary_lt' hT hCtx.fst'
  let hDs := hCtx.snd'
  let src := mapWith ((fst encUnary encUnary).comp (snd encBool encDemandData)) (const false) hDs
  let dst := mapWith ((snd encUnary encUnary).comp (snd encBool encDemandData)) (const false) hDs
  let hSC := unary_beq (countUses_polyTime.comp (src.prod hS)) (const 1)
  let hTC := unary_beq (countUses_polyTime.comp (dst.prod hT)) (const 1)
  exact allWith (boolAnd_polyTime (boolAnd_polyTime hFw hFit) (boolAnd_polyTime hSC hTC))
    id' (snd encUnary eDs)

theorem validDemandList_eq (d : ℕ) (ds : Array WireDemand) :
    validDemandList (2 ^ (d + 1)) (ds.toList.map WireDemand.asData) = validDemands d ds := by
  apply Bool.eq_iff_iff.mpr
  rw [validDemands_iff]
  simp only [validDemandList, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Array.mem_toList_iff, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.map_map, Function.comp_def,
    WireDemand.asData, countUses]
  refine ⟨?_, ?_⟩
  · intro h
    refine ⟨fun w hw => (h w hw).1, ?_, ?_⟩
    · apply List.nodup_iff_count_of_mem.mpr
      intro p hp
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      exact (h w (Array.mem_toList_iff.mp hw)).2.1
    · apply List.nodup_iff_count_of_mem.mpr
      intro p hp
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      exact (h w (Array.mem_toList_iff.mp hw)).2.2
  · rintro ⟨h, hs, ht⟩ w hw
    exact ⟨h w hw, hs.count_of_mem (List.mem_map_of_mem (Array.mem_toList_iff.mpr hw)),
      ht.count_of_mem (List.mem_map_of_mem (Array.mem_toList_iff.mpr hw))⟩

def localDemand (pair : ℕ) (w : DemandData) : Bool :=
  (w.1 / 2 == w.2 / 2) && (w.2 / 2 == pair)

def bypassWord (half : ℕ) (ds : List DemandData) : List Bool :=
  (List.range half).map fun pair => ds.any (localDemand pair)

theorem bypassWord_polyTime : ComputableInPolyTime (fun p : ℕ × List DemandData => bypassWord p.1 p.2)
    (encProd encUnary (encList encDemandData)) encTableBits := by
  let hIx := fst encUnary encDemandData
  let hW := snd encUnary encDemandData
  let hA := unary_div' hW.fst' (const 2)
  let hB := unary_div' hW.snd' (const 2)
  let hTest := boolAnd_polyTime (unary_beq hA hB) (unary_beq hB hIx)
  let hAny := anyWith hTest (snd (encList encDemandData) encUnary)
    (fst (encList encDemandData) encUnary)
  exact mapWith hAny (snd encUnary (encList encDemandData))
    (range.comp (fst encUnary (encList encDemandData)))

abbrev ChildDemandInput := ℕ × ℕ × List Bool × Bool

abbrev encChildDemandInput : ChildDemandInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encTableBits encBool))

def splitLane (d : ChildDemandInput) (w : DemandData) : Bool :=
  let switch := d.2.2.1.getD (reversePortWithin d.1 d.2.1 (w.1 / 2)) false
  (w.1 / 2 != w.2 / 2) && (((w.1 % 2 == 1) != switch) == d.2.2.2)

def shrinkDemand (w : DemandData) : DemandData := (w.1 / 2, w.2 / 2)

def childDemandList (d : ChildDemandInput) (ds : List DemandData) : List DemandData :=
  (ds.filter (splitLane d)).map shrinkDemand

private theorem splitLane_polyTime : ComputableInPolyTime
    (fun p : ChildDemandInput × DemandData => splitLane p.1 p.2)
    (encProd encChildDemandInput encDemandData) encBool := by
  let hD := fst encChildDemandInput encDemandData
  let hW := snd encChildDemandInput encDemandData
  let hA := unary_div' hW.fst' (const 2)
  let hB := unary_div' hW.snd' (const 2)
  let hParity := unary_beq (unary_mod' hW.fst' (const 2)) (const 1)
  let hIdx := reversePortWithin_polyTime hD.fst' hD.snd'.fst' hA
  let hCtrl := listGetDWithInput hD.snd'.snd'.fst' hIdx false
  let hSide := hD.snd'.snd'.snd'
  let eBoolPair := encProd encBool encBool
  have hNe : ComputableInPolyTime (fun p : Bool × Bool => p.1 != p.2) eBoolPair encBool := of_finite _
  have hEq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2) eBoolPair encBool := of_finite _
  have hNot : ComputableInPolyTime Bool.not encBool encBool := of_finite _
  exact boolAnd_polyTime (hNot.comp (unary_beq hA hB))
    (hEq.comp ((hNe.comp (hParity.prod hCtrl)).prod hSide))

private theorem shrinkDemand_polyTime : ComputableInPolyTime shrinkDemand encDemandData encDemandData :=
  (unary_div' (fst encUnary encUnary) (const 2)).prod (unary_div' (snd encUnary encUnary) (const 2))

theorem childDemandList_polyTime : ComputableInPolyTime
    (fun p : ChildDemandInput × List DemandData => childDemandList p.1 p.2)
    (encProd encChildDemandInput (encList encDemandData)) (encList encDemandData) := by
  let hFiltered := filterWith splitLane_polyTime (fst encChildDemandInput (encList encDemandData))
    (snd encChildDemandInput (encList encDemandData))
  exact mapWith (shrinkDemand_polyTime.comp (snd encBool encDemandData)) (const false) hFiltered

theorem childDemandList_length_le (d : ChildDemandInput) (ds : List DemandData) :
    (childDemandList d ds).length ≤ ds.length := by
  simp [childDemandList, List.length_filter_le]

theorem childDemandList_ports_le {d : ChildDemandInput} {ds : List DemandData} {b : ℕ}
    (h : ∀ w ∈ ds, w.1 ≤ b ∧ w.2 ≤ b) {w : DemandData} (hw : w ∈ childDemandList d ds) :
    w.1 ≤ b ∧ w.2 ≤ b := by
  obtain ⟨parent, hp, rfl⟩ := List.mem_map.mp hw
  have h := h parent (List.mem_of_mem_filter hp)
  exact ⟨(Nat.div_le_self _ _).trans h.1, (Nat.div_le_self _ _).trans h.2⟩

private def splitStep {k : ℕ} (cfg : Vector Bool (2 ^ k)) (s : SplitDemands) (w : WireDemand) :
    SplitDemands :=
  let a := w.source / 2
  let b := w.target / 2
  let lane := w.source.testBit 0 != cfg.getD (reversePort k a) false
  if a = b then { s with bypasses := s.bypasses.setIfInBounds b true }
  else if lane then { s with second := s.second.push ⟨a, b⟩ }
  else { s with first := s.first.push ⟨a, b⟩ }

def childContext {k : ℕ} (cfg : Vector Bool (2 ^ k)) (side : Bool) : ChildDemandInput :=
  (2 ^ k, k, cfg.toList, side)

private theorem splitLane_context {k : ℕ} (cfg : Vector Bool (2 ^ k)) (side : Bool)
    (w : WireDemand) :
    splitLane (childContext cfg side) w.asData =
      ((w.source / 2 != w.target / 2) &&
        ((w.source.testBit 0 != cfg.getD (reversePort k (w.source / 2)) false) == side)) := by
  have hGet : cfg.toList.getD (reversePort k (w.source / 2)) false =
      cfg.getD (reversePort k (w.source / 2)) false := by
    have hr := reversePort_lt k (w.source / 2)
    rw [List.getD_eq_getElem _ _ (by simpa using hr)]
    simp [Vector.getD, Array.getD, hr, cfg.size_toArray]
  simp only [splitLane, childContext, WireDemand.asData, reversePortWithin_eq, hGet, Nat.testBit_zero]
  have hBit : (w.source % 2 == 1) = decide (w.source % 2 = 1) := Bool.eq_iff_iff.mpr (by simp)
  rw [hBit]


private theorem splitStep_first {k : ℕ} (cfg : Vector Bool (2 ^ k)) (s : SplitDemands) (w : WireDemand) :
    (splitStep cfg s w).first.toList.map WireDemand.asData =
      s.first.toList.map WireDemand.asData ++ childDemandList (childContext cfg false) [w.asData] := by
  by_cases h : w.source / 2 = w.target / 2
  · simp [splitStep, h, childDemandList, splitLane_context]
  · cases hLane : w.source.testBit 0 != cfg.getD (reversePort k (w.source / 2)) false <;>
      simp only [splitStep, h, ite_false, childDemandList, List.filter_cons, splitLane_context,
        hLane] <;> simp [h, WireDemand.asData, shrinkDemand]

private theorem splitStep_second {k : ℕ} (cfg : Vector Bool (2 ^ k)) (s : SplitDemands) (w : WireDemand) :
    (splitStep cfg s w).second.toList.map WireDemand.asData =
      s.second.toList.map WireDemand.asData ++ childDemandList (childContext cfg true) [w.asData] := by
  by_cases h : w.source / 2 = w.target / 2
  · simp [splitStep, h, childDemandList, splitLane_context]
  · cases hLane : w.source.testBit 0 != cfg.getD (reversePort k (w.source / 2)) false <;>
      simp only [splitStep, h, ite_false, childDemandList, List.filter_cons, splitLane_context,
        hLane] <;> simp [h, WireDemand.asData, shrinkDemand]

private theorem childDemandList_append (d : ChildDemandInput) (a b : List DemandData) :
    childDemandList d (a ++ b) = childDemandList d a ++ childDemandList d b := by
  simp [childDemandList]

theorem splitDemands_children {k : ℕ} (cfg : Vector Bool (2 ^ k)) (ds : Array WireDemand) :
    (splitDemands cfg ds).first.toList.map WireDemand.asData =
      childDemandList (childContext cfg false) (ds.toList.map WireDemand.asData) ∧
    (splitDemands cfg ds).second.toList.map WireDemand.asData =
      childDemandList (childContext cfg true) (ds.toList.map WireDemand.asData) := by
  have hFold (xs : List WireDemand) (s : SplitDemands) :
      ((xs.foldl (splitStep cfg) s).first.toList.map WireDemand.asData =
        s.first.toList.map WireDemand.asData ++ childDemandList (childContext cfg false) (xs.map WireDemand.asData)) ∧
      ((xs.foldl (splitStep cfg) s).second.toList.map WireDemand.asData =
        s.second.toList.map WireDemand.asData ++ childDemandList (childContext cfg true) (xs.map WireDemand.asData)) := by
    induction xs generalizing s with
    | nil => simp [childDemandList]
    | cons w rest ih =>
      rw [List.foldl_cons]
      refine ⟨(ih _).1.trans ?_, (ih _).2.trans ?_⟩
      · rw [splitStep_first, List.append_assoc, ← childDemandList_append]
        rfl
      · rw [splitStep_second, List.append_assoc, ← childDemandList_append]
        rfl
  unfold splitDemands
  rw [← Array.foldl_toList]
  exact hFold ds.toList ⟨Array.replicate (2 ^ k) false, #[], #[]⟩

private theorem splitStep_bypass_size {k : ℕ} (cfg : Vector Bool (2 ^ k)) (s : SplitDemands) (w : WireDemand) :
    (splitStep cfg s w).bypasses.size = s.bypasses.size := by
  simp only [splitStep]
  split
  · simp
  · split <;> rfl

private theorem splitStep_bypass {k : ℕ} (cfg : Vector Bool (2 ^ k)) (s : SplitDemands) (w : WireDemand)
    {pair : ℕ} (hp : pair < s.bypasses.size) :
    (splitStep cfg s w).bypasses[pair]?.getD false =
      (s.bypasses[pair]?.getD false || localDemand pair w.asData) := by
  by_cases h : w.source / 2 = w.target / 2
  · by_cases hP : w.target / 2 = pair
    · simp [splitStep, h, hP, Array.getElem?_setIfInBounds_self_of_lt hp, localDemand, WireDemand.asData]
    · simp [splitStep, h, hP, Array.getElem?_setIfInBounds_ne hP, localDemand, WireDemand.asData]
  · simp only [splitStep, h, ite_false, localDemand, WireDemand.asData]
    split <;> simp [h]

theorem splitDemands_bypassWord {k : ℕ} (cfg : Vector Bool (2 ^ k)) (ds : Array WireDemand) :
    (splitDemands cfg ds).bypasses.toList = bypassWord (2 ^ k) (ds.toList.map WireDemand.asData) := by
  have hSize (xs : List WireDemand) (s : SplitDemands) :
      (xs.foldl (splitStep cfg) s).bypasses.size = s.bypasses.size := by
    induction xs generalizing s with
    | nil => rfl
    | cons w rest ih => rw [List.foldl_cons, ih, splitStep_bypass_size]
  have hFold (xs : List WireDemand) (s : SplitDemands) {pair : ℕ} (hp : pair < s.bypasses.size) :
      (xs.foldl (splitStep cfg) s).bypasses[pair]?.getD false =
        (s.bypasses[pair]?.getD false || (xs.map WireDemand.asData).any (localDemand pair)) := by
    induction xs generalizing s with
    | nil => simp
    | cons w rest ih =>
      rw [List.foldl_cons, ih _ (by simpa only [splitStep_bypass_size] using hp), splitStep_bypass _ _ _ hp]
      simp [Bool.or_assoc]
  let start : SplitDemands := ⟨Array.replicate (2 ^ k) false, #[], #[]⟩
  let final := ds.toList.foldl (splitStep cfg) start
  have hFinal : (splitDemands cfg ds).bypasses = final.bypasses := by
    unfold splitDemands
    rw [← Array.foldl_toList]
    rfl
  rw [hFinal]
  apply List.ext_getElem
  · simp only [Array.length_toList, bypassWord, List.length_map, List.length_range, final, hSize, start, Array.size_replicate]
  · intro i hi hj
    have hI : i < 2 ^ k := by simpa [bypassWord] using hj
    have h := hFold ds.toList start (pair := i) (by simpa [start] using hI)
    change final.bypasses[i]?.getD false = _ at h
    have hi' : i < final.bypasses.size := by simpa using hi
    rw [Array.getElem?_eq_getElem hi', Option.getD_some] at h
    have hStart : start.bypasses[i]?.getD false = false := by
      rw [Array.getElem?_eq_getElem (by simpa [start] using hI)]
      simp [start]
    rw [hStart, Bool.false_or] at h
    simpa only [Array.getElem_toList, bypassWord, List.getElem_map, List.getElem_range] using h

def childDemands (s : SplitDemands) (side : Bool) : Array WireDemand :=
  if side then s.second else s.first

def demandLane {k : ℕ} (cfg : Vector Bool (2 ^ k)) (w : WireDemand) : Bool :=
  w.source.testBit 0 != cfg.getD (reversePort k (w.source / 2)) false

theorem splitDemands_child_mem {k : ℕ} (cfg : Vector Bool (2 ^ k)) (ds : Array WireDemand)
    (side : Bool) (w : WireDemand) :
    w ∈ childDemands (splitDemands cfg ds) side ↔
      ∃ parent ∈ ds, parent.source / 2 ≠ parent.target / 2 ∧ demandLane cfg parent = side ∧
        w = ⟨parent.source / 2, parent.target / 2⟩ := by
  have hList : (childDemands (splitDemands cfg ds) side).toList.map WireDemand.asData =
      childDemandList (childContext cfg side) (ds.toList.map WireDemand.asData) := by
    cases side
    · exact (splitDemands_children cfg ds).1
    · exact (splitDemands_children cfg ds).2
  have hInj : Function.Injective WireDemand.asData := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases h
    rfl
  have hMem : w ∈ childDemands (splitDemands cfg ds) side ↔
      w.asData ∈ (childDemands (splitDemands cfg ds) side).toList.map WireDemand.asData := by
    refine ⟨fun h => List.mem_map_of_mem (Array.mem_toList_iff.mpr h), ?_⟩
    intro h
    obtain ⟨v, hv, he⟩ := List.mem_map.mp h
    exact hInj he ▸ Array.mem_toList_iff.mp hv
  rw [hMem, hList]
  simp only [childDemandList, List.mem_map, List.mem_filter, exists_exists_and_eq_and,
    and_assoc]
  constructor
  · rintro ⟨parent, hParent, hLane, hEq⟩
    rw [splitLane_context, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hLane
    exact ⟨parent, Array.mem_toList_iff.mp hParent, hLane.1, hLane.2, hInj hEq.symm⟩
  · rintro ⟨parent, hParent, hPairs, hLane, rfl⟩
    refine ⟨parent, Array.mem_toList_iff.mpr hParent, ?_, rfl⟩
    rw [splitLane_context, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hPairs, hLane⟩

theorem splitDemands_bypass_iff {k : ℕ} (cfg : Vector Bool (2 ^ k)) (ds : Array WireDemand)
    {p : ℕ} (hp : p < 2 ^ k) :
    (splitDemands cfg ds).bypasses[p]?.getD false = true ↔
      ∃ w ∈ ds, w.source / 2 = p ∧ w.target / 2 = p := by
  rw [← Array.getElem?_toList, splitDemands_bypassWord]
  have hi : p < (bypassWord (2 ^ k) (List.map WireDemand.asData ds.toList)).length := by
    simpa only [bypassWord, List.length_map, List.length_range] using hp
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [bypassWord, List.getElem_map, List.getElem_range, List.any_eq_true, List.mem_map,
    Array.mem_toList_iff, exists_exists_and_eq_and, localDemand, WireDemand.asData,
    Bool.and_eq_true, beq_iff_eq]
  exact exists_congr fun w => and_congr_right fun _ =>
    ⟨fun h => ⟨h.1.trans h.2, h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.2⟩⟩

end Obfuscation.Universal

end
