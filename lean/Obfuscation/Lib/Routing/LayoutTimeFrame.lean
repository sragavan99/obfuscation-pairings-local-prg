module

public import Obfuscation.Lib.Routing.LayoutTimePorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's `Complexity.PolyTime.List` (`filterWith`,
`flatMapWith`, `mapWith`, `zipIdx`) and `Nat.Div` (`unary_div'`,
`unary_mod'`), and Lean's `Array.foldlM_toList`, `Array.toList_zipIdx`,
`List.foldl_append`, and `Option.bind_eq_some_iff`.

This file checks the same-pair and crossing passes of one compiler frame.
Each pass emits its numbered writes in compiler order and keeps the order
of the outstanding demands.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev encDemands : List DemandData ↪ List Bool := encList encDemandData

abbrev FramePassInput := FrameContext × PortTable × List DemandData

abbrev encFramePassInput : FramePassInput ↪ List Bool :=
  encProd encFrameContext (encProd encPortTable encDemands)

def samePair (w : DemandData) : Bool := w.1 / 4 == w.2 / 4

theorem samePair_polyTime : ComputableInPolyTime samePair encDemandData encBool :=
  unary_beq (unary_div' (fst encUnary encUnary) (const 4))
    (unary_div' (snd encUnary encUnary) (const 4))

def turnWrite (context : FrameContext) (w : DemandData) : DemandData :=
  (framePortNumber context w.1 true, framePortNumber context w.2 false)

theorem turnWrite_polyTime : ComputableInPolyTime
    (fun p : FrameContext × DemandData => turnWrite p.1 p.2)
    (encProd encFrameContext encDemandData) encDemandData := by
  let h := fst encFrameContext encDemandData
  let w := snd encFrameContext encDemandData
  exact (framePortNumber_polyTime.comp (h.prod (w.fst'.prod (const true)))).prod
    (framePortNumber_polyTime.comp (h.prod (w.snd'.prod (const false))))

def routeTurnsData (p : FramePassInput) : PortTable × List DemandData :=
  let writes := (p.2.2.filter samePair).map (turnWrite p.1)
  (routeWrites (framePositionCount p.1.1, p.2.1, writes),
    p.2.2.filter (fun w => !(samePair w)))

theorem routeTurnsData_polyTime : ComputableInPolyTime routeTurnsData encFramePassInput
    (encProd encPortTable encDemands) := by
  let hContext := fst encFrameContext (encProd encPortTable encDemands)
  let h := snd encFrameContext (encProd encPortTable encDemands)
  let hCap := framePositionCount_polyTime.comp hContext.fst'
  let hTest := samePair_polyTime.comp (snd encBool encDemandData)
  let hKeep := filterWith hTest (const false) h.snd'
  have hNot : ComputableInPolyTime Bool.not encBool encBool := of_finite _
  let hDrop := filterWith (hNot.comp hTest) (const false) h.snd'
  let hWrite := mapWith turnWrite_polyTime hContext hKeep
  exact (routeWrites_polyTime.comp (hCap.prod (h.fst'.prod hWrite))).prod hDrop

private theorem routeTurnFold_eq {q : ℕ} (level : Fin (bM q)) (residue : ℕ) (ds : List WireDemand)
    (before : PortRouting q) (acc : Array WireDemand) {after : PortRouting q} {crossing : Array WireDemand}
    (run : ds.foldlM (routeTurn level residue) (before, acc) = some (after, crossing)) :
    (routeTurnsData (((bM q, siteCount q), level.val, residue), before.numbered,
      ds.map WireDemand.asData)).1 = after.numbered ∧
      crossing.toList.map WireDemand.asData = acc.toList.map WireDemand.asData ++
        (routeTurnsData (((bM q, siteCount q), level.val, residue), before.numbered,
          ds.map WireDemand.asData)).2 := by
  induction ds generalizing before acc with
  | nil =>
    cases run
    simp [routeTurnsData, routeWrites]
  | cons w ws ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨⟨mid, tail⟩, first, rest⟩ := Option.bind_eq_some_iff.1 run
    by_cases h : w.source / 4 = w.target / 4
    · simp only [routeTurn, h, ite_true] at first
      obtain ⟨u, hu, first⟩ := Option.bind_eq_some_iff.1 first
      obtain ⟨v, hv, first⟩ := Option.bind_eq_some_iff.1 first
      change some (before.connect u v, acc) = some (mid, tail) at first
      cases first
      have step := routeWrite_eq before u v
      have pu := framePortNumber_eq hu
      have pv := framePortNumber_eq hv
      simp only [List.map_cons, routeTurnsData, samePair, WireDemand.asData, List.filter_cons, h,
        beq_self_eq_true, ite_true, List.map_cons, Bool.not_true, Bool.false_eq_true, ite_false,
        routeWrites, List.foldl_cons, turnWrite, pu, pv] at *
      rw [step]
      exact ih _ _ rest
    · simp only [routeTurn, h, ite_false, Option.pure_def] at first
      cases first
      simpa only [routeTurnsData, routeWrites, List.map_cons, List.filter_cons, samePair,
        WireDemand.asData, beq_eq_false_iff_ne.mpr h, Bool.not_false, Bool.false_eq_true, ite_true,
        ite_false, Array.toList_push, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append, List.map_nil, List.nil_append] using ih _ _ rest

theorem routeTurnsData_eq {q : ℕ} (level : Fin (bM q)) (residue : ℕ)
    (ds : Array WireDemand) (before : PortRouting q) {after : PortRouting q} {crossing : Array WireDemand}
    (run : routeTurns level residue ds before = some (after, crossing)) :
    routeTurnsData (((bM q, siteCount q), level.val, residue), before.numbered,
      ds.toList.map WireDemand.asData) = (after.numbered, crossing.toList.map WireDemand.asData) := by
  obtain ⟨updates, remains⟩ := routeTurnFold_eq level residue ds.toList before #[] (by
    rw [Array.foldlM_toList]
    exact run)
  exact Prod.ext updates (by simpa using remains.symm)

/-- Crossing demand at the two child ports. -/
def childDemandData (w : DemandData) (color : ℕ) : DemandData :=
  (2 * (w.1 / 4) + color % 2, 2 * (w.2 / 4) + color % 2)

theorem childDemandData_polyTime : ComputableInPolyTime
    (fun p : DemandData × ℕ => childDemandData p.1 p.2)
    (encProd encDemandData encUnary) encDemandData := by
  let w := fst encDemandData encUnary
  let c := unary_mod' (snd encDemandData encUnary) (const 2)
  let left := unary_mul' (const 2) (unary_div' w.fst' (const 4))
  let right := unary_mul' (const 2) (unary_div' w.snd' (const 4))
  exact (unary_add' left c).prod (unary_add' right c)

def childFrameContext (context : FrameContext) (color : ℕ) : FrameContext :=
  (context.1, context.2.1 + 1, context.2.2 + color / 2 *
    cappedFramePower context.1.2 context.2.1)

theorem childFrameContext_polyTime : ComputableInPolyTime
    (fun p : FrameContext × ℕ => childFrameContext p.1 p.2)
    (encProd encFrameContext encUnary) encFrameContext := by
  let h := fst encFrameContext encUnary
  let c := unary_div' (snd encFrameContext encUnary) (const 2)
  let hPow := cappedFramePower_polyTime.comp (h.fst'.snd'.prod h.snd'.fst')
  exact h.fst'.prod ((unary_add' h.snd'.fst' (const 1)).prod
    (unary_add' h.snd'.snd' (unary_mul' c hPow)))

def crossingWrites (context : FrameContext) (w : DemandData) (color : ℕ) : List DemandData :=
  let child := childFrameContext context color
  let ports := childDemandData w color
  [(framePortNumber context w.1 true, framePortNumber child ports.1 true),
   (framePortNumber child ports.2 false, framePortNumber context w.2 false)]

abbrev encCrossingItem : (FrameContext × DemandData × ℕ) ↪ List Bool :=
  encProd encFrameContext (encProd encDemandData encUnary)

theorem crossingWrites_polyTime : ComputableInPolyTime
    (fun p : FrameContext × DemandData × ℕ => crossingWrites p.1 p.2.1 p.2.2)
    encCrossingItem encDemands := by
  let h := fst encFrameContext (encProd encDemandData encUnary)
  let w := snd encFrameContext (encProd encDemandData encUnary)
  let hChild := childFrameContext_polyTime.comp (h.prod w.snd')
  let hPorts := childDemandData_polyTime.comp w
  let pu := framePortNumber_polyTime.comp (h.prod (w.fst'.fst'.prod (const true)))
  let pv := framePortNumber_polyTime.comp (h.prod (w.fst'.snd'.prod (const false)))
  let cu := framePortNumber_polyTime.comp (hChild.prod (hPorts.fst'.prod (const true)))
  let cv := framePortNumber_polyTime.comp (hChild.prod (hPorts.snd'.prod (const false)))
  exact cons' (pu.prod cu) (cons' (cv.prod pv) (const []))

def colorRows (colors : List ℕ) (rows : List (DemandData × ℕ)) : List (DemandData × ℕ) :=
  rows.map fun (wire, i) => (wire, colors.getD i 0)

abbrev encDemandColors : List (DemandData × ℕ) ↪ List Bool :=
  encList (encProd encDemandData encUnary)

theorem colorRows_polyTime : ComputableInPolyTime
    (fun p : List ℕ × List (DemandData × ℕ) => colorRows p.1 p.2)
    (encProd (encList encUnary) encDemandColors) encDemandColors := by
  let h := fst (encList encUnary) (encProd encDemandData encUnary)
  let w := snd (encList encUnary) (encProd encDemandData encUnary)
  exact mapWith (w.fst'.prod (listGetDWithInput h w.snd' 0))
    (fst (encList encUnary) encDemandColors) (snd (encList encUnary) encDemandColors)

def lowColor (row : DemandData × ℕ) : Bool := row.2 / 2 == 0

theorem lowColor_polyTime : ComputableInPolyTime lowColor
    (encProd encDemandData encUnary) encBool :=
  unary_beq (unary_div' (snd encDemandData encUnary) (const 2)) (const 0)

def childDemands (colored : List (DemandData × ℕ)) (isLow : Bool) : List DemandData :=
  (colored.filter fun row => lowColor row == isLow).map fun (w, c) => childDemandData w c

theorem childDemands_polyTime (isLow : Bool) : ComputableInPolyTime
    (fun colored => childDemands colored isLow) encDemandColors encDemands := by
  let h := lowColor_polyTime.comp (snd encBool (encProd encDemandData encUnary))
  exact (map childDemandData_polyTime).comp (filterWith (h.decide_eq' (const isLow))
    (const false) id')

def routeColoredData (p : FrameContext × PortTable × List (DemandData × ℕ)) :
    PortTable × List DemandData × List DemandData :=
  let writes := p.2.2.flatMap fun (wire, color) => crossingWrites p.1 wire color
  (routeWrites (framePositionCount p.1.1, p.2.1, writes),
    childDemands p.2.2 true, childDemands p.2.2 false)

abbrev encColoredInput : (FrameContext × PortTable × List (DemandData × ℕ)) ↪ List Bool :=
  encProd encFrameContext (encProd encPortTable encDemandColors)

abbrev encCrossedOutput : (PortTable × List DemandData × List DemandData) ↪ List Bool :=
  encProd encPortTable (encProd encDemands encDemands)

theorem routeColoredData_polyTime :
    ComputableInPolyTime routeColoredData encColoredInput encCrossedOutput := by
  let hContext := fst encFrameContext (encProd encPortTable encDemandColors)
  let h := snd encFrameContext (encProd encPortTable encDemandColors)
  let hCap := framePositionCount_polyTime.comp hContext.fst'
  let hWrites := flatMapWith crossingWrites_polyTime hContext h.snd'
  exact (routeWrites_polyTime.comp (hCap.prod (h.fst'.prod hWrites))).prod
    (((childDemands_polyTime true).comp h.snd').prod ((childDemands_polyTime false).comp h.snd'))

def routeCrossingsData (p : FramePassInput × List ℕ) :
    PortTable × List DemandData × List DemandData :=
  routeColoredData (p.1.1, p.1.2.1, colorRows p.2 p.1.2.2.zipIdx)

theorem routeCrossingsData_polyTime :
    ComputableInPolyTime routeCrossingsData (encProd encFramePassInput (encList encUnary))
      encCrossedOutput :=
  let h := fst encFramePassInput (encList encUnary)
  let c := snd encFramePassInput (encList encUnary)
  let hRows := colorRows_polyTime.comp (c.prod ((zipIdx encDemandData).comp h.snd'.snd'))
  routeColoredData_polyTime.comp (h.fst'.prod (h.snd'.fst'.prod hRows))

private theorem colorRows_eq (colors : Array ℕ) (rows : List (WireDemand × ℕ)) :
    colorRows colors.toList (rows.map (Prod.map WireDemand.asData id)) =
      rows.map fun (wire, i) => (wire.asData, colors.getD i 0) := by
  simp only [colorRows, List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨wire, i⟩ _
  simp [Prod.map, List.getD_eq_getElem?_getD]

private theorem routeCrossFold_eq {q : ℕ} (level : Fin (bM q)) (hn : level.val + 1 < bM q)
    (residue : ℕ) (colors : Array ℕ) (rows : List (WireDemand × ℕ)) (before : PortRouting q)
    (low high : Array WireDemand) {after : PortRouting q} {lo hi : Array WireDemand}
    (run : rows.foldlM (routeCrossing level ⟨level.val + 1, hn⟩ residue colors)
      (before, low, high) = some (after, lo, hi)) :
    let data := routeColoredData (((bM q, siteCount q), level.val, residue), before.numbered,
      rows.map fun (wire, i) => (wire.asData, colors.getD i 0))
    data.1 = after.numbered ∧
      lo.toList.map WireDemand.asData = low.toList.map WireDemand.asData ++ data.2.1 ∧
      hi.toList.map WireDemand.asData = high.toList.map WireDemand.asData ++ data.2.2 := by
  induction rows generalizing before low high with
  | nil =>
    cases run
    simp [routeColoredData, routeWrites, childDemands]
  | cons row rest ih =>
    obtain ⟨wire, i⟩ := row
    rw [List.foldlM_cons] at run
    obtain ⟨⟨mid, midLo, midHi⟩, first, run⟩ := Option.bind_eq_some_iff.1 run
    let color := colors.getD i 0
    let childRes := residue + color / 2 * 2 ^ level.val
    let demand := childDemand wire color
    change (do
      let u ← framePort level residue wire.source true
      let ascent ← framePort ⟨level.val + 1, hn⟩ childRes demand.source true
      let descent ← framePort ⟨level.val + 1, hn⟩ childRes demand.target false
      let v ← framePort level residue wire.target false
      let next := (before.connect u ascent).connect descent v
      if color / 2 = 0 then some (next, low.push demand, high)
      else some (next, low, high.push demand)) = some (mid, midLo, midHi) at first
    obtain ⟨u, hu, first⟩ := Option.bind_eq_some_iff.1 first
    obtain ⟨ascent, ha, first⟩ := Option.bind_eq_some_iff.1 first
    obtain ⟨descent, hd, first⟩ := Option.bind_eq_some_iff.1 first
    obtain ⟨v, hv, first⟩ := Option.bind_eq_some_iff.1 first
    have hc : childFrameContext ((bM q, siteCount q), level.val, residue) color =
        ((bM q, siteCount q), level.val + 1, childRes) := by
      simp [childFrameContext, childRes, cappedFramePower_eq q level.val level.isLt.le]
    have childEq : childDemandData wire.asData color = demand.asData := rfl
    have wu := framePortNumber_eq hu
    have wa := framePortNumber_eq ha
    have wd := framePortNumber_eq hd
    have wv := framePortNumber_eq hv
    have writes : crossingWrites ((bM q, siteCount q), level.val, residue) wire.asData color =
        [(u.number.val, ascent.number.val), (descent.number.val, v.number.val)] := by
      rw [crossingWrites, hc, childEq]
      change [(framePortNumber _ wire.source true, framePortNumber _ demand.source true),
        (framePortNumber _ demand.target false, framePortNumber _ wire.target false)] = _
      dsimp only at wa wd
      rw [wu, wa, wd, wv]
    let next := (before.connect u ascent).connect descent v
    have applyWrites :
        routeWrite (framePositionCount (bM q, siteCount q))
          (routeWrite (framePositionCount (bM q, siteCount q)) before.numbered
            (u.number.val, ascent.number.val)) (descent.number.val, v.number.val) = next.numbered := by
      rw [routeWrite_eq, routeWrite_eq]
    dsimp only [color] at writes childEq
    by_cases test : colors.getD i 0 / 2 = 0
    · simp only [color, test, ite_true, Option.some.injEq] at first
      obtain ⟨rfl, rfl, rfl⟩ := first
      simpa only [routeColoredData, List.map_cons, List.flatMap_cons, writes, List.foldl_append,
        List.foldl_cons, List.foldl_nil, routeWrites, applyWrites, childDemands, List.filter_cons,
        lowColor, test, beq_self_eq_true, ite_true, Bool.true_beq, Bool.false_eq_true, ite_false,
        List.map_cons, Array.toList_push, List.map_append, List.append_assoc, List.singleton_append,
        List.map_nil, List.nil_append, childEq] using ih next (low.push demand) high run
    · simp only [color, test, ite_false, Option.some.injEq] at first
      obtain ⟨rfl, rfl, rfl⟩ := first
      have test' : (colors.getD i 0 / 2 == 0) = false := beq_eq_false_iff_ne.mpr test
      simpa only [routeColoredData, List.map_cons, List.flatMap_cons, writes, List.foldl_append,
        List.foldl_cons, List.foldl_nil, routeWrites, applyWrites, childDemands, List.filter_cons,
        lowColor, test', beq_self_eq_true, ite_true, Bool.false_beq, Bool.not_true, Bool.false_eq_true,
        ite_false, List.map_cons, Array.toList_push, List.map_append, List.append_assoc,
        List.singleton_append, List.map_nil, List.nil_append, childEq]
          using ih next low (high.push demand) run

theorem routeCrossingsData_eq {q : ℕ} (level : Fin (bM q)) (hn : level.val + 1 < bM q)
    (residue : ℕ) (ds : Array WireDemand) (colors : Array ℕ) (before : PortRouting q)
    {after : PortRouting q} {lo hi : Array WireDemand}
    (run : routeCrossings level ⟨level.val + 1, hn⟩ residue ds colors before = some (after, lo, hi)) :
    routeCrossingsData ((((bM q, siteCount q), level.val, residue), before.numbered,
      ds.toList.map WireDemand.asData), colors.toList) =
        (after.numbered, lo.toList.map WireDemand.asData, hi.toList.map WireDemand.asData) := by
  have eq : (ds.toList.map WireDemand.asData).zipIdx =
      ds.zipIdx.toList.map (Prod.map WireDemand.asData id) := by
    rw [Array.toList_zipIdx, List.zipIdx_map]
  unfold routeCrossingsData
  dsimp only
  rw [eq, colorRows_eq]
  obtain ⟨h, hLo, hHi⟩ := routeCrossFold_eq level hn residue colors ds.zipIdx.toList before #[] #[]
    (by rw [Array.foldlM_toList]; exact run)
  exact Prod.ext h (Prod.ext (by simpa using hLo.symm) (by simpa using hHi.symm))

end Obfuscation.Routing

end
