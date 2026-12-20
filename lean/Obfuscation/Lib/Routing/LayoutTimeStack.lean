module

public import Obfuscation.Lib.Routing.LayoutTimeFrame
public import Obfuscation.Lib.Routing.LayoutTimeEuler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Logic.Function.Iterate

/-!
Outside Lean: cslib-frontier's `Complexity.PolyTime.List` (`map`,
`listHeadDWithInput`, `listTail`, `cons'`), `Nat.Div` (`unary_div'`),
and Mathlib's `Logic.Function.Iterate` (`Function.iterate_succ_apply'`,
`Function.iterate_add_apply`).

This file checks that the numbered routing loop traverses the compiler's
frame recursion depth first, preserves write order, and terminates within
twice the number of sites.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Remaining layers, frame point, and the outstanding demands. -/
abbrev RouteTask := ℕ × FramePoint × List DemandData

abbrev encRouteTask : RouteTask ↪ List Bool :=
  encProd encUnary (encProd encFramePoint encDemands)

abbrev RouteStack := PortTable × List RouteTask

abbrev encRouteStack : RouteStack ↪ List Bool :=
  encProd encPortTable (encList encRouteTask)

def pairEdgesData (wires : List DemandData) : List DemandData :=
  wires.map fun w => (w.1 / 4, w.2 / 4)

theorem pairEdgesData_polyTime : ComputableInPolyTime pairEdgesData encDemands encDemands :=
  map ((unary_div' (fst encUnary encUnary) (const 4)).prod
    (unary_div' (snd encUnary encUnary) (const 4)))

def childTasks (dimensions : NetworkTime.Dimensions) (task : RouteTask)
    (children : List DemandData × List DemandData) : List RouteTask :=
  let context := (dimensions, task.2.1)
  let level := task.1 - 1
  [(level, (childFrameContext context 0).2, children.1),
   (level, (childFrameContext context 2).2, children.2)]

abbrev encChildTasksInput : (NetworkTime.Dimensions × RouteTask × List DemandData × List DemandData) ↪ List Bool :=
  encProd NetworkTime.encDimensions (encProd encRouteTask (encProd encDemands encDemands))

theorem childTasks_polyTime : ComputableInPolyTime
    (fun p : NetworkTime.Dimensions × RouteTask × List DemandData × List DemandData =>
      childTasks p.1 p.2.1 p.2.2)
    encChildTasksInput (encList encRouteTask) := by
  let hDims := fst NetworkTime.encDimensions (encProd encRouteTask (encProd encDemands encDemands))
  let h := snd NetworkTime.encDimensions (encProd encRouteTask (encProd encDemands encDemands))
  let hPoint := hDims.prod h.fst'.snd'.fst'
  let hLevel := unary_sub' h.fst'.fst' (const 1)
  let hLo := (childFrameContext_polyTime.comp (hPoint.prod (const 0))).snd'
  let hHi := (childFrameContext_polyTime.comp (hPoint.prod (const 2))).snd'
  exact cons' (hLevel.prod (hLo.prod h.snd'.fst')) (cons' (hLevel.prod (hHi.prod h.snd'.snd')) (const []))

def routeTaskPass (dimensions : NetworkTime.Dimensions) (table : PortTable) (task : RouteTask) :
    RouteStack :=
  if task.1 = 0 then (table, []) else
    let context := (dimensions, task.2.1)
    let turns := routeTurnsData (context, table, task.2.2)
    if turns.2.isEmpty then (turns.1, []) else
      let pairs := cappedFramePower dimensions.2 (task.1 - 1)
      let colors := colorPairsData (pairs, pairEdgesData turns.2)
      let split := routeCrossingsData ((context, turns.1, turns.2), colors)
      (split.1, childTasks dimensions task split.2)

abbrev encRouteTaskInput : (NetworkTime.Dimensions × PortTable × RouteTask) ↪ List Bool :=
  encProd NetworkTime.encDimensions (encProd encPortTable encRouteTask)

theorem routeTaskPass_polyTime : ComputableInPolyTime
    (fun p : NetworkTime.Dimensions × PortTable × RouteTask => routeTaskPass p.1 p.2.1 p.2.2)
    encRouteTaskInput encRouteStack := by
  let hDims := fst NetworkTime.encDimensions (encProd encPortTable encRouteTask)
  let h := snd NetworkTime.encDimensions (encProd encPortTable encRouteTask)
  let hTask := h.snd'
  let hContext := hDims.prod hTask.snd'.fst'
  let hTurns := routeTurnsData_polyTime.comp (hContext.prod (h.fst'.prod hTask.snd'.snd'))
  let hPairs := cappedFramePower_polyTime.comp (hDims.snd'.prod (unary_sub' hTask.fst' (const 1)))
  let hColors := colorPairsData_polyTime.comp (hPairs.prod (pairEdgesData_polyTime.comp hTurns.snd'))
  let hSplit := routeCrossingsData_polyTime.comp ((hContext.prod hTurns).prod hColors)
  let hChildren := childTasks_polyTime.comp (hDims.prod (hTask.prod hSplit.snd'))
  let hNonempty := hSplit.fst'.prod hChildren
  have hResult := ite' (unary_beq hTask.fst' (const 0)) (h.fst'.prod (const []))
    (ite' ((listIsEmpty' encDemandData).comp hTurns.snd') (hTurns.fst'.prod (const [])) hNonempty)
  exact hResult.of_enc_eq fun p => by simp [routeTaskPass, beq_iff_eq]

def routeStackStep (dimensions : NetworkTime.Dimensions) (state : RouteStack) : RouteStack :=
  match state.2 with
  | [] => state
  | task :: rest =>
    let pass := routeTaskPass dimensions state.1 task
    (pass.1, pass.2 ++ rest)

theorem routeStackStep_polyTime : ComputableInPolyTime
    (fun p : NetworkTime.Dimensions × RouteStack => routeStackStep p.1 p.2)
    (encProd NetworkTime.encDimensions encRouteStack) encRouteStack := by
  let hDims := fst NetworkTime.encDimensions encRouteStack
  let h := snd NetworkTime.encDimensions encRouteStack
  let hTask := listHeadDWithInput h.snd' (const (encOut := encRouteTask) (0, (0, 0), []))
  let hPass := routeTaskPass_polyTime.comp (hDims.prod (h.fst'.prod hTask))
  let hTail := (listTail encRouteTask).comp h.snd'
  have hResult := ite' ((listIsEmpty' encRouteTask).comp h.snd') h
    (hPass.fst'.prod (listAppend' hPass.snd' hTail))
  exact hResult.of_enc_eq fun p => by
    rcases p with ⟨dimensions, table, _ | ⟨task, rest⟩⟩ <;> rfl

abbrev RouteFrameInput := NetworkTime.Dimensions × List DemandData

abbrev encRouteFrameInput : RouteFrameInput ↪ List Bool :=
  encProd NetworkTime.encDimensions encDemands

def routeFrameStart (p : RouteFrameInput) : RouteStack :=
  (List.replicate (framePositionCount p.1) none, [(p.1.1, (0, 0), p.2)])

theorem routeFrameStart_polyTime :
    ComputableInPolyTime routeFrameStart encRouteFrameInput encRouteStack := by
  let hDims := fst NetworkTime.encDimensions encDemands
  let h := snd NetworkTime.encDimensions encDemands
  let hTable := replicate (framePositionCount_polyTime.comp hDims)
    (const (encOut := encSilentOption encUnary) none)
  exact hTable.prod (cons' (hDims.fst'.prod
    ((const (encOut := encFramePoint) (0, 0)).prod h)) (const []))

/-- At most one visit per node of the full binary recursion tree. -/
def routeFrameTable (p : RouteFrameInput) : PortTable :=
  (((routeStackStep p.1)^[2 * p.1.2]) (routeFrameStart p)).1

private theorem pairEdgesData_eq (ds : Array WireDemand) :
    pairEdgesData (ds.toList.map WireDemand.asData) =
      (ds.map fun w => (w.source / 4, w.target / 4)).toList := by
  simp [pairEdgesData, List.map_map, WireDemand.asData, Function.comp_def]

private theorem routeStackSteps_empty (dimensions : NetworkTime.Dimensions) (table : PortTable) (k : ℕ) :
    (routeStackStep dimensions)^[k] (table, []) = (table, []) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem routeStackStep_run {q : ℕ} {layers r residue : ℕ} {demands : Array WireDemand}
    {before after : PortRouting q} (layersBound : layers ≤ bM q)
    (run : routeFrame q layers r residue demands before = some after)
    (tail : List RouteTask) :
    ∃ k ≤ 2 ^ (layers + 1) - 1,
      (routeStackStep (bM q, siteCount q))^[k]
        (before.numbered, (layers, (r, residue), demands.toList.map WireDemand.asData) :: tail) =
      (after.numbered, tail) := by
  induction layers generalizing r residue demands before after tail with
  | zero =>
    simp only [routeFrame] at run
    split at run
    · cases run
      exact ⟨1, by decide, rfl⟩
    · contradiction
  | succ layers ih =>
    simp only [routeFrame] at run
    split at run
    · rename_i hr
      obtain ⟨⟨turned, crossing⟩, turns, run⟩ := Option.bind_eq_some_iff.1 run
      let level : Fin (bM q) := ⟨r, hr⟩
      have turnsData := routeTurnsData_eq level residue demands _ turns
      change routeTurnsData (((bM q, siteCount q), r, residue), before.numbered,
        demands.toList.map WireDemand.asData) =
        (turned.numbered, crossing.toList.map WireDemand.asData) at turnsData
      have turnsEmpty : (crossing.toList.map WireDemand.asData).isEmpty = crossing.isEmpty := by
        simp
      by_cases noCrossing : crossing.isEmpty = true
      · simp only [noCrossing, ite_true, Option.pure_def, Option.some.injEq] at run
        subst after
        refine ⟨1, ?_, ?_⟩
        · rw [Nat.pow_succ]
          have hp : 1 ≤ 2 ^ (layers + 1) := Nat.one_le_two_pow
          omega
        · rw [Function.iterate_one]
          simp only [routeStackStep, routeTaskPass, Nat.succ_ne_zero, ite_false, turnsData,
            turnsEmpty, noCrossing, ite_true, List.nil_append]
      · rw [ite_eq_right noCrossing] at run
        split at run
        · rename_i hn
          let colored := colorPairs (2 ^ layers)
            (crossing.map fun wire => (wire.source / 4, wire.target / 4))
          obtain ⟨⟨crossed, lo, hi⟩, crossingRun, run⟩ := Option.bind_eq_some_iff.1 run
          obtain ⟨mid, lowRun, highRun⟩ := Option.bind_eq_some_iff.1 run
          have power : cappedFramePower (siteCount q) layers = 2 ^ layers :=
            cappedFramePower_eq q layers (by omega)
          have colorData : colorPairsData (cappedFramePower (siteCount q) layers,
              pairEdgesData (crossing.toList.map WireDemand.asData)) = colored.1.toList := by
            rw [power, pairEdgesData_eq, colorPairsData_eq]
          have crossedData := routeCrossingsData_eq level hn residue crossing colored.1 _ crossingRun
          change routeCrossingsData ((((bM q, siteCount q), r, residue),
            turned.numbered, crossing.toList.map WireDemand.asData), colored.1.toList) =
            (crossed.numbered, lo.toList.map WireDemand.asData, hi.toList.map WireDemand.asData) at crossedData
          let taskLo : RouteTask := (layers, (r + 1, residue), lo.toList.map WireDemand.asData)
          let taskHi : RouteTask := (layers, (r + 1, residue + 2 ^ r), hi.toList.map WireDemand.asData)
          have step : routeStackStep (bM q, siteCount q)
              (before.numbered, (layers + 1, (r, residue), demands.toList.map WireDemand.asData) :: tail) =
              (crossed.numbered, taskLo :: taskHi :: tail) := by
            simp only [routeStackStep, routeTaskPass, Nat.succ_ne_zero, ite_false, turnsData, turnsEmpty,
              noCrossing, Bool.false_eq_true, Nat.succ_sub_one, colorData, crossedData, childTasks, childFrameContext,
              cappedFramePower_eq q r hr.le, taskLo, taskHi, Nat.zero_div, Nat.zero_mul, Nat.add_zero,
              show 2 / 2 = 1 by decide, Nat.one_mul, List.cons_append, List.nil_append]
          obtain ⟨lowSteps, lowBound, lowEq⟩ := ih (by omega) lowRun (taskHi :: tail)
          obtain ⟨highSteps, highBound, highEq⟩ := ih (by omega) highRun tail
          refine ⟨highSteps + (lowSteps + 1), ?_, ?_⟩
          · rw [Nat.pow_succ]
            have hp : 1 ≤ 2 ^ (layers + 1) := Nat.one_le_two_pow
            omega
          · rw [Function.iterate_add_apply, Function.iterate_add_apply]
            rw [Function.iterate_one, step, lowEq, highEq]
        · contradiction
    · contradiction

theorem routeFrameTable_eq {q : ℕ} {ds : Array WireDemand} {routed : PortRouting q}
    (run : routeFrame q (bM q) 0 0 ds ⟨Array.replicate (D q * siteCount q) none, 0⟩ =
      some routed) :
    routeFrameTable ((bM q, siteCount q), ds.toList.map WireDemand.asData) = routed.numbered := by
  obtain ⟨k, hk, hRun⟩ := routeStackStep_run le_rfl run []
  have steps : k ≤ 2 * siteCount q := by
    rw [Nat.pow_succ, Nat.mul_comm] at hk
    exact hk.trans (Nat.sub_le ..)
  have start : routeFrameStart ((bM q, siteCount q), ds.toList.map WireDemand.asData) =
      ((⟨Array.replicate (D q * siteCount q) none, 0⟩ : PortRouting q).numbered,
        [(bM q, (0, 0), ds.toList.map WireDemand.asData)]) := by
    simp [routeFrameStart, framePositionCount, PortRouting.numbered]
  rw [routeFrameTable, start]
  have fuel : 2 * siteCount q = 2 * siteCount q - k + k := by omega
  rw [fuel, Function.iterate_add_apply, hRun, routeStackSteps_empty]

end Obfuscation.Routing

end
