module

public import Obfuscation.Lib.Routing.LayoutTimeStack
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
Outside Lean: cslib-frontier's `Complexity.PolyTime.Iteration`
(`iterateWith_spec`), `FoldBounds` (`length_encList_le_mul`,
`length_encOption_le`), `Encodings.List.Size` (`SizedListEncoding.length_elem_le`),
and cslib's `Computability.Encoding.Basic` (`length_encProd`).
List membership and arithmetic bounds use Lean's `List.mem_filter`,
`List.mem_map`, `List.fst_mem_of_mem_zipIdx` and `omega`.

This file checks the polynomial certificate for the depth-first routing
loop. It bounds the encoded table and every pending frame across the full
iteration, including on malformed input words.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def TableWithin (cap : ℕ) (table : PortTable) : Prop :=
  table.length = cap ∧ ∀ n, some n ∈ table → n ≤ cap

private theorem routeWrites_within (cap : ℕ) (table : PortTable) (writes : List DemandData)
    (ht : TableWithin cap table) : TableWithin cap (routeWrites (cap, table, writes)) := by
  unfold routeWrites
  induction writes generalizing table with
  | nil => exact ht
  | cons w rest ih =>
    apply ih
    exact ⟨(routeWrite_length ..).trans ht.1, routeWrite_entry_bound le_rfl ht.2⟩

private def DemandsWithin (length cap : ℕ) (wires : List DemandData) : Prop :=
  wires.length ≤ length ∧ ∀ w ∈ wires, w.1 ≤ cap ∧ w.2 ≤ cap

private theorem DemandsWithin.filter {length cap : ℕ} {wires : List DemandData}
    (hw : DemandsWithin length cap wires) (test : DemandData → Bool) :
    DemandsWithin length cap (wires.filter test) :=
  ⟨(List.length_filter_le ..).trans hw.1, fun w hm => hw.2 w (List.mem_filter.mp hm).1⟩

private theorem routeTurnsData_within {p : FramePassInput} {len bound : ℕ}
    (ht : TableWithin (framePositionCount p.1.1) p.2.1)
    (hd : DemandsWithin len bound p.2.2) :
    TableWithin (framePositionCount p.1.1) (routeTurnsData p).1 ∧
      DemandsWithin len bound (routeTurnsData p).2 :=
  ⟨routeWrites_within _ _ _ ht, hd.filter _⟩

private theorem childDemandData_within {bound : ℕ} (hb : 1 ≤ bound) {w : DemandData}
    (hw : w.1 ≤ bound ∧ w.2 ≤ bound) (color : ℕ) :
    (childDemandData w color).1 ≤ bound ∧ (childDemandData w color).2 ≤ bound := by
  obtain ⟨h₁, h₂⟩ := hw
  change 2 * (w.1 / 4) + color % 2 ≤ bound ∧ 2 * (w.2 / 4) + color % 2 ≤ bound
  omega

private theorem childDemands_within {len bound : ℕ} {wires : List DemandData}
    (hw : DemandsWithin len bound wires) (hb : 1 ≤ bound) (colors : List ℕ) (isLow : Bool) :
    DemandsWithin len bound (childDemands (colorRows colors wires.zipIdx) isLow) := by
  constructor
  · unfold childDemands colorRows
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simpa using hw.1)
  · intro w hm
    obtain ⟨⟨orig, color⟩, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ci, hrow, eq⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    have same : ci.1 = orig := congrArg Prod.fst eq
    exact childDemandData_within hb (hw.2 _ (same ▸ List.fst_mem_of_mem_zipIdx hrow)) color

private theorem routeCrossingsData_within {p : FramePassInput} {len bound : ℕ}
    (ht : TableWithin (framePositionCount p.1.1) p.2.1)
    (hd : DemandsWithin len bound p.2.2) (hb : 1 ≤ bound) (colors : List ℕ) :
    TableWithin (framePositionCount p.1.1) (routeCrossingsData (p, colors)).1 ∧
      DemandsWithin len bound (routeCrossingsData (p, colors)).2.1 ∧
      DemandsWithin len bound (routeCrossingsData (p, colors)).2.2 :=
  ⟨routeWrites_within _ _ _ ht, childDemands_within hd hb colors true,
    childDemands_within hd hb colors false⟩

private def demandValueBound (p : RouteFrameInput) : ℕ :=
  (encDemands p.2).length + 1

private theorem demandValueBound_polyTime : ComputableInPolyTime
    demandValueBound encRouteFrameInput encUnary :=
  unary_add' ((encoding_length encDemands).comp (snd NetworkTime.encDimensions encDemands)) (const 1)

private theorem demandEncoding_length (w : DemandData) :
    (encDemandData w).length = 2 * w.1 + 1 + w.2 := by
  simp only [encDemandData, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]

private theorem demandsWithin_input (p : RouteFrameInput) :
    DemandsWithin p.2.length (demandValueBound p) p.2 := by
  refine ⟨le_rfl, ?_⟩
  intro w hw
  have h := SizedListEncoding.length_elem_le (encA := encDemandData) (encL := encDemands) p.2 w hw
  rw [demandEncoding_length] at h
  unfold demandValueBound
  omega

private def TaskWithin (p : RouteFrameInput) (k : ℕ) (task : RouteTask) : Prop :=
  task.1 ≤ p.1.1 ∧ task.2.1.1 ≤ k ∧ task.2.1.2 ≤ k * p.1.2 ∧
    DemandsWithin p.2.length (demandValueBound p) task.2.2

private def StackWithin (p : RouteFrameInput) (k : ℕ) (state : RouteStack) : Prop :=
  TableWithin (framePositionCount p.1) state.1 ∧
    state.2.length ≤ k + 1 ∧ ∀ task ∈ state.2, TaskWithin p k task

private theorem StackWithin.start (p : RouteFrameInput) : StackWithin p 0 (routeFrameStart p) := by
  constructor
  · simp [TableWithin, routeFrameStart]
  constructor
  · simp [routeFrameStart]
  · intro task ht
    have : task = (p.1.1, (0, 0), p.2) := List.mem_singleton.mp ht
    subst task
    exact ⟨le_rfl, le_rfl, Nat.zero_le _, demandsWithin_input p⟩

private theorem TaskWithin.next {p : RouteFrameInput} {k : ℕ} {task : RouteTask}
    (ht : TaskWithin p k task) : TaskWithin p (k + 1) task :=
  ⟨ht.1, ht.2.1.trans (Nat.le_succ _), ht.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ht.2.2.2⟩

private theorem routeTaskPass_within {p : RouteFrameInput} {k : ℕ} {table : PortTable} {task : RouteTask}
    (ht : TableWithin (framePositionCount p.1) table) (hw : TaskWithin p k task) :
    let pass := routeTaskPass p.1 table task
    TableWithin (framePositionCount p.1) pass.1 ∧ pass.2.length ≤ 2 ∧
      ∀ child ∈ pass.2, TaskWithin p (k + 1) child := by
  unfold routeTaskPass
  split
  · exact ⟨ht, Nat.zero_le _, by simp⟩
  · let context := (p.1, task.2.1)
    let turns := routeTurnsData (context, table, task.2.2)
    have hTurn := routeTurnsData_within ht hw.2.2.2 (p := (context, table, task.2.2))
    by_cases empty : turns.2.isEmpty = true
    · simp only [show (routeTurnsData ((p.1, task.2.1), table, task.2.2)).2.isEmpty = true
        from empty, ite_true]
      exact ⟨hTurn.1, Nat.zero_le _, by simp⟩
    · simp only [show ¬(routeTurnsData ((p.1, task.2.1), table, task.2.2)).2.isEmpty = true
        from empty, Bool.false_eq_true, ite_false]
      let pairs := cappedFramePower p.1.2 (task.1 - 1)
      let colors := colorPairsData (pairs, pairEdgesData turns.2)
      let crossed := routeCrossingsData ((context, turns.1, turns.2), colors)
      have hCross := routeCrossingsData_within (p := (context, turns.1, turns.2))
        hTurn.1 hTurn.2 (by simp [demandValueBound]) colors
      change TableWithin _ crossed.1 ∧ (childTasks p.1 task crossed.2).length ≤ 2 ∧ _
      refine ⟨hCross.1, le_rfl, ?_⟩
      intro child hc
      have hLevel : task.1 - 1 ≤ p.1.1 := (Nat.sub_le ..).trans hw.1
      have hNext : task.2.1.1 + 1 ≤ k + 1 := Nat.add_le_add_right hw.2.1 1
      have hResidue : task.2.1.2 + cappedFramePower p.1.2 task.2.1.1 ≤ (k + 1) * p.1.2 := by
        rw [Nat.add_mul]
        exact Nat.add_le_add hw.2.2.1 (by simp [cappedFramePower])
      have hFirst : task.2.1.2 ≤ (k + 1) * p.1.2 :=
        (Nat.le_add_right _ _).trans hResidue
      simp only [childTasks, childFrameContext,
        Nat.zero_div, Nat.zero_mul, Nat.add_zero, show 2 / 2 = 1 by decide, Nat.one_mul] at hc
      rw [List.mem_cons, List.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨hLevel, hNext, hFirst, hCross.2.1⟩
      · exact ⟨hLevel, hNext, hResidue, hCross.2.2⟩

private theorem StackWithin.step (p : RouteFrameInput) (k : ℕ) (state : RouteStack)
    (hs : StackWithin p k state) : StackWithin p (k + 1) (routeStackStep p.1 state) := by
  rcases state with ⟨table, _ | ⟨task, tail⟩⟩
  · exact ⟨hs.1, Nat.zero_le _, by simp [routeStackStep]⟩
  · have hTask := hs.2.2 task List.mem_cons_self
    have hPass := routeTaskPass_within hs.1 hTask
    refine ⟨hPass.1, ?_, ?_⟩
    · have hLength := hs.2.1
      have hChildren := hPass.2.1
      change ((routeTaskPass p.1 table task).2 ++ tail).length ≤ k + 1 + 1
      rw [List.length_append]
      simp only [List.length_cons] at hLength
      change (routeTaskPass p.1 table task).2.length ≤ 2 at hChildren
      omega
    · intro child hc
      simp only [routeStackStep, List.mem_append] at hc
      rcases hc with next | later
      · exact hPass.2.2 child next
      · exact (hs.2.2 child (List.mem_cons_of_mem _ later)).next

private theorem taskEncoding_length_bound {p : RouteFrameInput} {k maxSteps : ℕ}
    {task : RouteTask} (h : TaskWithin p k task) (hk : k ≤ maxSteps) :
    (encRouteTask task).length ≤
      2 * p.1.1 + 1 + (2 * (2 * maxSteps + 1 + maxSteps * p.1.2) + 1) +
        p.2.length * (2 * (3 * demandValueBound p + 1) + 1) := by
  have hDemand : (encDemands task.2.2).length ≤
      p.2.length * (2 * (3 * demandValueBound p + 1) + 1) := by
    apply length_encList_le_mul encDemandData h.2.2.2.1
    intro w hw
    rw [demandEncoding_length]
    obtain ⟨h₁, h₂⟩ := h.2.2.2.2 w hw
    omega
  have hResidue := h.2.2.1.trans (Nat.mul_le_mul_right p.1.2 hk)
  have hLayers := h.1
  have hLevel := h.2.1.trans hk
  simp only [encRouteTask, encFramePoint, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

private theorem tableEncoding_length_bound {cap : ℕ} {table : PortTable}
    (ht : TableWithin cap table) :
    (encPortTable table).length ≤ cap * (2 * (cap + 1) + 1) := by
  apply length_encList_le_mul (encSilentOption encUnary) ht.1.le
  intro t hm
  apply length_encOption_le
  intro n hn
  subst t
  simpa only [encUnary_apply, List.length_replicate] using ht.2 n hm

/-- Compile the entire bounded depth-first pass on the numbered port table. -/
theorem routeFrameTable_polyTime :
    ComputableInPolyTime routeFrameTable encRouteFrameInput encPortTable := by
  let hDims := fst NetworkTime.encDimensions encDemands
  let hWires := snd NetworkTime.encDimensions encDemands
  let hFuel := unary_mul' (const 2) hDims.snd'
  let hPorts := framePositionCount_polyTime.comp hDims
  let hTable := unary_mul' hPorts
    (unary_add' (unary_mul' (const 2) (unary_add' hPorts (const 1))) (const 1))
  let hWireSize := unary_add' (unary_mul' (const 3) demandValueBound_polyTime) (const 1)
  let hDemands := unary_mul' (length_list' hWires) (unary_add' (unary_mul' (const 2) hWireSize) (const 1))
  let hTask := unary_add'
    (unary_add' (unary_add' (unary_mul' (const 2) hDims.fst') (const 1))
      (unary_add' (unary_mul' (const 2)
        (unary_add' (unary_add' (unary_mul' (const 2) hFuel) (const 1)) (unary_mul' hFuel hDims.snd')))
        (const 1))) hDemands
  let hStack := unary_mul' (unary_add' hFuel (const 1))
    (unary_add' (unary_mul' (const 2) hTask) (const 1))
  let hBound := unary_add' (unary_add' (unary_mul' (const 2) hTable) (const 1)) hStack
  obtain ⟨hRun, _⟩ := iterateWith_spec hDims hFuel routeFrameStart_polyTime routeStackStep_polyTime
    StackWithin StackWithin.start (fun p k s _ h => StackWithin.step p k s h)
    hBound.polyBounded (fun p k s hk h => by
      have table := tableEncoding_length_bound h.1
      have tasks := length_encList_le_mul encRouteTask
        (h.2.1.trans (Nat.add_le_add_right hk 1))
        (fun t ht => taskEncoding_length_bound (h.2.2 t ht) hk)
      simp only [encRouteStack, Cslib.Encoding.length_encProd, Function.comp_def]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 table) 1) tasks)
  exact hRun.fst'

end Obfuscation.Routing

end
