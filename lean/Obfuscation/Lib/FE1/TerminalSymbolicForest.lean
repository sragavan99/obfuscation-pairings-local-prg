module

public import Obfuscation.Lib.FE1.TerminalSymbolicState
public import Obfuscation.Lib.FE1.TerminalSelectorHeaders

/-!
Outside Lean: Lean's list and finite ordinal map laws.
Checks that the forest of explicit symbolic products agrees with every
frozen probe readout, keeping global node and matching ordinals.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib

variable {k M m roots n : ℕ}

structure TerminalSymbolicNode (D : DescentPlan k M m roots n) where
  round : Fin k
  address : ForestAddress roots n
  state : TerminalSymbolicState M round (D.schedule.B M round)

namespace TerminalSymbolicNode

variable {D : DescentPlan k M m roots n} (p : TerminalSymbolicNode D)

def publicShape : ForestNodeShape k M roots n := ⟨p.round, p.address, p.state.shape⟩

def toProbe (literals : RootLiterals k M m roots) : ProbeNode D :=
  ⟨p.round, p.address, ⟨p.state.shape, p.state.width_pos,
    fun b r read => (p.state.multiplier b r).value read,
    fun q b y addr read => (p.state.table (literals p.address.root) q b y addr).value read⟩⟩

def root (i : Fin roots) : TerminalSymbolicNode D :=
  ⟨firstRound D.roundsPos, ⟨i, []⟩, TerminalSymbolicState.root D.schedule D.roundsPos D.rowsPos⟩

private theorem probe_eq {r : Fin k} {B : ℕ} (S T : ProbeState k M m r B)
    (h : ∀ read, S.eval read = T.eval read) : S = T := by
  cases S with
  | mk shape width mul tab =>
    cases T with
    | mk shape' width' mul' tab' =>
      have he := congrArg State.shape (h fun _ => false)
      change shape = shape' at he
      subst shape'
      have hm : mul = mul' := by
        funext b row read
        have hr : (fun b row => mul b row read) = (fun b row => mul' b row read) :=
          eq_of_heq (State.mk.inj (h read)).2.1
        exact congrFun (congrFun hr b) row
      have ht : tab = tab' := by
        funext q b y a read
        have hr : (fun q b y a => tab q b y a read) = (fun q b y a => tab' q b y a read) :=
          eq_of_heq (State.mk.inj (h read)).2.2
        exact congrFun (congrFun (congrFun (congrFun hr q) b) y) a
      subst mul'
      subst tab'
      rfl

theorem toProbe_root (literals : RootLiterals k M m roots) (i : Fin roots) :
    (root (D := D) i).toProbe literals = ProbeNode.root literals i := by
  unfold root toProbe ProbeNode.root
  congr 1
  apply probe_eq
  intro read
  exact TerminalSymbolicState.eval_root D.schedule D.roundsPos D.rowsPos literals i read

def subtraction (ν : Step k) (address : ForestAddress roots n)
    (T : TerminalSymbolicState M ν.round (D.schedule.B M ν.round))
    (literals : RootLiterals k M m roots) : TerminalSymbolicNode D :=
  ⟨ν.next, address.child .subtraction, T.cross ν (D.addresses address.root) (literals address.root)⟩

def gridPointer (ν : Step k) (address : ForestAddress roots n)
    (T : TerminalSymbolicState M ν.round (D.schedule.B M ν.round)) (invocation : ℕ) (bit : Fin n) :
    TerminalSymbolicState.TerminalGridPointer ν (D.addresses address.root) T :=
  fun g =>
    let index := D.forestShapes.findIdx (fun node => decide (node.address = address))
    let order := selectorNodeGridOrder D.schedule ν (D.addresses address.root) T.shape
    .gridWeight index invocation (order.findIdx (fun x => x.code == g.code)) bit.val

def matchingPointer (ν : Step k) (address : ForestAddress roots n) (invocation : ℕ) (bit : Fin n) :
    TerminalSymbolicState.TerminalMatchingPointer ν D.schedule M :=
  fun c =>
    let index := D.forestShapes.findIdx (fun node => decide (node.address = address))
    let order := selectorNodeMatchingOrder M D.schedule ν
    .matchingWeight index invocation (order.findIdx (fun x => decide (x = c))) bit.val

def weighted (ν : Step k) (address : ForestAddress roots n)
    (T : TerminalSymbolicState M ν.round (D.schedule.B M ν.round))
    (div : D.schedule.B M ν.next ∣ D.schedule.B M ν.round) (invocation : ℕ) (i j : Fin n) :
    TerminalSymbolicNode D :=
  ⟨ν.next, address.child (.weighted invocation i j),
    T.weighted ν (D.addresses address.root) div (gridPointer ν address T invocation i)
      (matchingPointer ν address invocation j)⟩

private theorem toProbe_subtraction (literals : RootLiterals k M m roots) (h : p.round.val < k - 1) :
    let ν : Step k := ⟨p.round.val, h⟩
    (subtraction ν p.address p.state literals).toProbe literals =
      ProbeNode.subtraction ν p.address (p.toProbe literals).state := by
  dsimp only
  unfold subtraction toProbe ProbeNode.subtraction
  congr 1
  apply probe_eq
  intro read
  let ν : Step k := ⟨p.round.val, h⟩
  let a := D.addresses p.address.root
  let literal := literals p.address.root
  change (p.state.cross ν a literal).eval literal read = crossChild D.schedule ν a (p.state.eval literal read)
  exact TerminalSymbolicState.eval_cross ν a p.state literal read

private theorem toProbe_weighted (literals : RootLiterals k M m roots) (h : p.round.val < k - 1)
    (i j : Fin n) (invocation : Fin (invocationCount D.schedule (D.addresses p.address.root) D.rule
      (⟨p.round.val, h⟩ : Step k) p.state.shape)) :
    let ν : Step k := ⟨p.round.val, h⟩
    let div := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν
    (weighted ν p.address p.state div invocation.val i j).toProbe literals =
      ProbeNode.weighted ν p.address (p.toProbe literals).state div invocation i j := by
  dsimp only
  unfold weighted toProbe ProbeNode.weighted
  congr 1
  apply probe_eq
  intro read
  let ν : Step k := ⟨p.round.val, h⟩
  let a := D.addresses p.address.root
  let literal := literals p.address.root
  let div := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν
  let grid := gridPointer ν p.address p.state invocation.val i
  let matching := matchingPointer (D := D) ν p.address invocation.val j
  let W := D.probeWeights read p.address ν p.state.shape invocation
  change (p.state.weighted ν a div grid matching).eval literal read =
    weightedChild D.schedule ν a (p.state.eval literal read) div W i j
  apply TerminalSymbolicState.eval_weighted ν a p.state div grid matching i j literal read W
  · intro g
    unfold W grid DescentPlan.probeWeights gridPointer
    exact (TerminalSymbolicState.intBit_word _ _).trans (TerminalMonomial.value_single _ _).symm
  · intro c
    unfold W matching DescentPlan.probeWeights matchingPointer
    exact (TerminalSymbolicState.intBit_word _ _).trans (TerminalMonomial.value_single _ _).symm

def childrenAt (h : p.round.val < k - 1) (literals : RootLiterals k M m roots) : List (TerminalSymbolicNode D) :=
  let ν : Step k := ⟨p.round.val, h⟩
  let div := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν
  subtraction ν p.address p.state literals ::
    (List.finRange (invocationCount D.schedule (D.addresses p.address.root) D.rule ν p.state.shape)).flatMap
      fun slot => (List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
        weighted ν p.address p.state div slot.val i j

set_option maxHeartbeats 900000 in
private theorem map_toProbe_childrenAt (h : p.round.val < k - 1) (literals : RootLiterals k M m roots) :
    (p.childrenAt h literals).map (fun i => i.toProbe literals) = (p.toProbe literals).childrenAt h := by
  simp only [childrenAt, ProbeNode.childrenAt, List.map_cons, toProbe_subtraction]
  congr 1
  simp only [List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro slot _
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro j _
  exact p.toProbe_weighted literals h i j slot

def children (literals : RootLiterals k M m roots) : List (TerminalSymbolicNode D) :=
  if h : p.round.val < k - 1 then
    (p.childrenAt h literals).filter fun node => decide (0 < node.state.shape.cellCount (D.schedule.B M node.round))
  else []

theorem map_toProbe_children (literals : RootLiterals k M m roots) :
    (p.children literals).map (fun i => i.toProbe literals) = (p.toProbe literals).children := by
  by_cases h : p.round.val < k - 1
  · have hProbe : (p.toProbe literals).round.val < k - 1 := h
    simp only [children, ProbeNode.children, dite_eq_left h, dite_eq_left hProbe]
    let test := fun q : ProbeNode D => decide (0 < q.state.shape.cellCount (D.schedule.B M q.round))
    let conv := fun i : TerminalSymbolicNode D => i.toProbe literals
    change ((p.childrenAt h literals).filter (test ∘ conv)).map conv = _
    rw [← List.filter_map, map_toProbe_childrenAt]
  · have hProbe : ¬(p.toProbe literals).round.val < k - 1 := h
    simp only [children, ProbeNode.children, dite_eq_right h, dite_eq_right hProbe, List.map_nil]

end TerminalSymbolicNode

namespace DescentPlan

variable (D : DescentPlan k M m roots n)

def terminalSymbolicForest (literals : RootLiterals k M m roots) : List (TerminalSymbolicNode D) :=
  forestLayers (fun p => p.children literals) k (List.ofFn TerminalSymbolicNode.root)

theorem map_toProbe_terminalSymbolicForest (literals : RootLiterals k M m roots) :
    (D.terminalSymbolicForest literals).map (fun n => n.toProbe literals) = D.probeForest literals := by
  have main (fuel : ℕ) (nodes : List (TerminalSymbolicNode D)) :
      (forestLayers (fun p => p.children literals) fuel nodes).map (fun n => n.toProbe literals) =
        forestLayers ProbeNode.children fuel (nodes.map (fun n => n.toProbe literals)) := by
    induction fuel generalizing nodes with
    | zero => rfl
    | succ fuel ih =>
      simp only [forestLayers, List.map_append, ih, List.map_flatMap, TerminalSymbolicNode.map_toProbe_children,
        List.flatMap_map]
  unfold terminalSymbolicForest probeForest
  rw [main, List.map_ofFn]
  simp only [Function.comp_def, TerminalSymbolicNode.toProbe_root]

theorem map_publicShape_terminalSymbolicForest (literals : RootLiterals k M m roots) (hd : D.direct = false) :
    (D.terminalSymbolicForest literals).map TerminalSymbolicNode.publicShape = D.forestShapes := by
  change (D.terminalSymbolicForest literals).map (ProbeNode.publicShape ∘ (fun n => n.toProbe literals)) = _
  rw [← List.map_map, map_toProbe_terminalSymbolicForest, D.map_publicShape_probeForest literals hd]

end DescentPlan

end Obfuscation.FE1

end
