module

public import Obfuscation.Lib.FE1.InstructionCandidates
import Obfuscation.Lib.Bilinear.ForestDepthLaw
import Obfuscation.Lib.Bilinear.ForestStateLaw
import Obfuscation.Lib.Bilinear.ForestStructure

/-!
Checks that the literal products follow the same public forest as the
numerical descent for every assignment of the pointer bits.
Outside Lean: Lean core List.map_filter, List.map_flatMap, List.map_ofFn,
and the list membership equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ}

/-- A forest node whose coordinates are functions of the pointer readout. -/
structure ProbeNode (D : DescentPlan k M m roots pBits) where
  round : Fin k
  address : ForestAddress roots pBits
  state : ProbeState k M m round (D.schedule.B M round)

namespace ProbeNode

variable {D : DescentPlan k M m roots pBits} (node : ProbeNode D)

def eval (read : PointerRead) : ForestNode D.schedule M m roots pBits :=
  ⟨node.round, node.address, node.state.eval read⟩

def publicShape : ForestNodeShape k M roots pBits :=
  ⟨node.round, node.address, node.state.shape⟩

def root (literals : RootLiterals k M m roots) (i : Fin roots) : ProbeNode D :=
  ⟨firstRound D.roundsPos, ⟨i, []⟩, ProbeState.root D.schedule D.roundsPos D.rowsPos literals i⟩

def subtraction (ν : Step k) (address : ForestAddress roots pBits)
    (S : ProbeState k M m ν.round (D.schedule.B M ν.round)) : ProbeNode D :=
  ⟨ν.next, address.child .subtraction, S.cross ν (D.addresses address.root)⟩

def weighted (ν : Step k) (address : ForestAddress roots pBits)
    (S : ProbeState k M m ν.round (D.schedule.B M ν.round))
    (hdiv : D.schedule.B M ν.next ∣ D.schedule.B M ν.round)
    (invocation : Fin (invocationCount D.schedule (D.addresses address.root) D.rule ν S.shape))
    (j₁ j₂ : Fin pBits) : ProbeNode D :=
  ⟨ν.next, address.child (.weighted invocation.val j₁ j₂),
    S.weighted ν (D.addresses address.root) hdiv
      (fun read => D.probeWeights read address ν S.shape invocation) j₁ j₂⟩

def childrenAt (hr : node.round.val < k - 1) : List (ProbeNode D) :=
  let ν : Step k := ⟨node.round.val, hr⟩
  let div := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν
  let sub := ProbeNode.subtraction ν node.address node.state
  let weighted :=
    (List.finRange (invocationCount D.schedule (D.addresses node.address.root) D.rule ν
      node.state.shape)).flatMap fun invocation =>
      (List.finRange pBits).flatMap fun j₁ =>
        (List.finRange pBits).map fun j₂ =>
          ProbeNode.weighted ν node.address node.state div invocation j₁ j₂
  sub :: weighted

def children : List (ProbeNode D) :=
  if hr : node.round.val < k - 1 then
    (node.childrenAt hr).filter fun child => decide
      (0 < child.state.shape.cellCount (D.schedule.B M child.round))
  else []

theorem map_eval_children (read : PointerRead) :
    node.children.map (fun child => child.eval read) =
      (node.eval read).children D.addresses D.rule (D.probeWeights read) D.rowsPos D.admissible := by
  by_cases hr : node.round.val < k - 1
  · let next := fun child : ProbeNode D => child.eval read
    let p := fun child : ForestNode D.schedule M m roots pBits => decide (0 < child.state.cellCount)
    have hFilter : ((node.childrenAt hr).filter (p ∘ next)).map next =
        ((node.childrenAt hr).map next).filter p := List.filter_map.symm
    have hr' : (node.eval read).round.val < k - 1 := hr
    simp only [children, ForestNode.children, dite_eq_left hr, dite_eq_left hr']
    refine hFilter.trans ?_
    simp only [childrenAt, List.map_cons, List.map_flatMap, List.map_map]
    rfl
  · have hr' : ¬(node.eval read).round.val < k - 1 := hr
    simp only [children, ForestNode.children, dite_eq_right hr, dite_eq_right hr', List.map_nil]

end ProbeNode

namespace DescentPlan

variable (D : DescentPlan k M m roots pBits)

def probeForest (literals : RootLiterals k M m roots) : List (ProbeNode D) :=
  forestLayers ProbeNode.children k (List.ofFn (ProbeNode.root literals))

private theorem map_eval_layers (read : PointerRead) (fuel : ℕ) (nodes : List (ProbeNode D)) :
    (forestLayers ProbeNode.children fuel nodes).map (fun node => node.eval read) =
      forestLayers (ForestNode.children D.addresses D.rule (D.probeWeights read) D.rowsPos D.admissible)
        fuel (nodes.map fun node => node.eval read) := by
  induction fuel generalizing nodes with
  | zero => rfl
  | succ fuel ih =>
    simp only [forestLayers, List.map_append, ih, List.map_flatMap, ProbeNode.map_eval_children]
    simp only [List.flatMap_map]

theorem map_eval_probeForest (literals : RootLiterals k M m roots) (read : PointerRead) :
    (D.probeForest literals).map (fun node => node.eval read) =
      D.numericalForest (D.probeWeights read) (probeArrays literals read) := by
  unfold probeForest numericalForest descentForest
  rw [map_eval_layers, List.map_ofFn]
  rfl

theorem map_publicShape_probeForest (literals : RootLiterals k M m roots) (hd : D.direct = false) :
    (D.probeForest literals).map ProbeNode.publicShape = D.forestShapes := by
  let read : PointerRead := fun _ => false
  have h := congrArg forestPublicShape (D.map_eval_probeForest literals read)
  have he : forestPublicShape (D.numericalForest (D.probeWeights read) (probeArrays literals read)) =
      D.forestShapes := by
    unfold numericalForest forestShapes
    rw [hd]
    exact descentForest_shape_eq D.addresses D.rule (D.probeWeights read) D.roundsPos D.rowsPos
      D.admissible (probeArrays literals read)
  exact List.map_map.symm.trans (h.trans he)

private theorem probeForest_node_data (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (node : ProbeNode D) (hn : node ∈ D.probeForest literals) :
    node.publicShape ∈ D.forestShapes ∧ node.address.level < k ∧
      (D.forestShapes.map ForestNodeShape.address).Nodup := by
  let read : PointerRead := fun _ => false
  have hp := D.map_publicShape_probeForest literals hd
  have hm : node.eval read ∈ D.numericalForest (D.probeWeights read) (probeArrays literals read) :=
    D.map_eval_probeForest literals read ▸ List.mem_map_of_mem hn
  have hLevel := descentForest_level_le_round D.addresses D.rule (D.probeWeights read)
    D.roundsPos D.rowsPos D.admissible (probeArrays literals read) hm
  have hd' := descentForest_address_nodup D.addresses D.rule (D.probeWeights read)
    D.roundsPos D.rowsPos D.admissible (probeArrays literals read)
  refine ⟨hp ▸ List.mem_map_of_mem hn, hLevel.trans_lt node.round.isLt, ?_⟩
  have hEq : D.forestShapes.map ForestNodeShape.address =
      (D.numericalForest (D.probeWeights read) (probeArrays literals read)).map ForestNode.address := by
    rw [← hp, ← D.map_eval_probeForest literals read, List.map_map, List.map_map]
    rfl
  exact hEq ▸ hd' 

private theorem probeChild_products (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (seeds : List BitPointer) {parent child : ProbeNode D}
    (hp : parent ∈ D.probeForest literals) (hc : child ∈ parent.children)
    (hProducts : parent.state.Products (seeds ++ D.weightPointers)) :
    child.state.Products (seeds ++ D.weightPointers) := by
  obtain ⟨hParent, hLevel, hUnique⟩ := D.probeForest_node_data literals hd parent hp
  unfold ProbeNode.children at hc
  split at hc
  · rename_i hr
    simp only [ProbeNode.childrenAt, List.mem_filter, List.mem_cons, List.mem_flatMap, List.mem_map] at hc
    rcases hc.1 with e | ⟨invocation, _, j₁, _, j₂, _, e⟩
    · subst child
      exact ProbeState.products_cross _ _ _ hProducts
    · subst child
      let ν : Step k := ⟨parent.round.val, hr⟩
      let maps := D.addresses parent.address.root
      let weights := fun read => D.probeWeights read parent.address ν parent.state.shape invocation
      have hBits := D.probeWeight_bits hParent hUnique hr hLevel invocation j₁ j₂ seeds
      exact ProbeState.products_weighted ν maps parent.state
        (D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν) weights j₁ j₂ hBits.1 hBits.2 hProducts
  · exact (List.not_mem_nil hc).elim

private theorem forestLayers_invariant {α : Type} (children : α → List α)
    (good : α → Prop) (fuel : ℕ) (layer : List α)
    (hStep : ∀ parent ∈ forestLayers children fuel layer, ∀ child ∈ children parent, good parent → good child)
    (hRoot : ∀ node ∈ layer, good node) :
    ∀ node ∈ forestLayers children fuel layer, good node := by
  induction fuel generalizing layer with
  | zero => simp [forestLayers]
  | succ fuel ih =>
    intro node hn
    rw [forestLayers, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hRoot node hn
    · refine ih (layer.flatMap children) (fun parent hp child hc goodParent =>
        hStep parent (List.mem_append_right _ hp) child hc goodParent) ?_ node hn
      intro child hc
      obtain ⟨parent, hp, hc⟩ := List.mem_flatMap.mp hc
      exact hStep parent (List.mem_append_left _ hp) child hc (hRoot parent hp)

theorem probeForest_products (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (seeds : List BitPointer) (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) :
    ∀ node ∈ D.probeForest literals, node.state.Products (seeds ++ D.weightPointers) := by
  apply forestLayers_invariant ProbeNode.children (fun node => node.state.Products (seeds ++ D.weightPointers))
  · exact fun parent hp child hc => D.probeChild_products literals hd seeds hp hc
  · intro node hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    exact ProbeState.products_root D.schedule D.roundsPos D.rowsPos literals
      (fun i q a j => List.mem_append_left _ (hLiterals i q a j)) i

end DescentPlan

end Obfuscation.FE1

end
