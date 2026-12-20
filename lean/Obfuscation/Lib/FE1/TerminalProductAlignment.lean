module

public import Obfuscation.Lib.FE1.TerminalProductObservations
import Obfuscation.Lib.FE1.DescentLayoutLaw
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
Outside Lean: Lean's list lookup, `List.filter_map`, and sigma equality laws.
Checks alignment of the symbolic terminal forest with the frozen level layout
and its concrete arithmetic probe states.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork

variable {k M m roots n : ℕ}

namespace TerminalSymbolicNode

variable {D : DescentPlan k M m roots n}

def atShape (S : TerminalSymbolicNode D) (p : ForestNodeShape k M roots n) (h : S.publicShape = p) :
    TerminalSymbolicNode D :=
  ⟨p.round, p.address, ⟨p.shape, D.schedule.B_pos M p.round,
    h ▸ S.state.multiplier, h ▸ S.state.column, h ▸ S.state.weight⟩⟩

theorem atShape_eq (S : TerminalSymbolicNode D) (p : ForestNodeShape k M roots n) (h : S.publicShape = p) :
    S.atShape p h = S := by
  cases h
  cases S with
  | mk round address state =>
    cases state
    rfl

end TerminalSymbolicNode

namespace DescentPlan

variable (D : DescentPlan k M m roots n)

def terminalProductNodes (literals : RootLiterals k M m roots) (t : ℕ) : List (TerminalSymbolicNode D) :=
  (D.terminalSymbolicForest literals).filter fun node => decide (node.address.level = t)

theorem terminalProductNodes_shape (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ) :
    (D.terminalProductNodes literals t).map TerminalSymbolicNode.publicShape = descentLevelShapes D.forestShapes t := by
  rw [descentLevelShapes, ← D.map_publicShape_terminalSymbolicForest literals hd, List.filter_map]
  rfl

theorem terminalProductNodes_length (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ) :
    (D.terminalProductNodes literals t).length = (D.levelLayout t).count := by
  simpa only [List.length_map, levelLayout, descentLevelLayout] using congrArg List.length (D.terminalProductNodes_shape literals hd t)

theorem terminalProductNode_eq_shape (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ)
    (i : Fin (D.levelLayout t).count) :
    let node := (D.terminalProductNodes literals t).get (Fin.cast (D.terminalProductNodes_length literals hd t).symm i)
    node.publicShape = (descentLevelShapes D.forestShapes t).get i := by
  have hs := D.terminalProductNodes_shape literals hd t
  have h := congrArg (fun l : List (ForestNodeShape k M roots n) => l[i.val]?) hs
  have hi : i.val < (D.terminalProductNodes literals t).length :=
    (Fin.cast (D.terminalProductNodes_length literals hd t).symm i).isLt
  have hj : i.val < (descentLevelShapes D.forestShapes t).length := i.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some] at h
  exact Option.some.inj h

def terminalProductNode (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ)
    (i : Fin (D.levelLayout t).count) : TerminalSymbolicNode D :=
  let node := (D.terminalProductNodes literals t).get (Fin.cast (D.terminalProductNodes_length literals hd t).symm i)
  node.atShape ((descentLevelShapes D.forestShapes t).get i) (D.terminalProductNode_eq_shape literals hd t i)

theorem terminalProductMember_eq (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ)
    (i : Fin (D.levelLayout t).count) :
    ((D.terminalProductNodes literals t).map TerminalSymbolicNode.rawProductMember).getD i.val ((0, 0), []) =
      (D.terminalProductNode literals hd t i).rawProductMember := by
  have h : i.val < ((D.terminalProductNodes literals t).map TerminalSymbolicNode.rawProductMember).length := by
    rw [List.length_map, terminalProductNodes_length D literals hd t]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_map, terminalProductNode, TerminalSymbolicNode.atShape_eq]
  rfl

private theorem terminalProductNodes_eval (literals : RootLiterals k M m roots) (t : ℕ) (read : PointerRead) :
    (D.terminalProductNodes literals t).map (fun node => (node.toProbe literals).eval read) =
      levelNodes (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t := by
  let eval := fun node : TerminalSymbolicNode D => (node.toProbe literals).eval read
  let test := fun node : ForestNode D.schedule M m roots n => decide (node.level = t)
  change ((D.terminalSymbolicForest literals).filter (test ∘ eval)).map eval = _
  rw [← List.filter_map]
  have h : (D.terminalSymbolicForest literals).map eval = _ :=
    calc
      _ = ((D.terminalSymbolicForest literals).map (fun node => node.toProbe literals)).map
        (fun node => node.eval read) := (List.map_map ..).symm
      _ = D.numericalForest (D.probeWeights read) (probeArrays literals read) := by
        rw [D.map_toProbe_terminalSymbolicForest, D.map_eval_probeForest]
  rw [h]
  rfl

private theorem terminalProductForest_shape (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (read : PointerRead) :
    forestPublicShape (D.numericalForest (D.probeWeights read) (probeArrays literals read)) = D.forestShapes := by
  rw [← D.map_eval_probeForest literals read, forestPublicShape, List.map_map,
    ← D.map_publicShape_probeForest literals hd]
  rfl

set_option maxHeartbeats 700000 in
theorem terminalProductNode_eval (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ)
    (i : Fin (D.levelLayout t).count) (read : PointerRead) :
    let S := D.terminalProductNode literals hd t i
    S.state.eval (literals S.address.root) read = (D.levelLayout t).state
      (D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))) i := by
  let S := D.terminalProductNode literals hd t i
  let level := D.terminalProductNodes literals t
  let j := Fin.cast (D.terminalProductNodes_length literals hd t).symm i
  let forest := D.numericalForest (D.probeWeights read) (probeArrays literals read)
  let L := D.levelLayout t
  have hs := D.terminalProductForest_shape literals hd read
  have hNode : (S.toProbe literals).eval read = descentLevelNode hs t i := by
    have h := congrArg (fun l : List (ForestNode D.schedule M m roots n) => l[i.val]?)
      (D.terminalProductNodes_eval literals t read)
    have hj : i.val < level.length := j.isLt
    have hi : i.val < (levelNodes forest t).length := (Fin.cast (descentLevelLength hs t).symm i).isLt
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, Option.map_some] at h
    unfold S terminalProductNode
    rw [TerminalSymbolicNode.atShape_eq]
    exact Option.some.inj h
  have hp : RealisationLayout.packState (S.state.eval (literals S.address.root) read) =
      RealisationLayout.packState (L.state (D.statesAt t forest) i) := by
    have hp' := (descentLevelState_pack hs t i).symm
    have hState : D.statesAt t forest = descentLevelStates forest D.forestShapes hs t := by
      unfold statesAt
      exact dite_eq_left hs
    rw [hState]
    exact (congrArg (fun N : ForestNode D.schedule M m roots n => RealisationLayout.packState N.state) hNode).trans hp'
  exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hp).2)).2

end DescentPlan

end Obfuscation.FE1

end
