module

public import Obfuscation.Lib.Bilinear.ForestPopulation

/-!
Outside Lean: none.

Checks the state invariants and shape independence of a descent forest, including zero-bit weights.
The forest induction is the one used for lem:descent-terminates.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private theorem child_invariants {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) {parent child : ForestNode s M m roots n}
    (hc : child ∈ parent.children a W weights hM hA) :
    child.round.val = parent.round.val + 1 ∧
      child.address.path.length = parent.address.path.length + 1 ∧
      (parent.state.Bit → parent.state.Pop s →
        child.state.Reduced ∧ child.state.Bit ∧ child.state.Pop s) := by
  rcases parent with ⟨round, address, S⟩
  unfold ForestNode.children at hc
  split at hc
  · rename_i h
    let ν : Step k := ⟨round.val, h⟩
    dsimp only at hc
    simp only [List.mem_filter, List.mem_cons, List.mem_flatMap, List.mem_map] at hc
    rcases hc.1 with e | ⟨inv, _, i, _, j, _, e⟩
    · subst child
      exact ⟨rfl, by simp [ForestNode.subtraction, ForestAddress.child],
        crossChild_invariants s ν (a address.root) S⟩
    · subst child
      exact ⟨rfl, by simp [ForestNode.weighted, ForestAddress.child],
        fun hbit hPop => weightedChild_invariants s ν (a address.root) S _ _ i j hbit hPop⟩
  · exact (List.not_mem_nil hc).elim

private theorem all_forestLayers {Node : Type} (next : Node → List Node) (P : Node → Prop)
    (hStep : ∀ parent child, child ∈ next parent → P parent → P child)
    (fuel : ℕ) (layer : List Node) (hLayer : ∀ node ∈ layer, P node) :
    ∀ node ∈ forestLayers next fuel layer, P node := by
  induction fuel generalizing layer with
  | zero => simp [forestLayers]
  | succ fuel ih =>
    intro node hnode
    rw [forestLayers, List.mem_append] at hnode
    rcases hnode with h | h
    · exact hLayer node h
    · apply ih _ _ node h
      intro child hc
      obtain ⟨parent, hp, hchild⟩ := List.mem_flatMap.mp hc
      exact hStep parent child hchild (hLayer parent hp)

private theorem map_generations {Node Public : Type} (project : Node → Public)
    (next next' : Node → List Node)
    (hNext : ∀ parent parent', project parent = project parent' →
      (next parent).map project = (next' parent').map project)
    (fuel : ℕ) (layer layer' : List Node) (hLayer : layer.map project = layer'.map project) :
    (forestLayers next fuel layer).map project = (forestLayers next' fuel layer').map project := by
  have hFlat : ∀ (front front' : List Node), front.map project = front'.map project →
      (front.flatMap next).map project = (front'.flatMap next').map project := by
    intro front
    induction front with
    | nil => intro front' e; cases front' <;> simp_all
    | cons parent front ih =>
      intro front' e
      cases front' with
      | nil => simp at e
      | cons parent' front' =>
        simp only [List.map_cons, List.cons.injEq] at e
        simp only [List.flatMap_cons, List.map_append, hNext _ _ e.1, ih _ e.2]
  induction fuel generalizing layer layer' with
  | zero => rfl
  | succ fuel ih =>
    simp only [forestLayers, List.map_append, hLayer,
      ih _ _ (hFlat layer layer' hLayer)]

private theorem publicShape_filter {k M m roots n : ℕ} {s : Schedule k}
    (nodes : List (ForestNode s M m roots n)) :
    forestPublicShape (nodes.filter fun n => decide (0 < n.state.cellCount)) =
    (forestPublicShape nodes).filter fun node =>
      decide (0 < node.shape.cellCount (s.B M node.round)) := by
  exact (List.filter_map (f := ForestNode.publicShape)
    (p := fun node => decide (0 < node.shape.cellCount (s.B M node.round)))).symm

private theorem children_publicShape {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights weights' : ForestWeights s a W n) (hM : 0 < M) (hA : s.Admissible)
    (parent parent' : ForestNode s M m roots n) (h : parent.publicShape = parent'.publicShape) :
    forestPublicShape (parent.children a W weights hM hA) =
      forestPublicShape (parent'.children a W weights' hM hA) := by
  rcases parent with ⟨round, address, ⟨shape, hw, multiplier, table⟩⟩
  rcases parent' with ⟨round', address', ⟨shape', hw', multiplier', table'⟩⟩
  have eround : round = round' := congrArg ForestNodeShape.round h
  have eaddress : address = address' := congrArg ForestNodeShape.address h
  have eshape : shape = shape' := congrArg ForestNodeShape.shape h
  subst round' address' shape'
  unfold ForestNode.children
  by_cases hn : round.val < k - 1
  · simp only [dite_eq_left hn, publicShape_filter]
    simp only [forestPublicShape, List.map_cons, List.map_flatMap, List.map_map]
    rfl
  · simp only [dite_eq_right hn]

theorem descentForest_state_invariants {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m)
    (hX : ∀ root, BitArrays (X root)) :
    ∀ node ∈ descentForest s a W weights hk hM hA X, node.state.Reduced ∧ node.state.Bit ∧ node.state.Pop s := by
  let next := ForestNode.children a W weights hM hA
  let good (node : ForestNode s M m roots n) := node.state.Reduced ∧ node.state.Bit ∧ node.state.Pop s
  refine all_forestLayers next good ?_ k _ ?_
  · intro parent child hc hp
    exact (child_invariants a W weights hM hA hc).2.2 hp.2.1 hp.2.2
  · intro node hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    exact forestRoot_invariants s hk hM i (X i) (hX i)

theorem descentForest_shape_eq {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m) :
    forestPublicShape (descentForest s a W weights hk hM hA X) = descentForestShape s a W n hk hM hA := by
  unfold descentForestShape descentForest forestPublicShape
  apply map_generations ForestNode.publicShape _ _
  · intro p q h
    exact children_publicShape a W _ _ hM hA p q h
  · simp only [List.map_ofFn]
    rfl

end Obfuscation.Bilinear

end
