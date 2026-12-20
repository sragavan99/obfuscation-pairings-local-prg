module

public import Obfuscation.Statements.lem_descent_terminates
public import Obfuscation.Lib.Bilinear.ForestPopulation

/-!
Outside Lean: none.

The forest traversals use Lean's list induction and the population and
bit-state invariants from Obfuscation.Lib.Bilinear.ForestPopulation.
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

private theorem subtraction_mem_children {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) (parent : ForestNode s M m roots n)
    (ν : Step k) (h : parent.round = ν.round) :
    let child := ForestNode.subtraction s ν (a parent.address.root) parent.address
      (Eq.rec (motive := fun r _ => State M m r (s.B M r)) parent.state h)
    0 < child.state.cellCount → child ∈ parent.children a W weights hM hA := by
  rcases parent with ⟨round, address, S⟩
  dsimp only at h ⊢
  subst round
  intro hcells
  unfold ForestNode.children
  split
  · exact List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hcells⟩
  · rename_i hlast
    exact (hlast ν.isLt).elim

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

private theorem child_mem_forestLayers {k M m roots n : ℕ} {s : Schedule k}
    (next : ForestNode s M m roots n → List (ForestNode s M m roots n))
    (hStep : ∀ parent child, child ∈ next parent → child.round.val = parent.round.val + 1)
    (fuel : ℕ) (layer : List (ForestNode s M m roots n))
    (hLayer : ∀ node ∈ layer, node.round.val + fuel = k)
    {parent child : ForestNode s M m roots n} (hp : parent ∈ forestLayers next fuel layer)
    (hc : child ∈ next parent) :
    child ∈ forestLayers next fuel layer := by
  induction fuel generalizing layer with
  | zero => simp [forestLayers] at hp
  | succ fuel ih =>
    rw [forestLayers, List.mem_append] at hp ⊢
    apply Or.inr
    rcases hp with hp | hp
    · have hParent := hLayer parent hp
      have hChild := hStep parent child hc
      cases fuel with
      | zero =>
        have hRound := child.round.isLt
        omega
      | succ fuel =>
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨parent, hp, hc⟩)
    · refine ih (layer.flatMap next) ?_ hp
      intro node hn
      obtain ⟨prev, hprev, hn'⟩ := List.mem_flatMap.mp hn
      have hPrev := hLayer prev hprev
      have hRound := hStep prev node hn'
      omega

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

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem lem_descent_terminates : Statements.lem_descent_terminates := by
  intro k M m α δ s hA roots n a _ W weights X hX
  let next := ForestNode.children a W weights δ.rows_pos hA
  let layer : List (ForestNode s M m roots n) :=
    List.ofFn fun i => ForestNode.root s δ.rounds_pos δ.rows_pos i (X i)
  let F := descentForest s a W weights δ.rounds_pos δ.rows_pos hA X
  let shape := descentForestShape s a W n δ.rounds_pos δ.rows_pos hA
  let good (node : ForestNode s M m roots n) : Prop :=
    (node.state.Reduced ∧ node.state.Bit ∧ node.state.Pop s) ∧
      node.round.val = node.address.path.length
  have hStep (parent child : ForestNode s M m roots n) (hc : child ∈ next parent) :=
    child_invariants a W weights δ.rows_pos hA hc
  have hGood : ∀ node ∈ F, good node := by
    refine all_forestLayers next good ?_ k layer ?_
    · intro p c hc hp
      have step := hStep p c hc
      refine ⟨step.2.2 hp.1.2.1 hp.1.2.2, ?_⟩
      calc
        c.round.val = p.round.val + 1 := step.1
        _ = p.address.path.length + 1 := congrArg (fun m => m + 1) hp.2
        _ = c.address.path.length := step.2.1.symm
    · intro node hn
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
      exact ⟨forestRoot_invariants s δ.rounds_pos δ.rows_pos i (X i) (hX i), rfl⟩
  have hClosed (parent child : ForestNode s M m roots n) (hp : parent ∈ F)
      (hc : child ∈ next parent) : child ∈ F := by
    apply child_mem_forestLayers next (fun p c h => (hStep p c h).1) k layer _ hp hc
    intro node hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    exact Nat.zero_add k
  have hShape : forestPublicShape F = shape := by
    unfold F shape descentForestShape descentForest forestPublicShape
    apply map_generations ForestNode.publicShape _ _
    · intro p q h
      exact children_publicShape a W _ _ δ.rows_pos hA p q h
    · simp only [List.map_ofFn]
      rfl
  refine ⟨?_, ?_, ?_, hShape, congrArg (forestRoundIndices s a δ.rows_pos hA) hShape⟩
  · intro node hp
    have hn := hGood node hp
    have hlen : node.level ≤ node.address.path.length := List.countP_le_length
    have hk := node.round.isLt
    exact ⟨hn.1.1, hn.1.2.1, hn.1.2.2, hn.2.symm ▸ hlen, by omega, by omega⟩
  · intro p hp c hc h
    obtain ⟨edge, e⟩ := h
    rw [(hGood c hc).2, (hGood p hp).2, e]
    simp [ForestAddress.child]
  · intro t p hp ν h
    dsimp only
    intro hcells
    let sub := ForestNode.subtraction s ν (a p.address.root) p.address
      (Eq.rec (motive := fun r _ => State M m r (s.B M r)) p.state h)
    have hpmem : p ∈ F := (List.mem_filter.mp hp).1
    have hpt : p.level = t := of_decide_eq_true (List.mem_filter.mp hp).2
    have hcmem : sub ∈ next p := subtraction_mem_children a W weights δ.rows_pos hA p ν h hcells
    have hlevel : sub.level = p.level := by
      simp [sub, ForestNode.level, ForestNode.subtraction, ForestAddress.child, ForestAddress.level]
    exact List.mem_filter.mpr ⟨hClosed p sub hpmem hcmem, decide_eq_true (hlevel.trans hpt)⟩

end Obfuscation

end
