module

public import Obfuscation.Defs.Bilinear.Forest

/-!
Outside Lean: none.

Checks that the round counts all edges of a forest node's address, hence bounds the weighted level.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private theorem forestChild_round_path {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) {parent child : ForestNode s M m roots n}
    (hc : child ∈ parent.children a W weights hM hA) :
    child.round.val = parent.round.val + 1 ∧ child.address.path.length = parent.address.path.length + 1 := by
  rcases parent with ⟨round, address, S⟩
  unfold ForestNode.children at hc
  split at hc
  · dsimp only at hc
    simp only [List.mem_filter, List.mem_cons, List.mem_flatMap, List.mem_map] at hc
    rcases hc.1 with e | ⟨inv, _, i, _, j, _, e⟩
    · subst child
      exact ⟨rfl, by simp [ForestNode.subtraction, ForestAddress.child]⟩
    · subst child
      exact ⟨rfl, by simp [ForestNode.weighted, ForestAddress.child]⟩
  · exact (List.not_mem_nil hc).elim

private theorem forestLayers_path {k M m roots n : ℕ} {s : Schedule k}
    (next : ForestNode s M m roots n → List (ForestNode s M m roots n))
    (hStep : ∀ parent child, child ∈ next parent →
      child.round.val = parent.round.val + 1 ∧ child.address.path.length = parent.address.path.length + 1)
    (fuel : ℕ) (layer : List (ForestNode s M m roots n))
    (hLayer : ∀ node ∈ layer, node.address.path.length = node.round.val) :
    ∀ node ∈ forestLayers next fuel layer, node.address.path.length = node.round.val := by
  induction fuel generalizing layer with
  | zero => simp [forestLayers]
  | succ fuel ih =>
    intro node hnode
    rw [forestLayers, List.mem_append] at hnode
    rcases hnode with hn | hn
    · exact hLayer node hn
    · apply ih _ _ node hn
      intro child hc
      obtain ⟨parent, hp, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨hr, hl⟩ := hStep parent child hc
      rw [hl, hr, hLayer parent hp]

theorem descentForest_path_length {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m)
    {node : ForestNode s M m roots n} (hn : node ∈ descentForest s a W weights hk hM hA X) :
    node.address.path.length = node.round.val := by
  refine forestLayers_path _ (fun _ _ h => forestChild_round_path a W weights hM hA h) _ _ ?_ node hn
  intro root h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  rfl

theorem descentForest_level_le_round {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m)
    {node : ForestNode s M m roots n} (hn : node ∈ descentForest s a W weights hk hM hA X) :
    node.level ≤ node.round.val := by
  rw [← descentForest_path_length a W weights hk hM hA X hn]
  exact List.countP_le_length

end Obfuscation.Bilinear

end
