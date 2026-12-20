module

public import Obfuscation.Defs.Bilinear.Forest

/-!
Outside Lean: none.

Checks the generation filters used in lem:forest-count and lem:count.
-/

@[expose] public section

namespace Obfuscation.Bilinear

private theorem forest_round_lower {Node : Type} (next : Node → List Node)
    (round : Node → ℕ) (advance : ∀ p c, c ∈ next p → round c = round p + 1)
    (fuel start : ℕ) (front : List Node) (hFront : ∀ p ∈ front, round p = start) :
    ∀ p ∈ forestLayers next fuel front, start ≤ round p := by
  induction fuel generalizing start front with
  | zero => simp [forestLayers]
  | succ fuel ih =>
    intro p hp
    rw [forestLayers, List.mem_append] at hp
    rcases hp with hp | hp
    · rw [hFront p hp]
    · have hl := ih (start + 1) (front.flatMap next) (fun c hc => by
        obtain ⟨par, hpar, hchild⟩ := List.mem_flatMap.mp hc
        rw [advance par c hchild, hFront par hpar]) p hp
      omega

private theorem forest_round_first {Node : Type} (next : Node → List Node)
    (round : Node → ℕ) (advance : ∀ p c, c ∈ next p → round c = round p + 1)
    (fuel start : ℕ) (front : List Node) (hFront : ∀ p ∈ front, round p = start) :
    ((forestLayers next (fuel + 1) front).filter fun p => decide (round p = start)) = front := by
  rw [forestLayers, List.filter_append, List.filter_eq_self.mpr (fun p hp => by simp [hFront p hp])]
  have hz : ((forestLayers next fuel (front.flatMap next)).filter
      fun p => decide (round p = start)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hl := forest_round_lower next round advance fuel (start + 1) (front.flatMap next)
      (fun c hc => by
        obtain ⟨par, hpar, hchild⟩ := List.mem_flatMap.mp hc
        rw [advance par c hchild, hFront par hpar]) p hp
    simp only [decide_eq_true_eq]
    omega
  simp [hz]

private theorem forest_round_next {Node : Type} (next : Node → List Node)
    (round : Node → ℕ) (advance : ∀ p c, c ∈ next p → round c = round p + 1)
    (fuel start r : ℕ) (front : List Node) (hFront : ∀ p ∈ front, round p = start)
    (hle : start ≤ r) (hlt : r + 1 < start + fuel) :
    ((forestLayers next fuel front).filter fun p => decide (round p = r + 1)) =
      ((forestLayers next fuel front).filter fun p => decide (round p = r)).flatMap next := by
  induction fuel generalizing start front with
  | zero => omega
  | succ fuel ih =>
    have hLayer : ∀ c ∈ front.flatMap next, round c = start + 1 := by
      intro c hc
      obtain ⟨par, hp, hc'⟩ := List.mem_flatMap.mp hc
      rw [advance par c hc', hFront par hp]
    have hEmpty {t : ℕ} (hne : start ≠ t) : (front.filter fun p => decide (round p = t)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp [hFront p hp, hne]
    by_cases he : r = start
    · subst r
      rw [forest_round_first next round advance fuel start front hFront]
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [forestLayers, List.filter_append, hEmpty (by omega), List.nil_append]
        exact forest_round_first next round advance fuel (start + 1) (front.flatMap next) hLayer
    · rw [forestLayers, List.filter_append, List.filter_append, hEmpty (by omega),
        hEmpty (by omega), List.nil_append, List.nil_append]
      exact ih (start + 1) (front.flatMap next) hLayer (by omega) (by omega)

private theorem forest_children_advance {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) (p c : ForestNode s M m roots n)
    (hc : c ∈ p.children a W weights hM hA) : c.round.val = p.round.val + 1 := by
  unfold ForestNode.children at hc
  split at hc
  · dsimp only at hc
    simp only [List.mem_filter, List.mem_cons, List.mem_flatMap, List.mem_map] at hc
    rcases hc.1 with h | ⟨inv, _, b₁, _, b₂, _, h⟩ <;>
      subst c <;> rfl
  · exact (List.not_mem_nil hc).elim

theorem descentForest_first_filter {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m) :
    ((descentForest s a W weights hk hM hA X).filter
      fun p => decide (p.round = firstRound hk)) =
      List.ofFn fun i => ForestNode.root s hk hM i (X i) := by
  unfold descentForest
  simp only [Fin.ext_iff, firstRound]
  have hFirst : ∀ p ∈ (List.ofFn fun i => ForestNode.root s hk hM (n := n) i (X i)),
      p.round.val = 0 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rfl
  have he := forest_round_first (ForestNode.children a W weights hM hA)
    (fun p => p.round.val) (forest_children_advance a W weights hM hA)
    (k - 1) 0 _ hFirst
  rwa [Nat.sub_add_cancel hk] at he

theorem descentForest_step_filter {k M m roots n : ℕ} {s : Schedule k}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m) (v : Step k) :
    ((descentForest s a W weights hk hM hA X).filter fun p => decide (p.round = v.next)) =
      ((descentForest s a W weights hk hM hA X).filter fun p =>
        decide (p.round = v.round)).flatMap (ForestNode.children a W weights hM hA) := by
  unfold descentForest
  simp only [Fin.ext_iff, Step.round, Step.next]
  apply forest_round_next (ForestNode.children a W weights hM hA)
    (fun p => p.round.val) (forest_children_advance a W weights hM hA)
    k 0 v.val
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rfl
  · omega
  · have := v.isLt
    omega

theorem map_sum_flatMap {Node : Type} (f : Node → ℕ) (children : Node → List Node) (ps : List Node) :
    ((ps.flatMap children).map f).sum = (ps.map fun p => ((children p).map f).sum).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

end Obfuscation.Bilinear

end
