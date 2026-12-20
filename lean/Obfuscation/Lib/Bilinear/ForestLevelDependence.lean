module

public import Obfuscation.Defs.Bilinear.Forest
import Obfuscation.Lib.Bilinear.ForestStructure

/-!
Outside Lean: Lean's `List.filter_flatMap`, `List.filter_filter`,
`List.countP_append`, `List.mem_flatMap`, and `List.mem_map`.
Checks that truncating the forest at a weighted level discards any dependence
on weights chosen at or after that level. Subtraction edges keep their level.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

variable {k M m roots n : ℕ} {s : Schedule k}

private theorem child_level_mono (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights : ForestWeights s a W n) (hM : 0 < M) (hA : s.Admissible)
    {parent child : ForestNode s M m roots n} (h : child ∈ parent.children a W weights hM hA) :
    parent.level ≤ child.level := by
  obtain ⟨edge, path⟩ := (ForestNode.child_membership_data a W weights hM hA h).1
  change parent.address.level ≤ child.address.level
  rw [path]
  simp only [ForestAddress.child, ForestAddress.level, List.countP_append]
  exact Nat.le_add_right _ _

private theorem project_flatMap {α : Type} (keep : α → Bool) (next : α → List α)
    (out : ∀ x, keep x = false → (next x).filter keep = []) (layer : List α) :
    (layer.flatMap next).filter keep = (layer.filter keep).flatMap (fun x => (next x).filter keep) := by
  induction layer with
  | nil => rfl
  | cons x layer ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    cases hx : keep x
    · simp only [Bool.false_eq_true, ↓reduceIte, out x hx, List.nil_append]
    · simp only [↓reduceIte, List.flatMap_cons]

private theorem forestLayers_project_congr {α : Type} (keep : α → Bool)
    (next next' : α → List α)
    (out : ∀ x, keep x = false → (next x).filter keep = [])
    (out' : ∀ x, keep x = false → (next' x).filter keep = [])
    (same : ∀ x, (next x).filter keep = (next' x).filter keep)
    (fuel : ℕ) (layer layer' : List α) (start : layer.filter keep = layer'.filter keep) :
    (forestLayers next fuel layer).filter keep = (forestLayers next' fuel layer').filter keep := by
  induction fuel generalizing layer layer' with
  | zero => rfl
  | succ fuel ih =>
    simp only [forestLayers, List.filter_append, start]
    congr 1
    apply ih
    rw [project_flatMap keep next out, project_flatMap keep next' out', start]
    simp only [same]

private theorem children_filtered_eq (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights weights' : ForestWeights s a W n) (hM : 0 < M) (hA : s.Admissible)
    (cutoff : ℕ) (parent : ForestNode s M m roots n)
    (same : ∀ address, address.level < cutoff → ∀ step shape i, weights address step shape i = weights' address step shape i) :
    (parent.children a W weights hM hA).filter (fun child => decide (child.level ≤ cutoff)) =
    (parent.children a W weights' hM hA).filter (fun child => decide (child.level ≤ cutoff)) := by
  unfold ForestNode.children
  split
  next h =>
    dsimp only
    by_cases active : parent.address.level < cutoff
    · simp only [same parent.address active]
    · let ν : Step k := ⟨parent.round.val, h⟩
      let maps := a parent.address.root
      let dvd := s.B_dvd_of_admissible M hM hA ν
      let sub := ForestNode.subtraction s ν maps parent.address parent.state
      let weighted (w : ForestWeights s a W n) :=
        (List.finRange (invocationCount s maps W ν parent.state.shape)).flatMap fun invocation =>
          (List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
            ForestNode.weighted s ν maps parent.address parent.state dvd invocation.val
              (w parent.address ν parent.state.shape invocation) i j
      let keep := fun child : ForestNode s M m roots n => decide (child.level ≤ cutoff)
      let nonempty := fun child : ForestNode s M m roots n => decide (0 < child.state.cellCount)
      change ((sub :: weighted weights).filter nonempty).filter keep = ((sub :: weighted weights').filter nonempty).filter keep
      have discard (w : ForestWeights s a W n) : (weighted w).filter (fun node => keep node && nonempty node) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro child hc
        unfold weighted at hc
        simp only [List.mem_flatMap, List.mem_map] at hc
        obtain ⟨i, _, j, _, b, _, rfl⟩ := hc
        have lev : (ForestNode.weighted s ν maps parent.address parent.state dvd i.val
            (w parent.address ν parent.state.shape i) j b).level = parent.address.level + 1 := by
          simp only [ForestNode.level, ForestNode.weighted, ForestAddress.child, ForestAddress.level,
            List.countP_append, List.countP_cons, List.countP_nil, ↓reduceIte, Nat.zero_add]
        have over : ¬parent.address.level + 1 ≤ cutoff := by omega
        have rejected : keep (ForestNode.weighted s ν maps parent.address parent.state dvd i.val
            (w parent.address ν parent.state.shape i) j b) = false := by
          unfold keep
          rw [lev, decide_eq_false over]
        simp only [rejected, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      rw [List.filter_filter, List.filter_filter]
      simp only [List.filter_cons, discard]
  next => rfl

/-- The part of the forest up through the cutoff depends only on the weights
read at parent addresses strictly below it. -/
theorem descentForest_filter_level_congr (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights weights' : ForestWeights s a W n) (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible)
    (arrays : Fin roots → Arrays k M m) (cutoff : ℕ)
    (same : ∀ address, address.level < cutoff → ∀ step shape i, weights address step shape i = weights' address step shape i) :
    (descentForest s a W weights hk hM hA arrays).filter (fun child => decide (child.level ≤ cutoff)) =
      (descentForest s a W weights' hk hM hA arrays).filter (fun child => decide (child.level ≤ cutoff)) := by
  have out (w : ForestWeights s a W n) (parent : ForestNode s M m roots n) (above : decide (parent.level ≤ cutoff) = false) :
      (parent.children a W w hM hA).filter (fun child => decide (child.level ≤ cutoff)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro child hchild
    have hle := child_level_mono a W w hM hA hchild
    exact fun yes => (of_decide_eq_false above) (hle.trans (of_decide_eq_true yes))
  unfold descentForest
  exact forestLayers_project_congr _ _ _ (out weights) (out weights')
    (fun parent => children_filtered_eq a W weights weights' hM hA cutoff parent same) _ _ _ rfl

/-- A fixed level depends only on weights sampled at preceding levels. -/
theorem descentForest_levelNodes_congr (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights weights' : ForestWeights s a W n) (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible)
    (arrays : Fin roots → Arrays k M m) {t cutoff : ℕ} (hle : t ≤ cutoff)
    (same : ∀ address, address.level < cutoff → ∀ step shape i, weights address step shape i = weights' address step shape i) :
    levelNodes (descentForest s a W weights hk hM hA arrays) t =
    levelNodes (descentForest s a W weights' hk hM hA arrays) t := by
  have h := congrArg (fun nodes : List (ForestNode s M m roots n) => levelNodes nodes t)
    (descentForest_filter_level_congr a W weights weights' hk hM hA arrays cutoff same)
  have prune (nodes : List (ForestNode s M m roots n)) :
      levelNodes (nodes.filter (fun child => decide (child.level ≤ cutoff))) t = levelNodes nodes t := by
    unfold levelNodes
    rw [List.filter_filter]
    congr 1
    funext child
    by_cases hs : child.level = t
    · simpa only [hs, decide_true, Bool.true_and] using (decide_eq_true hle)
    · simp [hs]
  rwa [prune, prune] at h

end Obfuscation.Bilinear

end
