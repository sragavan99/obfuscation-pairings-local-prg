module

public import Obfuscation.Defs.Bilinear.Forest
public import Obfuscation.Statements.lem_descent_terminates
public import Obfuscation.Lib.Bilinear.RebucketFacts
public import Mathlib.Data.List.Nodup

/-!
Outside Lean: Mathlib.Data.List.Nodup (`List.nodup_flatMap`,
`List.nodup_append`, `List.Nodup.product`, `List.inj_on_of_nodup_map`).

Checks that canonical forest addresses are unique and characterize parent
and child links. The traversal laws depend only on the public addresses,
the round fuel and the test for a nonempty child.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

namespace ForestAddress

private theorem child_eq {roots n : ℕ} {p q : ForestAddress roots n} {e f : Descent n}
    (h : p.child e = q.child f) : p = q ∧ e = f := by
  have hr := congrArg ForestAddress.root h
  have hp := congrArg ForestAddress.path h
  change p.path ++ [e] = q.path ++ [f] at hp
  have hpath := List.append_inj_left' hp rfl
  have hedge := List.append_inj_right' hp rfl
  exact ⟨by cases p; cases q; cases hr; cases hpath; rfl, List.cons.inj hedge |>.1⟩

private theorem child_path_size {roots n : ℕ} (p : ForestAddress roots n) (e : Descent n) :
    (p.child e).path.length = p.path.length + 1 := by simp [child]

end ForestAddress

namespace ForestNode

variable {k M m roots n : ℕ} {s : Schedule k}

theorem child_membership_data (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights : ForestWeights s a W n) (hM : 0 < M) (hA : s.Admissible)
    {parent child : ForestNode s M m roots n}
    (hc : child ∈ parent.children a W weights hM hA) :
    parent.Follows child ∧ child.round.val = parent.round.val + 1 ∧ 0 < child.state.cellCount := by
  rcases parent with ⟨round, addr, S⟩
  unfold ForestNode.children at hc
  split at hc
  · simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.mem_flatMap,
      List.mem_map] at hc
    rcases hc with ⟨hsub | ⟨inv, _, i, _, j, _, hw⟩, hpos⟩
    · subst child
      exact ⟨⟨.subtraction, rfl⟩, rfl, hpos⟩
    · subst child
      exact ⟨⟨.weighted inv.val i j, rfl⟩, rfl, hpos⟩
  · exact (List.not_mem_nil hc).elim

theorem weighted_mem_children (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights : ForestWeights s a W n) (hM : 0 < M) (hA : s.Admissible)
    (parent : ForestNode s M m roots n) (h : parent.round.val < k - 1) :
    let ν : Step k := ⟨parent.round.val, h⟩
    let maps := a parent.address.root
    let hdiv := s.B_dvd_of_admissible M hM hA ν
    ∀ (i : Fin (invocationCount s maps W ν parent.state.shape)) (gridBit matchingBit : Fin n),
      let child := ForestNode.weighted s ν maps parent.address parent.state hdiv i.val
        (weights parent.address ν parent.state.shape i) gridBit matchingBit
      child ∈ parent.children a W weights hM hA ↔ 0 < child.state.cellCount := by
  rcases parent with ⟨round, addr, S⟩
  dsimp only
  intro i j l
  constructor
  · exact fun hc => (child_membership_data a W weights hM hA hc).2.2
  · intro hc
    unfold ForestNode.children
    rw [dite_eq_left h]
    exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr
        ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨l, List.mem_finRange _, rfl⟩⟩⟩),
      decide_eq_true hc⟩

theorem subtraction_mem_children_of_pos (a : Fin roots → Addresses k M m)
    (W : ForestRule k M) (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) (parent : ForestNode s M m roots n)
    (ν : Step k) (h : parent.round = ν.round) :
    let child := ForestNode.subtraction s ν (a parent.address.root) parent.address
      (Eq.rec (motive := fun r _ => State M m r (s.B M r)) parent.state h)
    0 < child.state.cellCount → child ∈ parent.children a W weights hM hA := by
  rcases parent with ⟨round, addr, S⟩
  dsimp only at h ⊢
  subst round
  intro hcells
  unfold ForestNode.children
  split
  · exact List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hcells⟩
  · rename_i hlast
    exact (hlast ν.isLt).elim

theorem children_eq_nil_of_last (a : Fin roots → Addresses k M m)
    (W : ForestRule k M) (weights : ForestWeights s a W n) (hk : 0 < k)
    (hM : 0 < M) (hA : s.Admissible) (parent : ForestNode s M m roots n)
    (hlast : parent.round = lastRound hk) : parent.children a W weights hM hA = [] := by
  unfold ForestNode.children
  rw [dite_eq_right (by rw [hlast]; exact Nat.lt_irrefl _)]

private theorem subAndWeightedAddressNodup (parent : ForestAddress roots n) (inv : ℕ) :
    (parent.child .subtraction ::
      ((List.finRange inv).flatMap fun i =>
        (List.finRange n).flatMap fun j => (List.finRange n).map fun l =>
          parent.child (.weighted i.val j l))).Nodup := by
  rw [List.nodup_cons]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨l, _, he⟩ := List.mem_map.mp hj
    have impossible := (ForestAddress.child_eq he).2
    cases impossible
  · apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      apply List.nodup_flatMap.mpr
      constructor
      · intro j _
        exact (List.nodup_finRange n).map fun l l' he =>
          (Descent.weighted.inj (ForestAddress.child_eq he).2).2.2
      · apply (List.nodup_finRange n).imp
        intro j j' hne x hx hy
        obtain ⟨l, _, hl⟩ := List.mem_map.mp hx
        obtain ⟨l', _, hl'⟩ := List.mem_map.mp hy
        exact hne (Descent.weighted.inj (ForestAddress.child_eq (hl.trans hl'.symm)).2).2.1
    · apply (List.nodup_finRange inv).imp
      intro i i' hne x hx hy
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hx
      obtain ⟨j', _, hj'⟩ := List.mem_flatMap.mp hy
      obtain ⟨l, _, hl⟩ := List.mem_map.mp hj
      obtain ⟨l', _, hl'⟩ := List.mem_map.mp hj'
      exact hne (Fin.ext (Descent.weighted.inj (ForestAddress.child_eq (hl.trans hl'.symm)).2).1)

private theorem children_address_nodup (a : Fin roots → Addresses k M m)
    (W : ForestRule k M) (weights : ForestWeights s a W n) (hM : 0 < M) (hA : s.Admissible)
    (parent : ForestNode s M m roots n) :
    ((parent.children a W weights hM hA).map address).Nodup := by
  rcases parent with ⟨round, addr, S⟩
  unfold ForestNode.children
  split
  · rename_i h
    dsimp only
    apply (List.filter_sublist.map address).nodup
    simp only [List.map_cons, List.map_flatMap, List.map_map]
    exact subAndWeightedAddressNodup addr (invocationCount s (a addr.root) W ⟨round.val, h⟩ S.shape)
  · exact List.nodup_nil

end ForestNode

section Traversal

variable {k M m roots n : ℕ} {s : Schedule k}
variable (next : ForestNode s M m roots n → List (ForestNode s M m roots n))

private theorem forestLayers_all {α : Type} (next : α → List α) (P : α → Prop)
    (hstep : ∀ parent child, child ∈ next parent → P parent → P child)
    (fuel : ℕ) (front : List α) (hf : ∀ node ∈ front, P node) :
    ∀ node ∈ forestLayers next fuel front, P node := by
  induction fuel generalizing front with
  | zero => simp [forestLayers]
  | succ fuel ih =>
    intro node h
    rw [forestLayers, List.mem_append] at h
    rcases h with h | h
    · exact hf node h
    · apply ih _ _ node h
      intro child hc
      obtain ⟨parent, hp, hchild⟩ := List.mem_flatMap.mp hc
      exact hstep parent child hchild (hf parent hp)

private theorem forestLayers_address_nodup
    (hlocal : ∀ parent, ((next parent).map ForestNode.address).Nodup)
    (hparent : ∀ parent child, child ∈ next parent → parent.Follows child)
    (fuel : ℕ) (front : List (ForestNode s M m roots n)) (depth : ℕ)
    (hsame : ∀ node ∈ front, node.address.path.length = depth)
    (huniq : (front.map ForestNode.address).Nodup) :
    ((forestLayers next fuel front).map ForestNode.address).Nodup := by
  induction fuel generalizing front depth with
  | zero => exact List.nodup_nil
  | succ fuel ih =>
    have hstep (p c) (hc : c ∈ next p) : c.address.path.length = p.address.path.length + 1 := by
      obtain ⟨edge, he⟩ := hparent p c hc
      rw [he, ForestAddress.child_path_size]
    have hnextSame : ∀ node ∈ front.flatMap next, node.address.path.length = depth + 1 := by
      intro node h
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp h
      exact (hstep p node hc).trans (congrArg (· + 1) (hsame p hp))
    have hnextUniq : ((front.flatMap next).map ForestNode.address).Nodup := by
      rw [List.map_flatMap]
      apply List.nodup_flatMap.mpr
      refine ⟨fun p _ => hlocal p, (List.pairwise_map.mp huniq).imp ?_⟩
      intro p q hne x hx hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hy
      obtain ⟨ce, hce⟩ := hparent p c hc
      obtain ⟨de, hde⟩ := hparent q d hd
      exact hne (ForestAddress.child_eq (hce.symm.trans (he.symm.trans hde))).1
    rw [forestLayers, List.map_append]
    refine List.nodup_append.mpr ⟨huniq, ih _ (depth + 1) hnextSame hnextUniq, ?_⟩
    intro x hx y hy he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    have hqDepth := forestLayers_all next (fun node => depth + 1 ≤ node.address.path.length)
      (fun p c hc h => (Nat.le_succ_of_le h).trans_eq (hstep p c hc).symm)
      fuel _ (fun node hn => le_of_eq (hnextSame node hn).symm) q hq
    have he' := congrArg (fun a : ForestAddress roots n => a.path.length) he
    have hp' := hsame p hp
    omega

private theorem forestLayers_mem_parent {α : Type} (next : α → List α)
    (fuel : ℕ) (front : List α) {node : α} (hn : node ∈ forestLayers next fuel front) :
    node ∈ front ∨ ∃ parent ∈ forestLayers next fuel front, node ∈ next parent := by
  induction fuel generalizing front with
  | zero => exact (List.not_mem_nil hn).elim
  | succ fuel ih =>
    rw [forestLayers, List.mem_append] at hn
    rw [forestLayers]
    rcases hn with hn | hn
    · exact Or.inl hn
    · apply Or.inr
      rcases ih _ hn with h | ⟨p, hp, hchild⟩
      · obtain ⟨p, hp, hchild⟩ := List.mem_flatMap.mp h
        exact ⟨p, List.mem_append_left _ hp, hchild⟩
      · exact ⟨p, List.mem_append_right _ hp, hchild⟩

private theorem forestLayers_child_closed
    (hStep : ∀ parent child, child ∈ next parent → child.round.val = parent.round.val + 1)
    (fuel : ℕ) (layer : List (ForestNode s M m roots n))
    (hLayer : ∀ node ∈ layer, node.round.val + fuel = k)
    {parent child : ForestNode s M m roots n} (hp : parent ∈ forestLayers next fuel layer)
    (hc : child ∈ next parent) :
    child ∈ forestLayers next fuel layer := by
  induction fuel generalizing layer with
  | zero => exact (List.not_mem_nil hp).elim
  | succ fuel ih =>
    rw [forestLayers, List.mem_append] at hp ⊢
    apply Or.inr
    rcases hp with hp | hp
    · have hParent := hLayer parent hp
      have hChild := hStep parent child hc
      cases fuel with
      | zero => have hRound := child.round.isLt; omega
      | succ fuel =>
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨parent, hp, hc⟩)
    · refine ih (layer.flatMap next) ?_ hp
      intro node hn
      obtain ⟨prev, hprev, hn'⟩ := List.mem_flatMap.mp hn
      have hPrev := hLayer prev hprev
      have hRound := hStep prev node hn'
      omega

variable (a : Fin roots → Addresses k M m) (W : ForestRule k M)
variable (weights : ForestWeights s a W n) (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible)
variable (X : Fin roots → Arrays k M m)

theorem descentForest_address_nodup :
    ((descentForest s a W weights hk hM hA X).map ForestNode.address).Nodup := by
  apply forestLayers_address_nodup (ForestNode.children a W weights hM hA)
    (ForestNode.children_address_nodup a W weights hM hA)
    (fun _ _ h => (ForestNode.child_membership_data a W weights hM hA h).1) k _ 0
  · intro node hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    rfl
  · rw [List.map_ofFn, List.nodup_ofFn]
    exact fun i j he => congrArg ForestAddress.root he

theorem descentForest_has_parent {child : ForestNode s M m roots n}
    (hc : child ∈ descentForest s a W weights hk hM hA X) (hne : child.address.path ≠ []) :
    ∃ parent ∈ descentForest s a W weights hk hM hA X, child ∈ parent.children a W weights hM hA := by
  rcases forestLayers_mem_parent _ _ _ hc with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact (hne rfl).elim
  · exact h

theorem descentForest_child_closed {parent child : ForestNode s M m roots n}
    (hp : parent ∈ descentForest s a W weights hk hM hA X)
    (hc : child ∈ parent.children a W weights hM hA) :
    child ∈ descentForest s a W weights hk hM hA X := by
  apply forestLayers_child_closed (ForestNode.children a W weights hM hA)
    (fun _ _ h => (ForestNode.child_membership_data a W weights hM hA h).2.1) k _ _ hp hc
  intro root hroot
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hroot
  exact Nat.zero_add _

theorem descentForest_iff_child {parent child : ForestNode s M m roots n}
    (hp : parent ∈ descentForest s a W weights hk hM hA X) :
    (child ∈ descentForest s a W weights hk hM hA X ∧ parent.Follows child) ↔
      child ∈ parent.children a W weights hM hA := by
  constructor
  · rintro ⟨hc, e, he⟩
    have hne : child.address.path ≠ [] := by
      rw [he]
      simp [ForestAddress.child]
    obtain ⟨p, hp', hc'⟩ := descentForest_has_parent a W weights hk hM hA X hc hne
    obtain ⟨f, hf⟩ := (ForestNode.child_membership_data a W weights hM hA hc').1
    have haddress := (ForestAddress.child_eq (he.symm.trans hf)).1
    have hh := List.inj_on_of_nodup_map (descentForest_address_nodup a W weights hk hM hA X)
      hp hp' haddress
    exact hh.symm ▸ hc'
  · intro hc
    exact ⟨descentForest_child_closed a W weights hk hM hA X hp hc,
      (ForestNode.child_membership_data a W weights hM hA hc).1⟩

theorem descentForest_levelClosed (t : ℕ) :
    LevelClosedUnderSubtraction a (descentForest s a W weights hk hM hA X) t := by
  intro p hp ν h
  dsimp only
  intro hcells
  let sub := ForestNode.subtraction s ν (a p.address.root) p.address
    (Eq.rec (motive := fun r _ => State M m r (s.B M r)) p.state h)
  have hpmem := (List.mem_filter.mp hp).1
  have hpt : p.level = t := of_decide_eq_true (List.mem_filter.mp hp).2
  have hcmem : sub ∈ p.children a W weights hM hA :=
    ForestNode.subtraction_mem_children_of_pos a W weights hM hA p ν h hcells
  have hlevel : sub.level = p.level := by
    simp [sub, ForestNode.level, ForestNode.subtraction, ForestAddress.child, ForestAddress.level]
  exact List.mem_filter.mpr ⟨descentForest_child_closed a W weights hk hM hA X hpmem hcmem,
    decide_eq_true (hlevel.trans hpt)⟩

theorem descentForest_cells_pos {node : ForestNode s M m roots n}
    (hn : node ∈ descentForest s a W weights hk hM hA X) : 0 < node.state.cellCount := by
  apply forestLayers_all (ForestNode.children a W weights hM hA)
    (fun p => 0 < p.state.cellCount)
    (fun p c hc _ => (ForestNode.child_membership_data a W weights hM hA hc).2.2)
    k _ _ node hn
  intro root hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  let B := s.B M (firstRound hk)
  have hB : 0 < B := s.B_pos M (firstRound hk)
  have hc : 0 < M ⌈/⌉ B := by
    by_contra! hh
    have hh' := (ceilDiv_le_iff_le_mul hB).mp hh
    simp at hh'
    omega
  have hrows : (State.root hk hM (X i)).shape.rowBucketCount = M := by
    change (∑ _ : Fin 1, (Finset.univ : Finset (Fin M)).card * 1) = M
    simp [Finset.card_univ, Fintype.card_fin]
  change 0 < ((State.root hk hM (X i)).rebucket hB).cellCount
  rw [State.rebucket_count, hrows]
  exact Nat.mul_pos (Nat.mul_pos hB hc) hM

theorem descentForest_roots :
    (descentForest s a W weights hk hM hA X).filter (fun node => node.address.path.isEmpty) =
      List.ofFn fun i => ForestNode.root s hk hM i (X i) := by
  let layer := List.ofFn (fun i => (ForestNode.root s hk hM i (X i) : ForestNode s M m roots n))
  let children := ForestNode.children a W weights hM hA
  let isRoot := fun node : ForestNode s M m roots n => node.address.path.isEmpty
  have hr : layer.filter isRoot = layer := by
    apply List.filter_eq_self.mpr
    intro node hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    rfl
  have hd (p c) (hc : c ∈ children p) : c.address.path ≠ [] := by
    obtain ⟨edge, he⟩ := (ForestNode.child_membership_data a W weights hM hA hc).1
    rw [he]
    simp [ForestAddress.child]
  have ht (fuel) :
      (forestLayers children fuel (layer.flatMap children)).filter isRoot = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro node hn
    have hne := forestLayers_all children (fun c => c.address.path ≠ [])
      (fun p c hc _ => hd p c hc) fuel _
      (fun c hc => by
        obtain ⟨p, _, hc'⟩ := List.mem_flatMap.mp hc
        exact hd p c hc') node hn
    simpa [isRoot] using hne
  change (forestLayers children k layer).filter isRoot = layer
  have hf (N : ℕ) (hN : 0 < N) : (forestLayers children N layer).filter isRoot = layer := by
    cases N with
    | zero => omega
    | succ fuel => rw [forestLayers, List.filter_append, hr, ht, List.append_nil]
  exact hf k hk

end Traversal

end Obfuscation.Bilinear

end
