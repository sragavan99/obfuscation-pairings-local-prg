module

public import Obfuscation.Lib.Bilinear.ConstructionLevelLaw
public import Obfuscation.Lib.Bilinear.ForestDepthLaw
public import Obfuscation.Lib.Bilinear.PrivateSumBounds
public import Obfuscation.Proofs.lem_weighted_descent

/-!
Outside Lean: Mathlib.Algebra.Order.Floor.Div (`ceilDiv_le_iff_le_mul`) and
Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_congr`).

Checks the recursive root and weighted readouts for `cor_descents`, including
the integer bound and its reduction modulo the next level's order.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)
    (hA : c.schedule.Admissible)
    (plan : ∀ t, RealisationPlan (c.levelLayout hA t) c.schedule (c.levelAddresses hA t))
    (X : c.RootArrays) (weights : c.Weights)
    (hP : ∀ t, (plan t).Realises (c.levelStates hA X weights t))

private theorem construction_root_cell (root : Fin c.rootCount) (i j : Fin M) :
    let node := (ForestNode.root c.schedule c.setup.rounds_pos c.setup.rows_pos root (X root) : c.Node)
    let B := c.schedule.B M (firstRound c.setup.rounds_pos)
    ∃ cell : node.state.Cell, cell.code = [0, j.val / B, i.val, j.val % B] ∧
      node.state.value (c.rootAddresses root) cell = arrayProduct (c.rootAddresses root) (X root) i j := by
  let S := State.root c.setup.rounds_pos c.setup.rows_pos (X root)
  let B := c.schedule.B M (firstRound c.setup.rounds_pos)
  have hB : 0 < B := c.schedule.B_pos M _
  have hj : j.val / B < M ⌈/⌉ B := (Nat.div_lt_iff_lt_mul hB).mpr (j.isLt.trans_le (by
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul hB).mp le_rfl))
  let h : S.shape.History := ⟨0, by change 0 < 1; decide⟩
  let b : Fin ((S.rebucket hB).shape.buckets h) := ⟨j.val / B, by change j.val / B < 1 * (M ⌈/⌉ B); simpa using hj⟩
  let cell : (S.rebucket hB).Cell := ⟨⟨h, b⟩, ⟨i, Finset.mem_univ _⟩, ⟨j.val % B, Nat.mod_lt _ hB⟩⟩
  refine ⟨cell, rfl, ?_⟩
  have hmod : b.modNat.val = j.val / B := Nat.mod_eq_of_lt hj
  have hpos : b.modNat.val * B + cell.column.val = j.val := by
    change b.modNat.val * B + j.val % B = j.val
    rw [hmod, Nat.mul_comm, Nat.div_add_mod]
  have hcol : (S.rebucketCell hB cell).column = j := by
    change rebucketColumn hB b.modNat cell.column = j
    unfold rebucketColumn
    rw [dite_eq_left (hpos.symm ▸ j.isLt)]
    exact Fin.ext hpos
  change (S.rebucket hB).value (c.rootAddresses root) cell = _
  rw [State.rebucket_value, State.root_value, hcol]
  rfl

include hP in
theorem construction_recursiveRootDecodes :
    c.recursiveRootDecodes X (c.levelReader hA plan (c.levelStates hA X weights)) := by
  intro root i j
  let node : c.Node := ForestNode.root c.schedule c.setup.rounds_pos c.setup.rows_pos root (X root)
  have hroots := descentForest_roots c.rootAddresses c.invocationRule weights
    c.setup.rounds_pos c.setup.rows_pos hA X
  have hnode : node ∈ levelNodes (c.forest hA X weights) 0 := by
    have hroot : node ∈ List.ofFn (fun r : Fin c.rootCount =>
        (ForestNode.root c.schedule c.setup.rounds_pos c.setup.rows_pos r (X r) : c.Node)) :=
      List.mem_ofFn.mpr ⟨root, rfl⟩
    rw [← hroots] at hroot
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hroot).1, rfl⟩
  obtain ⟨cell, hc, hv⟩ := construction_root_cell c X root i j
  have hread := construction_levelReader_eq c hA plan X weights 0 (hP 0) node hnode cell
  rw [hc] at hread
  exact (hread.trans hv).symm

include hP in
theorem construction_weightedDecodes (hX : c.BitRoots X) :
    c.weightedDecodes hA (c.forest hA X weights) weights
      (c.levelReader hA plan (c.levelStates hA X weights)) := by
  intro node hn v hv
  rcases node with ⟨round, address, S⟩
  change round = v.round at hv
  subst round
  dsimp only at *
  intro invocation g C
  let s := c.schedule
  let a := c.rootAddresses address.root
  let node : c.Node := ⟨v.round, address, S⟩
  let hdiv := s.B_dvd_of_admissible M c.setup.rows_pos hA v
  let W := weights address v S.shape invocation
  let Z := privateSum S a g C.val
  let child := fun i j => ForestNode.weighted s v a address S hdiv invocation.val W i j
  let next := node.level + 1
  have hnext : next < k := by
    have hl := descentForest_level_le_round c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X hn
    have hl' : node.level ≤ v.val := hl
    have hn' : v.val + 1 < k := v.next.isLt
    dsimp only [next]
    omega
  have hmem (i j : Fin c.pBits) : child i j ∈ levelNodes (c.forest hA X weights) next := by
    have hG : 0 < (grids S.shape (a v.round) (s.B M v.round)).card :=
      Finset.card_pos.mpr ⟨g, Finset.mem_univ _⟩
    have hc : 0 < (child i j).state.cellCount := by
      change 0 < (weightedRawShape S.shape (a v.round) (s.B M v.round) (s.B M v.next)).reduce.cellCount
        (s.B M v.next)
      rw [weightedShape_cellCount S.shape (a v.round) hdiv]
      exact Nat.mul_pos hG (Nat.pow_pos (s.B_pos M v.round))
    have he : child i j ∈ node.children c.rootAddresses c.invocationRule weights c.setup.rows_pos hA :=
      (ForestNode.weighted_mem_children c.rootAddresses c.invocationRule weights
        c.setup.rows_pos hA node v.isLt invocation i j).mpr hc
    have hf := descentForest_child_closed c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X hn he
    apply List.mem_filter.mpr
    refine ⟨hf, decide_eq_true ?_⟩
    simp [child, next, node, ForestNode.weighted, ForestNode.level, ForestAddress.level, ForestAddress.child]
  have htotal (p : GridCell (s.B M v.round)) :
      ∃ d, weightedCell s v a S.shape hdiv g p = some d := weightedCell_total hdiv g p
  have heval : weightedSum s v a S hdiv W g C =
      ∑ i : Fin c.pBits, ∑ j : Fin c.pBits, (2 : ℤ) ^ (i.val + j.val) *
        ∑ p ∈ C.val, (weightedCell s v a S.shape hdiv g p).elim 0 fun target =>
          c.levelReader hA plan (c.levelStates hA X weights) next
            (address.child (.weighted invocation.val i j)) target.code := by
    unfold weightedSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    obtain ⟨d, hd⟩ := htotal p
    rw [hd]
    exact (construction_levelReader_eq c hA plan X weights next (hP next)
      (child i j) (hmem i j) d).symm
  have hEq := (weightedEquation_actual s v a S hdiv W g C).symm.trans heval
  have hbit : S.Bit := (descentForest_state_invariants c.rootAddresses c.invocationRule weights
    c.setup.rounds_pos c.setup.rows_pos hA X hX node hn).2.1
  have hZ := privateSum_matching_bounds (s.r_pos M v) S hbit a g C
  let F : ℤ := (W.grid g).val
  let G : ℤ := (W.matching C).val
  let K : ℤ := (2 : ℤ) ^ c.pBits
  have hFK : F < K := by dsimp [F, K]; exact_mod_cast (W.grid g).isLt
  have hGK : G < K := by dsimp [G, K]; exact_mod_cast (W.matching C).isLt
  have hprod : F * G < K * K := by
    exact (mul_le_mul_of_nonneg_right hFK.le (by dsimp [G]; positivity)).trans_lt
      (mul_lt_mul_of_pos_left hGK (by dsimp [K]; positivity))
  refine ⟨hmem, fun p _ => Option.isSome_iff_exists.mpr (htotal p), hEq,
    mul_nonneg (by positivity) hZ.1, ?_, ?_⟩
  · change F * G * Z < _
    calc
      _ ≤ F * G * (s.r M v : ℤ) :=
        mul_le_mul_of_nonneg_left hZ.2 (by dsimp [F, G]; positivity)
      _ < K * K * (s.r M v : ℤ) :=
        mul_lt_mul_of_pos_right hprod (by exact_mod_cast s.r_pos M v)
      _ = _ := by dsimp [K]; rw [← pow_add, two_mul]
  · refine ⟨⟨next, hnext⟩, rfl, ?_⟩
    exact congrArg (fun x : ℤ => (x : ZMod (c.groupOrder ⟨next, hnext⟩))) hEq

end Obfuscation.Bilinear

end
