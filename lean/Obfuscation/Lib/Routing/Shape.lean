module

public import Obfuscation.Lib.Routing.BlockOrder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
Outside Lean: Lean's `List.perm_ext_iff_of_nodup`, `List.length_flatMap` and
`Nat.lt_two_pow_self`, `Mathlib.Data.List.Nodup` (`List.nodup_flatMap`),
`Mathlib.Algebra.BigOperators.Group.Finset.Defs` (`Equiv.sum_comp`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`List.sum_toFinset`,
`Finset.sum_add_distrib`), `Mathlib.Algebra.BigOperators.Fin`
(`Fin.sum_univ_castSucc`, `Fin.sum_univ_succ`) and `Mathlib.Tactic.Ring` (`ring`).

The two vertex traversals visit the same set of positions. The exact
edge count sums the outgoing degrees, pairing high and low sites by
flipping the relevant address bit.
-/

@[expose] public section

namespace Obfuscation.Routing

open scoped BigOperators

theorem sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem mem_tracks {q : ℕ} (t : Track q) : t ∈ tracks q := by
  cases t with
  | computation => exact List.mem_cons_self
  | outgoing r a =>
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.2
    refine ⟨r, List.mem_finRange r, ?_⟩
    rcases port_cases a with rfl | rfl <;> simp
  | incoming r a =>
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.2
    refine ⟨r, List.mem_finRange r, ?_⟩
    rcases port_cases a with rfl | rfl <;> simp

theorem tracks_nodup (q : ℕ) : (tracks q).Nodup := by
  unfold tracks
  refine List.nodup_cons.2 ⟨?_, List.nodup_flatMap.2 ⟨?_, ?_⟩⟩
  · simp
  · intro r _
    have ports : (0 : Port) ≠ 1 := by decide
    simp [ports]
  · apply (List.nodup_finRange _).imp
    intro r s distinct
    apply List.disjoint_left.2
    intro t ht hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hs
    rcases ht with rfl | rfl | rfl | rfl <;> simp [distinct] at hs

theorem tracks_length (q : ℕ) : (tracks q).length = D q := by
  simp [tracks, List.length_flatMap, D, Nat.mul_comm, Nat.add_comm]

theorem mem_positions {q : ℕ} (v : Position q) : v ∈ positions q :=
  List.mem_flatMap.2 ⟨v.track, mem_tracks v.track, List.mem_map.2 ⟨v.site, List.mem_finRange _, by cases v; rfl⟩⟩

theorem positions_nodup (q : ℕ) : (positions q).Nodup := by
  apply List.nodup_flatMap.2
  refine ⟨fun t _ => (List.nodup_finRange _).map (fun _ _ eq => congrArg Position.site eq), ?_⟩
  apply (tracks_nodup q).imp
  intro t u distinct
  apply List.disjoint_left.2
  intro v ht hu
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 ht
  obtain ⟨b, _, eq⟩ := List.mem_map.1 hu
  exact distinct (congrArg Position.track eq).symm

theorem positions_length (q : ℕ) : (positions q).length = D q * siteCount q := by
  simp [positions, List.length_flatMap, tracks_length]

theorem orderedPositions_length (q : ℕ) : (orderedPositions q).length = D q * siteCount q := by
  have perm := (List.perm_ext_iff_of_nodup (orderedCandidateGraph q).nodup
    (positions_nodup q)).2 (fun v => ⟨fun _ => mem_positions v, fun _ => mem_orderedPositions v⟩)
  rw [perm.length_eq, positions_length]

theorem degree_table {q : ℕ} (hq : 0 < q) (v : Position q) :
    (predecessors v).length = expectedInDegree v ∧ (successors v).length = expectedOutDegree v ∧
      (predecessors v).length ≤ 6 ∧ (successors v).length ≤ 6 := by
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  have predLength : (predecessors v).length = expectedInDegree v := by
    rw [predecessors, (incidentOrder_perm _).length_eq]
    rcases v with ⟨track, y⟩
    cases track with
    | computation => simp [predecessorTable, expectedInDegree, hb, twoPorts]
    | outgoing r a =>
      by_cases hr : r.val = 0
      · simp [predecessorTable, expectedInDegree, hr]
      · simp [predecessorTable, expectedInDegree, hr, Nat.pos_of_ne_zero hr, fourPorts, twoPorts]
    | incoming r a =>
      cases hbit : y.val.testBit r.val <;> by_cases hr : r.val + 1 < bM q <;>
        simp [predecessorTable, expectedInDegree, hbit, hr, fourPorts, twoPorts]
  have succLength : (successors v).length = expectedOutDegree v := by
    rw [successors, (incidentOrder_perm _).length_eq]
    rcases v with ⟨track, y⟩
    cases track with
    | computation => simp [successorTable, expectedOutDegree, hb, twoPorts]
    | outgoing r a =>
      cases hbit : y.val.testBit r.val <;> by_cases hr : r.val + 1 < bM q <;>
        simp [successorTable, expectedOutDegree, hbit, hr, fourPorts, twoPorts]
    | incoming r a =>
      by_cases hr : r.val = 0
      · simp [successorTable, expectedOutDegree, hr]
      · simp [successorTable, expectedOutDegree, hr, Nat.pos_of_ne_zero hr, fourPorts, twoPorts]
  refine ⟨predLength, succLength, ?_⟩
  rw [predLength, succLength]
  rcases v with ⟨track, y⟩
  cases track <;> simp only [expectedInDegree, expectedOutDegree] <;> (repeat' split) <;> omega

private theorem sum_flatMap_nat {α : Type} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_turns {q : ℕ} (r : Fin (bM q)) :
    (∑ y : Site q, if y.val.testBit r.val then (0 : ℕ) else 2) = siteCount q := by
  let f (y : Site q) := if y.val.testBit r.val then (0 : ℕ) else 2
  let flip : Site q ≃ Site q :=
    ⟨flipSite r, flipSite r, flipSite_involutive r, flipSite_involutive r⟩
  have preserves : (∑ y, f (flip y)) = ∑ y, f y := Equiv.sum_comp flip f
  have adds : (∑ y, (f y + f (flip y))) = 2 * siteCount q := by
    have two (y : Site q) : f y + f (flip y) = 2 := by
      unfold f
      change (if y.val.testBit r.val then 0 else 2) +
        (if (flipSite r y).val.testBit r.val then 0 else 2) = 2
      rw [flipSite_bit]
      cases y.val.testBit r.val <;> rfl
    simp only [two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Nat.mul_comm ..
  change (∑ y, f y) = siteCount q
  rw [Finset.sum_add_distrib, preserves] at adds
  omega

private theorem sum_track_out {q : ℕ} (r : Fin (bM q)) (p : Port) :
    (∑ y : Site q, expectedOutDegree ⟨.outgoing r p, y⟩) =
      siteCount q * ((if r.val + 1 < bM q then 4 else 0) + 1) := by
  simp only [expectedOutDegree, Finset.sum_add_distrib, sum_turns, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_add, Nat.mul_one, Nat.cast_id]

private theorem sum_track_in {q : ℕ} (r : Fin (bM q)) (p : Port) :
    (∑ y : Site q, expectedOutDegree ⟨.incoming r p, y⟩) =
      siteCount q * (if r.val = 0 then 1 else 4) := by
  simp [expectedOutDegree]

theorem sum_before_last {k : ℕ} (hk : 0 < k) (amount : ℕ) :
    (∑ r : Fin k, if r.val + 1 < k then amount else 0) = amount * (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, ite_false, add_zero]
  have before (i : Fin n) : (if i.val + 1 < n + 1 then amount else 0) = amount :=
    ite_eq_left (by have := i.isLt; omega)
  simp only [before, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.succ_sub_one]
  exact Nat.mul_comm ..

private theorem sum_descents {k : ℕ} (hk : 0 < k) :
    (∑ r : Fin k, if r.val = 0 then 1 else 4) = 4 * (k - 1) + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.succ_sub_one, Nat.cast_id]
  omega

theorem edge_count {q : ℕ} (hq : 0 < q) :
    ((positions q).map fun v => (successors v).length).sum = (18 * bM q - 12) * siteCount q := by
  have hk : 0 < bM q := by change 0 < 2 * q; omega
  have table : (fun v : Position q => (successors v).length) = expectedOutDegree :=
    funext fun v => (degree_table hq v).2.1
  rw [table]
  have byTrack : ((positions q).map expectedOutDegree).sum = ((tracks q).map fun t =>
      ∑ y : Site q, expectedOutDegree ⟨t, y⟩).sum := by
    simp only [positions, List.map_flatMap, sum_flatMap_nat, List.map_map, Function.comp_def, sum_finRange]
  rw [byTrack]
  have computeSum : (∑ y : Site q, expectedOutDegree ⟨.computation, y⟩) = siteCount q * 2 := by
    simp [expectedOutDegree]
  simp only [tracks, List.map_cons, List.sum_cons, computeSum, List.map_flatMap, sum_flatMap_nat,
    List.map_nil, List.sum_nil, add_zero, sum_track_out, sum_track_in, sum_finRange]
  have hsum : (∑ r : Fin (bM q), ((if r.val + 1 < bM q then 4 else 0) + 1 +
      (((if r.val + 1 < bM q then 4 else 0) + 1) +
      ((if r.val = 0 then 1 else 4) + (if r.val = 0 then 1 else 4))))) = 18 * bM q - 14 := by
    simp only [Finset.sum_add_distrib, sum_before_last hk, sum_descents hk, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_one, Nat.cast_id]
    omega
  simp only [← Nat.mul_add, ← Finset.mul_sum, hsum]
  rw [Nat.mul_comm (siteCount q)]
  congr 1
  omega

theorem networkShape {q : ℕ} (hq : 0 < q) : NetworkShape q where
  listsAgree u v i := (successors_iff_edge u v i).trans (predecessors_iff_edge u v i).symm
  locality := candidate_locality
  turnsFlip := candidate_turn_flip
  degrees := degree_table hq
  listedPorts v := ⟨predecessors_ports v, successors_ports v⟩
  listedInOrder v := ⟨incidentOrder_strict _ (predecessors_ports v),
    incidentOrder_strict _ (successors_ports v).1⟩
  ordered := orderedCandidateGraph q
  keyIncrease _ _ := candidate_key_increase
  orderStrict := ⟨precedes_irreflexive, fun _ _ _ => precedes_trans,
    fun _ _ => precedes_total, orderedPositions_pairwise q⟩
  counts := by
    refine ⟨mem_positions, positions_nodup q, ?_, ?_⟩
    · rw [positions_length, siteCount_eq, Nat.pow_two]
    · rw [edge_count hq, siteCount_eq, Nat.pow_two]

theorem shapeWordWork_le {q : ℕ} (hq : 0 < q) : shapeWordWork q ≤ 6144 * (siteCount q * bM q) := by
  have hb : 2 ≤ bM q := by change 2 ≤ 2 * q; omega
  rw [shapeWordWork, positions_length, orderedPositions_length]
  calc
    _ = 512 * siteCount q * (3 + 10 * bM q) := by unfold D; ring
    _ ≤ 512 * siteCount q * (12 * bM q) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem position_word_bounds {q : ℕ} (hq : 0 < q) (v : Position q) :
    v.number.val < 2 ^ (6144 * bM q) ∧ v.blockKey.1 < 2 ^ (6144 * bM q) ∧
      v.blockKey.2.2.natAbs < 2 ^ (6144 * bM q) := by
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  have power : siteCount q ≤ 2 ^ (6144 * bM q) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · refine v.number.isLt.trans_le ?_
    calc
      D q * siteCount q ≤ 2 ^ D q * 2 ^ bM q :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := D q)).le
      _ = 2 ^ (D q + bM q) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold D; omega)
  · constructor
    · apply lt_of_lt_of_le _ power
      rcases v with ⟨track, y⟩
      cases track with
      | computation => exact y.isLt
      | outgoing r _ => exact blockHigh_lt r.isLt.le y.isLt
      | incoming r _ => exact lt_of_le_of_lt (blockLow_le ..) y.isLt
    · apply lt_of_lt_of_le _ power
      have small := Nat.lt_two_pow_self (n := bM q)
      rcases v with ⟨track, y⟩
      cases track with
      | computation => exact Nat.two_pow_pos _
      | outgoing r _ => exact r.isLt.trans small
      | incoming r _ =>
        simpa only [Position.blockKey, Int.natAbs_neg, Int.natAbs_natCast] using r.isLt.trans small

end Obfuscation.Routing

end
