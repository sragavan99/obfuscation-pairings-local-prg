module

public import Obfuscation.Statements.lem_count
public import Obfuscation.Statements.lem_node_costs
import Obfuscation.Lib.Bilinear.ForestStructure
import Obfuscation.Proofs.lem_schedule
import Mathlib.Algebra.BigOperators.Intervals

/-!
Outside Lean: Mathlib's `Real.rpow_le_rpow_iff`, `Real.rpow_add`,
`Finset.sum_range_reflect`, `Fin.sum_univ_eq_sum_range`, `List.sum_map_mul_left`,
and the arithmetic and cast laws for real and natural numbers.

Checks the sum of the nonfinal and final node charges in lem:list-length.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} {α : ℝ}

private def roundListCoefficient (k ν : ℕ) : ℕ :=
  if ν < k - 1 then 2 * (k - ν) + 249 else 8

private theorem roundListCoefficient_sum (hk : 0 < k) :
    2 * (∑ ν : Fin k, roundListCoefficient k ν.val) = totalLengthConstant k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ]
  have ascending :
      (∑ i ∈ Finset.range n, roundListCoefficient (n + 1) i) =
        ∑ i ∈ Finset.range n, (2 * i + 253) := by
    rw [← Finset.sum_range_reflect (roundListCoefficient (n + 1)) n]
    apply Finset.sum_congr rfl
    intro i hi
    have bound := Finset.mem_range.mp hi
    have hi' : n - 1 - i < n := by omega
    simp only [roundListCoefficient, Nat.add_sub_cancel, ite_eq_left hi']
    omega
  rw [ascending]
  have linear (t : ℕ) : (∑ i ∈ Finset.range t, (2 * i + 253)) = t ^ 2 + 252 * t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [linear]
  have last : roundListCoefficient n.succ n = 8 := by
    unfold roundListCoefficient
    rw [Nat.succ_sub_one, ite_eq_right (Nat.lt_irrefl n)]
  rw [last]
  unfold totalLengthConstant
  symm
  apply Nat.sub_eq_of_eq_add
  rw [Nat.succ_eq_add_one]
  ring

private theorem roundListCoefficient_nonfinal :
    4 + 2 + (2 : ℝ) ^ (1 + 1 / 128 : ℝ) +
      (79 / 2) * ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) + 4) ≤ 249 := by
  have first : (2 : ℝ) ^ (1 / 128 : ℝ) ≤ 101 / 100 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity : (0 : ℝ) ≤ 101 / 100)
      (show (0 : ℝ) < 128 by norm_num)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / 128 * 128 : ℝ) = 1 by norm_num, Real.rpow_one]
    change (2 : ℝ) ≤ (101 / 100 : ℝ) ^ ((128 : ℕ) : ℝ)
    rw [Real.rpow_natCast]
    norm_num
  have second : (2 : ℝ) ^ (7 / 128 : ℝ) ≤ 26 / 25 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity : (0 : ℝ) ≤ 26 / 25)
      (show (0 : ℝ) < 128 by norm_num)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (7 / 128 * 128 : ℝ) = 7 by norm_num]
    change (2 : ℝ) ^ ((7 : ℕ) : ℝ) ≤ (26 / 25 : ℝ) ^ ((128 : ℕ) : ℝ)
    rw [Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp only [Real.rpow_one]
  linarith only [first, second]

private theorem sum_by_round {Node G : Type} [AddCommMonoid G] (nodes : List Node)
    (round : Node → Fin k) (cost : Node → G) :
    (nodes.map cost).sum =
      ∑ v : Fin k, ((nodes.filter fun p => decide (round p = v)).map cost).sum := by
  induction nodes with
  | nil => simp
  | cons node rest ih =>
    have split (v : Fin k) :
        (((node :: rest).filter fun p => decide (round p = v)).map cost).sum =
          (if round node = v then cost node else 0) +
            ((rest.filter fun p => decide (round p = v)).map cost).sum := by
      by_cases h : round node = v <;> simp [h]
    simp only [List.map_cons, List.sum_cons, split, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simpa using congrArg (cost node + ·) ih

private theorem sum_pointwise_le {Node : Type} (nodes : List Node) (f g : Node → ℝ)
    (bounds : ∀ node ∈ nodes, f node ≤ g node) : (nodes.map f).sum ≤ (nodes.map g).sum := by
  induction nodes with
  | nil => simp
  | cons node rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (bounds node (List.mem_cons_self ..))
      (ih fun p hp => bounds p (List.mem_cons_of_mem _ hp))

namespace ConstructionInputs

variable (c : ConstructionInputs k M m α)

private theorem nodeListCost_le {F : List c.Node} (bounds : ConstructionNodeCostBounds c F)
    {p : c.Node} (mem : p ∈ F) (nonempty : 0 < p.state.cellCount) :
    (c.nodeListCost p : ℝ) ≤ (roundListCoefficient k p.round.val : ℝ) *
      (listFactor c.encodingLength₁ c.encodingLength₂ : ℝ) *
        ((M : ℝ) ^ (-c.schedule.gammaAt p.round) * p.state.cellCount) := by
  let s := c.schedule
  let A : ℝ := listFactor c.encodingLength₁ c.encodingLength₂
  let saving := (M : ℝ) ^ (-s.gammaAt p.round) * p.state.cellCount
  have hA : 1 ≤ A := by
    dsimp [A]
    exact_mod_cast (show 1 ≤ listFactor c.encodingLength₁ c.encodingLength₂ by
      unfold listFactor payloadLength
      omega)
  have hsaving : 0 ≤ saving := by dsimp [saving]; positivity
  have saved : saving ≤ A * saving := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hsaving
  have costs := bounds.1 p mem nonempty
  by_cases hLast : p.round.val < k - 1
  · let ν : Step k := ⟨p.round.val, hLast⟩
    let a := c.rootAddresses p.address.root
    let Z := privateSumCount s ν a p.state.shape
    have eqRound : p.round = ν.round := Fin.ext rfl
    obtain ⟨_, ⟨constants, tables, leftover, exceptional⟩, selector⟩ := costs.1 ν eqRound
    change (2 : ℝ) < 4 * saving at constants
    change (tableCount p.state.shape p.round m (s.B M p.round) : ℝ) ≤
      2 * (↑(k - ν.val) : ℝ) * saving at tables
    change (leftoverCount s ν a p.state.shape : ℝ) ≤ 2 * saving at leftover
    change (exceptionalCount s ν a p.state.shape : ℝ) < 2 ^ (1 + 1 / 128 : ℝ) * saving at exceptional
    have selectorBound : ((c.nodeSelectorCharges ν a p.state.shape).total : ℝ) ≤
        (79 / 2 : ℝ) * (2 ^ (1 + 7 / 128 : ℝ) + 4) * A * saving := by
      by_cases hz : 0 < Z
      · exact ((selector hz).2.1.trans_lt (selector hz).2.2).le
      · have hzero : Z = 0 := by omega
        have hcharge : (c.nodeSelectorCharges ν a p.state.shape).total = 0 := by
          have hg : gridCount s ν a p.state.shape * matchingCount s ν M = 0 := hzero
          simp [nodeSelectorCharges, selectorCharges, s, hg, SelectorCharges.total]
        rw [hcharge, Nat.cast_zero]
        positivity
    have coeff : (4 + 2 + 2 ^ (1 + 1 / 128 : ℝ)) * saving ≤
        (4 + 2 + 2 ^ (1 + 1 / 128 : ℝ)) * (A * saving) :=
      mul_le_mul_of_nonneg_left saved (by positivity)
    have tableCoeff :
        2 * (↑(k - ν.val) : ℝ) * saving ≤ 2 * (↑(k - ν.val) : ℝ) * (A * saving) :=
      mul_le_mul_of_nonneg_left saved (by positivity)
    have combined := mul_le_mul_of_nonneg_right roundListCoefficient_nonfinal
      (show 0 ≤ A * saving by positivity)
    simp only [nodeListCost, roundListCoefficient, dite_eq_left hLast, ite_eq_left hLast]
    push_cast
    change (2 : ℝ) + (tableCount p.state.shape p.round m (s.B M p.round) : ℝ) +
      (leftoverCount s ν a p.state.shape : ℝ) + (exceptionalCount s ν a p.state.shape : ℝ) +
        (c.nodeSelectorCharges ν a p.state.shape).total ≤ (2 * (↑(k - ν.val) : ℝ) + 249) * A * saving
    linarith only [constants, tables, leftover, exceptional, selectorBound, coeff, tableCoeff, combined]
  · have eqRound : p.round = lastRound c.setup.rounds_pos := Fin.ext (by
      have fit := p.round.isLt
      change p.round.val = k - 1
      omega)
    obtain ⟨constants, tables⟩ := costs.2 eqRound
    have hB : (0 : ℝ) < s.B M p.round := by exact_mod_cast s.B_pos M p.round
    have eqCount : (p.state.cellCount : ℝ) / s.B M p.round = p.state.shape.rowBucketCount := by
      change (↑(s.B M p.round * p.state.shape.rowBucketCount) : ℝ) / s.B M p.round = _
      rw [Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ hB.ne']
    change (2 : ℝ) + (↑(p.state.shape.cellCount (s.B M (lastRound c.setup.rounds_pos))) : ℝ) /
      s.B M (lastRound c.setup.rounds_pos) <
        6 * ((M : ℝ) ^ (-s.gammaAt (lastRound c.setup.rounds_pos)) *
          p.state.shape.cellCount (s.B M (lastRound c.setup.rounds_pos))) at constants
    rw [← eqRound, eqCount] at constants
    change (tableCount p.state.shape (lastRound c.setup.rounds_pos) m
      (s.B M (lastRound c.setup.rounds_pos)) : ℝ) ≤
        2 * ((M : ℝ) ^ (-s.gammaAt (lastRound c.setup.rounds_pos)) *
          p.state.shape.cellCount (s.B M (lastRound c.setup.rounds_pos))) at tables
    rw [← eqRound] at tables
    simp only [nodeListCost, roundListCoefficient, dite_eq_right hLast, ite_eq_right hLast]
    push_cast
    change (2 : ℝ) + (tableCount p.state.shape p.round m (s.B M p.round) : ℝ) +
      p.state.shape.rowBucketCount ≤ 8 * A * saving
    change (2 : ℝ) + p.state.shape.rowBucketCount < 6 * saving at constants
    change (tableCount p.state.shape p.round m (s.B M p.round) : ℝ) ≤ 2 * saving at tables
    linarith only [constants, tables, saved]

theorem recursiveListTotal_le_bound {hA : c.schedule.Admissible} {X : c.RootArrays} {weights : c.Weights}
    (counts : ConstructionCountBounds c (c.forest hA X weights))
    (costs : ConstructionNodeCostBounds c (c.forest hA X weights)) :
    (c.recursiveListTotal (c.forest hA X weights) : ℝ) ≤ c.listLengthBound := by
  let s := c.schedule
  let nodes := c.forest hA X weights
  let A : ℝ := listFactor c.encodingLength₁ c.encodingLength₂
  let FM : ℝ := forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits
  let factor := A * (c.rootCount : ℝ) * FM ^ (k - 1) * (M : ℝ) ^ (2 - s.gamma)
  let charge := fun p : c.Node => (c.nodeListCost p : ℝ)
  have hM : (0 : ℝ) < M := by exact_mod_cast c.setup.rows_pos
  have hFM : 1 ≤ FM := by
    dsimp [FM]
    exact_mod_cast (show 1 ≤ forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits by
      unfold forestFactor
      omega)
  have exponent (v : Fin k) :
      (M : ℝ) ^ (2 + s.gamma * ((3 : ℝ) ^ v.val - 1)) *
        (M : ℝ) ^ (-s.gammaAt v) = (M : ℝ) ^ (2 - s.gamma) := by
    have schedule := (Obfuscation.lem_schedule k M m α c.setup).2.2.1.2.2 v
    change s.rhoBarBefore v = s.gamma * ((3 : ℝ) ^ v.val - 1) ∧ _ at schedule
    rw [← schedule.1]
    exact (costs.2 v).2.2
  have roundBound (v : Fin k) :
      (((nodes.filter fun p => decide (p.round = v)).map charge).sum) ≤
        (roundListCoefficient k v.val : ℝ) * 2 * factor := by
    let multiplier := (roundListCoefficient k v.val : ℝ) * A * (M : ℝ) ^ (-s.gammaAt v)
    have hmult : 0 ≤ multiplier := by dsimp [multiplier, A]; positivity
    calc
      _ ≤ (((nodes.filter fun p => decide (p.round = v)).map
          fun p => multiplier * (p.state.cellCount : ℝ)).sum) := by
        apply sum_pointwise_le
        intro p hp
        have pmem := (List.mem_filter.mp hp).1
        have pround := of_decide_eq_true (List.mem_filter.mp hp).2
        have h := c.nodeListCost_le costs pmem (descentForest_cells_pos c.rootAddresses c.invocationRule weights
          c.setup.rounds_pos c.setup.rows_pos hA X pmem)
        dsimp only [charge, multiplier]
        have hMultEq : (roundListCoefficient k p.round.val : ℝ) * A * (M : ℝ) ^ (-s.gammaAt p.round) =
            (roundListCoefficient k v.val : ℝ) * A * (M : ℝ) ^ (-s.gammaAt v) := by rw [pround]
        rw [← hMultEq, mul_assoc]
        exact h
      _ = multiplier * (roundCellCount nodes v : ℝ) := by
        rw [List.sum_map_mul_left]
        simp [roundCellCount, Nat.cast_list_sum, List.map_map, Function.comp_def]
      _ ≤ multiplier * (2 * c.rootCount * FM ^ v.val *
          (M : ℝ) ^ (2 + s.gamma * ((3 : ℝ) ^ v.val - 1))) :=
        mul_le_mul_of_nonneg_left (counts.2.2.1 v) hmult
      _ = (roundListCoefficient k v.val : ℝ) * 2 *
          (A * c.rootCount * FM ^ v.val * (M : ℝ) ^ (2 - s.gamma)) := by
        rw [← exponent v]
        dsimp [multiplier]
        ring
      _ ≤ _ := by
        have hp : FM ^ v.val ≤ FM ^ (k - 1) :=
          pow_le_pow_right₀ hFM (by have := v.isLt; omega)
        dsimp [factor]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by dsimp [A]; positivity)) (by positivity)) (by positivity)
  have limit : (∑ ν : Fin k, (roundListCoefficient k ν.val : ℝ)) * 2 =
      (totalLengthConstant k : ℝ) := by
    rw [mul_comm]
    exact_mod_cast roundListCoefficient_sum c.setup.rounds_pos
  have total : (nodes.map charge).sum ≤ (totalLengthConstant k : ℝ) * factor := by
    rw [sum_by_round nodes (fun p => p.round)]
    calc
      _ ≤ ∑ v : Fin k, (roundListCoefficient k v.val : ℝ) * 2 * factor :=
        Finset.sum_le_sum fun v _ => roundBound v
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, limit]
  unfold recursiveListTotal listLengthBound
  push_cast
  rw [List.map_map]
  change (6 : ℝ) * k + (nodes.map charge).sum ≤ _
  dsimp only [factor, A, FM, s] at total
  linarith only [total]

end ConstructionInputs

end Obfuscation.Bilinear

end
