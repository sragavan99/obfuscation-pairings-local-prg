module

public import Obfuscation.Statements.lem_count
public import Obfuscation.Lib.Bilinear.ForestCounting
public import Obfuscation.Proofs.lem_digit_facts
public import Obfuscation.Proofs.lem_forest_count
public import Obfuscation.Proofs.lem_rebucket
public import Obfuscation.Proofs.lem_schedule

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Fin (`List.sum_ofFn`), and
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`).

Proof of `lem_count`, combining the exact root size, the invocation count and the forest growth bound.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

private theorem countRootCells {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)
    (hA : c.schedule.Admissible) (X : c.RootArrays) (weights : c.Weights) :
    roundCellCount (c.forest hA X weights) (firstRound c.setup.rounds_pos) = c.rootCount * M ^ 2 := by
  unfold roundCellCount ConstructionInputs.forest
  rw [descentForest_first_filter]
  simp only [List.map_ofFn, List.sum_ofFn]
  have hRoot (i : Fin c.rootCount) :
      ((ForestNode.root c.schedule c.setup.rounds_pos c.setup.rows_pos i (X i) : c.Node).state.cellCount) =
        M ^ 2 :=
    ((lem_rebucket.2 k M m c.setup.rounds_pos c.setup.rows_pos
      (c.rootAddresses i) c.schedule (X i)).2.2.2.2.2 hA).2 c.powerOfTwo
  simp [hRoot]

theorem lem_count : Statements.lem_count := by
  intro k M m α c hd
  let s := c.schedule
  let W₀ : ℝ := 16 * listFactor c.encodingLength₁ c.encodingLength₂
  let K : ℝ := 1 + (2 : ℝ) ^ (1 / 64 : ℝ) + W₀ * (c.pBits : ℝ) ^ 2
  let F_M : ℝ := forestFactor c.encodingLength₁ c.encodingLength₂ c.pBits
  have hK : K ≤ F_M := by
    have hpow : (2 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 64 : ℝ) ≤ 1)
    dsimp [K, W₀, F_M, forestFactor]
    push_cast
    linarith only [hpow]
  have hSchedule := lem_schedule k M m α c.setup
  let hA : s.Admissible := hSchedule.2.2.1.1
  have hCross (v : Step k) : s.rhoBar v = s.rho v := hSchedule.2.2.1.2.1 v
  have hPrefix (v : Fin k) : s.rhoBarBefore v = s.gamma * ((3 : ℝ) ^ v.val - 1) :=
    (hSchedule.2.2.1.2.2 v).1
  have hbits : 0 < c.pBits := by
    have ⟨lo, hi⟩ := c.groupOrder_bounds (firstRound c.setup.rounds_pos)
    by_contra! h
    have he : c.pBits = 0 := by omega
    rw [he] at hi
    simp only [pow_zero] at hi
    omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast c.setup.rows_pos
  refine ⟨hA, fun X weights hX => ?_⟩
  let F := c.forest hA X weights
  have hRoot := countRootCells c hA X weights
  obtain ⟨hA', hDigits⟩ := lem_digit_facts c hd
  have hInv (node : c.Node) (hn : node ∈ F) (v : Step k) (hr : node.round = v.round)
      (hp : 0 < privateSumCount s v (c.rootAddresses node.address.root) node.state.shape) :
      invocationCount s (c.rootAddresses node.address.root) c.invocationRule v node.state.shape =
        weightedInvocations c.encodingLength₁ c.encodingLength₂ (s.r M v) ∧
      invocationCount s (c.rootAddresses node.address.root) c.invocationRule v node.state.shape ≤
        16 * listFactor c.encodingLength₁ c.encodingLength₂ * s.r M v := by
    have hsq := (hDigits X weights hX node hn v hr hp).2.1
    rw [invocationCount, ite_eq_right hp.ne']
    refine ⟨rfl, ?_⟩
    change 4 * payloadLength c.encodingLength₁ c.encodingLength₂ * digitBase (s.r M v) ^ 2 ≤ _
    calc
      _ ≤ 4 * payloadLength c.encodingLength₁ c.encodingLength₂ * (4 * s.r M v) :=
        Nat.mul_le_mul_left _ hsq
      _ = _ := by unfold listFactor; ring
  have hBudget (v : Step k) (node : c.Node) (hn : node ∈ F) (hr : node.round = v.round) :
      (invocationCount s (c.rootAddresses node.address.root) c.invocationRule v node.state.shape : ℝ) ≤
        W₀ * s.r M v := by
    by_cases hp : 0 < privateSumCount s v (c.rootAddresses node.address.root) node.state.shape
    · simpa [W₀] using (show
        (invocationCount s (c.rootAddresses node.address.root) c.invocationRule v node.state.shape : ℝ) ≤
          ((16 * listFactor c.encodingLength₁ c.encodingLength₂ * s.r M v : ℕ) : ℝ) by
          exact_mod_cast (hInv node hn v hr hp).2)
    · have hzero : privateSumCount s v (c.rootAddresses node.address.root) node.state.shape = 0 := by omega
      rw [invocationCount, ite_eq_left hzero, Nat.cast_zero]
      dsimp [W₀]
      positivity
  have hForest : ForestCountBound s c.setup.rounds_pos F W₀ :=
    lem_forest_count c.setup s hA c.rootCount c.pBits c.rootAddresses hbits c.invocationRule weights
      X hX W₀ (by dsimp [W₀]; positivity) hBudget
  refine ⟨⟨hRoot, ?_⟩, ?_, ?_, hInv⟩
  · rw [hRoot, mul_assoc]
    omega
  · intro v
    dsimp only
    have h := (hForest.1 v).1
    rw [hCross v] at h
    refine ⟨?_, ?_⟩
    · refine h.trans_eq ?_
      dsimp [W₀]
      ring
    · change K * ((M : ℝ) ^ s.rho v * (roundCellCount F v.round : ℝ)) ≤
        F_M * ((M : ℝ) ^ s.rho v * (roundCellCount F v.round : ℝ))
      exact mul_le_mul_of_nonneg_right hK (by positivity)
  · intro v
    have h := hForest.2 v
    rw [hPrefix v, hRoot, Nat.cast_mul, Nat.cast_pow] at h
    have hPow := pow_le_pow_left₀ (show 0 ≤ K by dsimp [K, W₀]; positivity) hK v.val
    calc
      _ ≤ K ^ v.val * (M : ℝ) ^ (s.gamma * ((3 : ℝ) ^ v.val - 1)) *
          ((c.rootCount : ℝ) * (M : ℝ) ^ (2 : ℕ)) := h
      _ ≤ F_M ^ v.val * (M : ℝ) ^ (s.gamma * ((3 : ℝ) ^ v.val - 1)) *
          ((c.rootCount : ℝ) * (M : ℝ) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity)
      _ = (c.rootCount : ℝ) * F_M ^ v.val *
            (M : ℝ) ^ (2 + s.gamma * ((3 : ℝ) ^ v.val - 1)) := by
        rw [Real.rpow_add hM', Real.rpow_two]
        ring
      _ ≤ _ := by
        change (c.rootCount : ℝ) * F_M ^ v.val * _ ≤ 2 * (c.rootCount : ℝ) * F_M ^ v.val * _
        have hnonneg : 0 ≤ (c.rootCount : ℝ) * F_M ^ v.val *
            (M : ℝ) ^ (2 + s.gamma * ((3 : ℝ) ^ v.val - 1)) := by dsimp [F_M]; positivity
        linarith only [hnonneg]

end Obfuscation

end
