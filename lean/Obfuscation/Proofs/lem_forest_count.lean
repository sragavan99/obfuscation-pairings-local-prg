module

public import Obfuscation.Statements.lem_forest_count
public import Obfuscation.Lib.Bilinear.ForestCounting
public import Obfuscation.Lib.Bilinear.Floors
public import Obfuscation.Proofs.lem_cross_descent
public import Obfuscation.Proofs.lem_descent_terminates
public import Obfuscation.Proofs.lem_weighted_descent
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Ring.Finset (`Nat.cast_list_sum`),
Mathlib.Algebra.BigOperators.Ring.List (`List.sum_map_mul_left`), and
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`).

Proof of `lem_forest_count`, generation-by-generation cell counts with multiplicity.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

private theorem sum_map_le {A : Type} (xs : List A) (f g : A → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons] using
      add_le_add (h x (List.mem_cons_self)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sum_filter_map_le {A : Type} (xs : List A) (p : A → Bool) (f : A → ℝ)
    (h : ∀ x, 0 ≤ f x) : ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simpa only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] using ih.trans (le_add_of_nonneg_left (h x))
    · simpa only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons] using
        add_le_add (le_refl (f x)) ih

private theorem crossGrowth {k M m : ℕ} {α : ℝ} (δ : Setup k M m α)
    (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round (s.B M ν.round)) (hS : S.Reduced) :
    ((crossChild s ν a S).cellCount : ℝ) ≤
      (1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar ν * S.cellCount := by
  have hc := (lem_cross_descent k M m α δ s ν a S hS).2.2.2.2.2.2
  unfold CrossCounts at hc
  dsimp only at hc
  have hCount := calc
    ((crossChild s ν a S).cellCount : ℝ) ≤ _ := by exact_mod_cast hc.2.1
    _ ≤ _ := hc.2.2
  have hbase : (1 : ℝ) ≤ M := by exact_mod_cast δ.rows_pos
  have hr : (s.r M ν : ℝ) ≤ (M : ℝ) ^ s.rhoBar ν := (s.r_bounds δ.rows_pos ν).2.trans
    (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _))
  have hB := s.B_crossing δ.rows_pos ν
  refine hCount.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  ring_nf at hB ⊢
  linarith only [hB, hr]

private theorem childGrowth {k M m roots n : ℕ} {α : ℝ} (δ : Setup k M m α)
    (s : Schedule k) (hA : s.Admissible) (a : Fin roots → Addresses k M m)
    (W : ForestRule k M) (weights : ForestWeights s a W n) (hn : 0 < n) (W₀ : ℝ) (hW₀ : 0 ≤ W₀)
    (ν : Step k) (p : ForestNode s M m roots n) (hp : p.round = ν.round)
    (hReduced : p.state.Reduced) (hBit : p.state.Bit)
    (hbudget : (invocationCount s (a p.address.root) W ν p.state.shape : ℝ) ≤ W₀ * (s.r M ν : ℝ)) :
    ((p.children a W weights δ.rows_pos hA).map fun c => (c.state.cellCount : ℝ)).sum ≤
      ((1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar ν +
        W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rho ν) * p.state.cellCount := by
  rcases p with ⟨round, addr, S⟩
  dsimp only at hp hReduced hBit hbudget ⊢
  subst round
  let hdiv := s.B_dvd_of_admissible M δ.rows_pos hA ν
  let invCount := invocationCount s (a addr.root) W ν S.shape
  let sub : ForestNode s M m roots n := ForestNode.subtraction s ν (a addr.root) addr S
  let weighted : List (ForestNode s M m roots n) :=
    (List.finRange invCount).flatMap fun i =>
      (List.finRange n).flatMap fun b₁ =>
        (List.finRange n).map fun b₂ =>
          ForestNode.weighted s ν (a addr.root) addr S hdiv i.val
            (weights addr ν S.shape i) b₁ b₂
  have he : (ForestNode.mk ν.round addr S).children a W weights δ.rows_pos hA =
      (sub :: weighted).filter fun c => decide (0 < c.state.cellCount) := by
    unfold ForestNode.children
    split
    · rfl
    · rename_i h
      exact (h ν.isLt).elim
  rw [he]
  refine (sum_filter_map_le _ _ _ (fun c => by positivity)).trans ?_
  have hSub : (sub.state.cellCount : ℝ) ≤
      (1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar ν * S.cellCount :=
    crossGrowth δ s ν (a addr.root) S hReduced
  have hweighted (c : ForestNode s M m roots n) (hc : c ∈ weighted) :
      (c.state.cellCount : ℝ) ≤ S.cellCount := by
    simp only [weighted, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨i, _, b₁, _, b₂, _, rfl⟩ := hc
    have h := (lem_weighted_descent k M m α δ s ν (a addr.root) S hReduced
      hBit hdiv n hn (weights addr ν S.shape i)).2.1 b₁ b₂
    exact_mod_cast h.2.2.2.2.2
  have hlength : weighted.length = invCount * n ^ 2 := by
    simp [weighted, List.length_flatMap, List.sum_replicate, pow_two]
  have hwSum : (weighted.map fun c => (c.state.cellCount : ℝ)).sum ≤
      (invCount : ℝ) * (n : ℝ) ^ 2 * S.cellCount := by
    refine (sum_map_le weighted _ _ hweighted).trans_eq ?_
    simp [List.sum_replicate, hlength, nsmul_eq_mul]
  have hInv : (invCount : ℝ) * (n : ℝ) ^ 2 ≤
      W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rho ν := by
    calc
      _ ≤ (W₀ * (s.r M ν : ℝ)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ ≤ _ := by
        rw [mul_right_comm W₀]
        exact mul_le_mul_of_nonneg_left (s.r_bounds δ.rows_pos ν).2 (by positivity)
  simp only [List.map_cons, List.sum_cons]
  rw [add_mul]
  exact add_le_add hSub (hwSum.trans (mul_le_mul_of_nonneg_right hInv (by positivity)))

private theorem rhoBarPrefixNext {k : ℕ} (s : Schedule k) (v : Step k) :
    s.rhoBarBefore v.next = s.rhoBarBefore v.round + s.rhoBar v := by
  have hset : Finset.univ.filter (fun u : Step k => u.round < v.next) =
      insert v (Finset.univ.filter (fun u : Step k => u.round < v.round)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, Step.round, Step.next]
    omega
  rw [Schedule.rhoBarBefore, hset, Finset.sum_insert, Schedule.rhoBarBefore, add_comm]
  simp

private theorem forest_iterate {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (s : Schedule k)
    (N : Fin k → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (next : ∀ v : Step k, N v.next ≤ C * (M : ℝ) ^ s.rhoBar v * N v.round) (i : Fin k) :
    N i ≤ C ^ i.val * (M : ℝ) ^ s.rhoBarBefore i * N (firstRound hk) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨t, ht⟩ := i
  induction t with
  | zero =>
    have hBefore : s.rhoBarBefore (firstRound hk) = 0 := by
      simp [Schedule.rhoBarBefore, firstRound, Step.round, Fin.lt_def]
    change N (firstRound hk) ≤ C ^ (0 : ℕ) * (M : ℝ) ^ s.rhoBarBefore (firstRound hk) * _
    simp [hBefore]
  | succ t ih =>
    let v : Step k := ⟨t, by omega⟩
    change N v.next ≤ C ^ (t + 1) * (M : ℝ) ^ s.rhoBarBefore v.next * N (firstRound hk)
    calc
      _ ≤ C * (M : ℝ) ^ s.rhoBar v * N v.round := next v
      _ ≤ C * (M : ℝ) ^ s.rhoBar v *
          (C ^ t * (M : ℝ) ^ s.rhoBarBefore v.round * N (firstRound hk)) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = _ := by
        rw [rhoBarPrefixNext, Real.rpow_add hM', pow_succ]
        ring

theorem lem_forest_count : Statements.lem_forest_count := by
  intro k M m α δ s hA roots n a hn W weights X hX W₀ hW₀
  dsimp only
  intro budget
  let F := descentForest s a W weights δ.rounds_pos δ.rows_pos hA X
  let C := 1 + (2 : ℝ) ^ (1 / 64 : ℝ) + W₀ * (n : ℝ) ^ 2
  have hInvariants := (lem_descent_terminates δ s hA roots n a hn W weights X hX).1
  have hStep (v : Step k) :
      (roundCellCount F v.next : ℝ) ≤
        ((1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar v +
          W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rho v) * roundCellCount F v.round := by
    let P := F.filter fun c => decide (c.round = v.round)
    let next := ForestNode.children a W weights δ.rows_pos hA
    let S := (1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar v +
          W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rho v
    unfold roundCellCount
    rw [descentForest_step_filter a W weights δ.rounds_pos δ.rows_pos hA X v,
      map_sum_flatMap, Nat.cast_list_sum, Nat.cast_list_sum]
    simp only [List.map_map]
    change _ ≤ S * (P.map fun p => (p.state.cellCount : ℝ)).sum
    rw [← List.sum_map_mul_left]
    apply sum_map_le
    intro p hp
    obtain ⟨hmem, hround⟩ := List.mem_filter.mp hp
    have e : p.round = v.round := of_decide_eq_true hround
    have hinv := hInvariants p hmem
    change ((((next p).map fun c => c.state.cellCount).sum : ℕ) : ℝ) ≤ _
    rw [Nat.cast_list_sum, List.map_map]
    exact childGrowth δ s hA a W weights hn W₀ hW₀ v p e hinv.1 hinv.2.1 (budget v p hmem e)
  have hScale (v : Step k) :
      ((1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar v +
          W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rho v) * roundCellCount F v.round ≤
        C * (M : ℝ) ^ s.rhoBar v * roundCellCount F v.round := by
    have hbase : (1 : ℝ) ≤ M := by exact_mod_cast δ.rows_pos
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase (le_max_left (s.rho v)
      (s.beta v.next - s.beta v.round / 64))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ W₀ * (n : ℝ) ^ 2 by positivity)
    calc
      _ ≤ (1 + (2 : ℝ) ^ (1 / 64 : ℝ)) * (M : ℝ) ^ s.rhoBar v +
          W₀ * (n : ℝ) ^ 2 * (M : ℝ) ^ s.rhoBar v := add_le_add (le_refl _) h
      _ = _ := by dsimp [C]; ring
  exact ⟨fun v => ⟨hStep v, hScale v⟩, forest_iterate δ.rounds_pos δ.rows_pos s
    (fun i => (roundCellCount F i : ℝ)) C (by dsimp [C]; positivity)
    (fun v => (hStep v).trans (hScale v))⟩

end Obfuscation

end
