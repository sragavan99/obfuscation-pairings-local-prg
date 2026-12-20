module

public import Obfuscation.Lib.Bilinear.PartitionTails
public import Mathlib.Data.Nat.Choose.Sum

/-!
Outside Lean: Mathlib.Data.Finset.Card (`Finset.card_le_card_of_surjOn`),
Mathlib.Data.Nat.Choose.Sum (`add_pow`), and
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`, `Real.rpow_mul`,
`Real.rpow_le_rpow_iff`).

Checks that the greedy colours of the q-bit cube fit in its open Hamming
ball bound and estimates that bound by a weighted binomial sum.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

def colourBudget (q : ℕ) : ℕ :=
  if q = 0 then 1 else ∑ j ∈ Finset.range (q + 1) with 4 * j < q, q.choose j

theorem greedyColour_lt_budget {q : ℕ} (word : Fin (2 ^ q)) :
    (greedyColours q).getD word.val 0 < colourBudget q := by
  by_cases hq : q = 0
  · subst q
    have hw : word.val = 0 := by have := word.isLt; omega
    rw [hw]
    decide
  · let V := (Finset.univ : Finset (Fin (2 ^ q))).filter fun other => 4 * wordDistance q word.val other.val < q
    let f := fun w : Fin (2 ^ q) => (greedyColours q).getD w.val 0
    have hcount : f word + 1 ≤ V.card := by
      have h := Finset.card_le_card_of_surjOn f
        (s := V) (t := Finset.range (f word + 1)) (by
          intro i hi
          have hi' : i < f word + 1 := Finset.mem_range.mp hi
          by_cases he : i = f word
          · exact ⟨word, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [wordDistance] using Nat.pos_of_ne_zero hq⟩, he.symm⟩
          · obtain ⟨w, hw, hd, hc⟩ := (greedyColours_facts q).2 word |>.2 i (show i < f word by omega)
            let other : Fin (2 ^ q) := ⟨w, hw.trans word.isLt⟩
            exact ⟨other, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hc⟩)
      simpa only [Finset.card_range] using h
    have hball := wordBall_le_choose (s := q) word.val (fun j => 4 * j < q)
    have hball' : V.card ≤ ∑ j ∈ Finset.range (q + 1) with 4 * j < q, q.choose j := by
      exact_mod_cast hball
    unfold colourBudget
    rw [ite_eq_right hq]
    exact hcount.trans hball'

private theorem binomial_colour_estimate (q : ℕ) :
    (∑ j ∈ Finset.range (q + 1) with 4 * j < q, (q.choose j : ℝ)) ≤
      ((3 : ℝ) ^ (1 / 4 : ℝ) * (4 / 3)) ^ q := by
  let R := (Finset.range (q + 1)).filter fun j => 4 * j < q
  calc
    _ ≤ ∑ j ∈ R, (3 : ℝ) ^ ((q : ℝ) / 4) * ((1 / 3 : ℝ) ^ j * (q.choose j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjq : (4 : ℝ) * j < q := by
        exact_mod_cast (Finset.mem_filter.mp hj).2
      have hu : (1 : ℝ) ≤ (3 : ℝ) ^ ((q : ℝ) / 4 - (j : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      have he : (3 : ℝ) ^ ((q : ℝ) / 4 - (j : ℝ)) =
          (3 : ℝ) ^ ((q : ℝ) / 4) * (1 / 3 : ℝ) ^ j := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, one_div_pow, one_div]
      rw [he] at hu
      rw [← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (q.choose j))
    _ ≤ ∑ j ∈ Finset.range (q + 1), (3 : ℝ) ^ ((q : ℝ) / 4) *
        ((1 / 3 : ℝ) ^ j * (q.choose j : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = _ := by
      rw [← Finset.mul_sum, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)),
        ← Real.rpow_mul (by norm_num)]
      have hsum : (∑ j ∈ Finset.range (q + 1), (1 / 3 : ℝ) ^ j * (q.choose j : ℝ)) =
          (4 / 3 : ℝ) ^ q := by
        simpa only [one_pow, mul_one, show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] using
          (add_pow (1 / 3 : ℝ) 1 q).symm
      rw [hsum, div_eq_mul_inv, one_div, mul_comm (q : ℝ) (4 : ℝ)⁻¹]

theorem colourBudget_le (q : ℕ) : (colourBudget q : ℝ) ≤ (2 : ℝ) ^ (7 / 8 * (q : ℝ)) := by
  by_cases hq : q = 0
  · subst q
    simp [colourBudget]
  · have hbase : (3 : ℝ) ^ (1 / 4 : ℝ) * (4 / 3) ≤ (2 : ℝ) ^ (7 / 8 : ℝ) := by
      apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 8 by norm_num)).mp
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      norm_num [show (1 / 4 : ℝ) * 8 = (2 : ℕ) by norm_num,
        show (7 / 8 : ℝ) * 8 = (7 : ℕ) by norm_num, Real.rpow_natCast]
    unfold colourBudget
    rw [ite_eq_right hq, Nat.cast_sum]
    refine (binomial_colour_estimate q).trans ?_
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hbase _

end Obfuscation.Bilinear

end
