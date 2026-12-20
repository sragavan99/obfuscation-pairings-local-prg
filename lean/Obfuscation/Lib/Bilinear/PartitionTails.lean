module

public import Obfuscation.Lib.Bilinear.CrossListFacts
public import CslibFrontier.Foundations.Combinatorics.BinomialTail
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Powerset

/-!
Outside Lean: CslibFrontier.Foundations.Combinatorics.BinomialTail
(`Cslib.sum_filter_le_abs_sub_choose_mul_pow_le`,
`Cslib.sum_filter_le_mul_sub_choose_mul_pow_le`),
Mathlib.Data.Finset.Powerset (`Finset.card_powersetCard`),
Mathlib.Analysis.Complex.ExponentialBounds (`Real.log_two_lt_d9`),
and Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_def_of_pos`).

Checks the exceptional-cell and cross-pair counts from the binomial tails
of the Hamming distance on the binary cube.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private def bitSupport {s : ℕ} (f : Fin s → Bool) : Finset (Fin s) :=
  Finset.univ.filter fun i => f i = true

private theorem bitSupport_injective (s : ℕ) :
    Function.Injective (bitSupport (s := s)) := by
  intro f g he
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [bitSupport] using Iff.of_eq (congrArg (i ∈ ·) he)

private theorem bitSupport_card_le {s : ℕ} (f : Fin s → Bool) : (bitSupport f).card ≤ s := by
  simpa using Finset.card_le_univ (bitSupport f)

private theorem bitSupport_xor_card (s x y : ℕ) :
    (bitSupport (fun i : Fin s => x.testBit i.val ^^ y.testBit i.val)).card =
      wordDistance s x y := by
  simp only [bitSupport, wordDistance_eq_sum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x.testBit i.val <;> cases y.testBit i.val <;> rfl

private theorem distanceCode_injective {B s : ℕ} (hB : B = 2 ^ s) (x : ℕ) :
    Function.Injective (fun y : Fin B => fun i : Fin s => x.testBit i.val ^^ y.val.testBit i.val) := by
  intro y z h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s
  · have he := congrFun h ⟨i, hi⟩
    change (x.testBit i ^^ y.val.testBit i) = (x.testBit i ^^ z.val.testBit i) at he
    have hx (a b c : Bool) : (a ^^ b) = (a ^^ c) → b = c := by
      cases a <;> cases b <;> cases c <;> decide
    exact hx _ _ _ he
  · have hb : B ≤ 2 ^ i := hB ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (y.isLt.trans_le hb), Nat.testBit_lt_two_pow (z.isLt.trans_le hb)]

private theorem support_count_le_choose (s : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.univ.filter fun f : Fin s → Bool => p (bitSupport f).card).card : ℝ) ≤
      ∑ k ∈ Finset.range (s + 1) with p k, (s.choose k : ℝ) := by
  let U := (Finset.univ : Finset (Fin s → Bool)).filter fun f => p (bitSupport f).card
  let R := (Finset.range (s + 1)).filter p
  have he : U.card = ∑ k ∈ R, (U.filter fun f => (bitSupport f).card = k).card :=
    Finset.card_eq_sum_card_fiberwise fun f hf =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (bitSupport_card_le f)),
        (Finset.mem_filter.mp hf).2⟩
  have hf (k : ℕ) : (U.filter fun f => (bitSupport f).card = k).card ≤ s.choose k := by
    have hh := Finset.card_le_card_of_injOn (bitSupport (s := s))
      (s := U.filter fun f => (bitSupport f).card = k)
      (t := (Finset.univ : Finset (Fin s)).powersetCard k)
      (fun f hf => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)
      (bitSupport_injective s).injOn
    simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hh
  change (U.card : ℝ) ≤ _
  rw [he, Nat.cast_sum]
  exact Finset.sum_le_sum fun k _ => by exact_mod_cast hf k

theorem wordBall_le_choose {s : ℕ} (x : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.univ.filter fun y : Fin (2 ^ s) => p (wordDistance s x y.val)).card : ℝ) ≤
      ∑ k ∈ Finset.range (s + 1) with p k, (s.choose k : ℝ) := by
  let T := (Finset.univ : Finset (Fin s → Bool)).filter fun f => p (bitSupport f).card
  have hc := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset (Fin (2 ^ s))).filter fun y => p (wordDistance s x y.val))
    (t := T) (fun y : Fin (2 ^ s) => fun i : Fin s => x.testBit i.val ^^ y.val.testBit i.val)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [bitSupport_xor_card]
      exact (Finset.mem_filter.mp hy).2⟩)
    (distanceCode_injective (rfl : 2 ^ s = 2 ^ s) x).injOn
  exact (by exact_mod_cast hc : (_ : ℝ) ≤ (T.card : ℝ)).trans (support_count_le_choose s p)

private theorem gridDistance_count_le_choose {B s : ℕ} (hB : B = 2 ^ s)
    (E : Finset (GridCell B)) (p : ℕ → Prop) [DecidablePred p]
    (hE : ∀ c ∈ E, p (gridDistance s c)) :
    (E.card : ℝ) ≤ (B : ℝ) * ∑ k ∈ Finset.range (s + 1) with p k, (s.choose k : ℝ) := by
  let T := Finset.univ.filter fun f : Fin s → Bool => p (bitSupport f).card
  let S := (Finset.univ : Finset (Fin B)) ×ˢ T
  let code := fun c : GridCell B => (c.1, fun i : Fin s => c.1.val.testBit i.val ^^ c.2.val.testBit i.val)
  have hcode : Function.Injective code := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have hx : x = x' := congrArg Prod.fst h
    subst x'
    exact Prod.ext rfl (distanceCode_injective hB x.val (congrArg Prod.snd h))
  have hc := Finset.card_le_card_of_injOn (s := E) (t := S) code
    (fun c hc => by
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change p (bitSupport (fun i : Fin s => c.1.val.testBit i.val ^^ c.2.val.testBit i.val)).card
      rw [bitSupport_xor_card]
      exact hE c hc)
    hcode.injOn
  have hc' : (E.card : ℝ) ≤ (B : ℝ) * T.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (support_count_le_choose s p) (Nat.cast_nonneg _))

private theorem binomial_half_sum (s : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range (s + 1)) :
    (∑ i ∈ A, (s.choose i : ℝ) * (1 / 2) ^ i * (1 - 1 / 2) ^ (s - i)) =
      (∑ i ∈ A, (s.choose i : ℝ)) / (2 : ℝ) ^ s := by
  rw [div_eq_mul_inv (∑ i ∈ A, (s.choose i : ℝ)) ((2 : ℝ) ^ s), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hs : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA hi))
  rw [mul_assoc, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_of_le hs, one_div_pow, one_div]

private theorem binary_abs_tail {s : ℕ} (hs : 0 < s) :
    (∑ k ∈ Finset.range (s + 1) with (s : ℝ) / 16 ≤ |((k : ℕ) : ℝ) - s * (1 / 2)|,
      (s.choose k : ℝ)) ≤ (2 : ℝ) ^ s * (2 * Real.exp (-(s : ℝ) / 128)) := by
  have h := Cslib.sum_filter_le_abs_sub_choose_mul_pow_le s hs (p := 1 / 2) (t := (s : ℝ) / 16)
    (by norm_num) (by norm_num) (by positivity)
  rw [binomial_half_sum _ _ (Finset.filter_subset _ _)] at h
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have he : -2 * ((s : ℝ) / 16) ^ 2 / s = -(s : ℝ) / 128 := by field_simp; ring
  rw [he] at h
  exact ((div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ s)).mp h).trans_eq (mul_comm _ _)

private theorem binary_low_tail {s : ℕ} (hs : 0 < s) :
    (∑ k ∈ Finset.range (s + 1) with (s : ℝ) * (5 / 64) ≤ s * (1 / 2) - ((k : ℕ) : ℝ),
      (s.choose k : ℝ)) ≤ (2 : ℝ) ^ s * Real.exp (-(s : ℝ) * (25 / 2048)) := by
  have h := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le s hs (p := 1 / 2)
    (t := (s : ℝ) * (5 / 64)) (by norm_num) (by norm_num) (by positivity)
  rw [binomial_half_sum _ _ (Finset.filter_subset _ _)] at h
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have he : -2 * ((s : ℝ) * (5 / 64)) ^ 2 / s = -(s : ℝ) * (25 / 2048) := by field_simp; ring
  rw [he] at h
  exact ((div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ s)).mp h).trans_eq (mul_comm _ _)

private theorem exponential_grid_bound (s : ℕ) {d e : ℝ} (h : Real.log 2 * d ≤ e) :
    (2 : ℝ) ^ s * (2 : ℝ) ^ s * Real.exp (-e * s) ≤ ((2 : ℝ) ^ s) ^ (2 - d) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hp : (2 : ℝ) ^ s = Real.exp (s * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [hp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg s)
  linarith

theorem partition_exceptional_count {B s r : ℕ} (hB : B = 2 ^ s) :
    ((partition B r).exceptional.card : ℝ) ≤ 2 * (B : ℝ) ^ ((2 : ℝ) - 1 / 128) := by
  by_cases hs : s = 0
  · subst s B
    rw [show (2 : ℕ) ^ 0 = 1 by decide, Nat.cast_one, Real.one_rpow, mul_one]
    have hcard : (partition 1 r).exceptional.card ≤ 1 := by
      simpa only [Fintype.card_prod, Fintype.card_fin, one_mul] using
        Finset.card_le_univ (partition 1 r).exceptional
    exact (by exact_mod_cast hcard : ((partition 1 r).exceptional.card : ℝ) ≤ 1).trans (by norm_num)
  · have hs' := Nat.pos_of_ne_zero hs
    have hlog : Nat.log 2 B = s := hB ▸ Nat.log_pow (by decide) s
    have hb : (B : ℝ) = (2 : ℝ) ^ s := by exact_mod_cast hB
    have hcard := gridDistance_count_le_choose hB (partition B r).exceptional
      (fun k => (s : ℝ) / 16 ≤ |(k : ℝ) - s * (1 / 2)|) (by
        intro c hc
        rw [partition_exceptional_iff, hlog, outsideBand, decide_eq_true_eq] at hc
        rcases hc with hlo | hhi
        · have hlo' : (16 : ℝ) * (gridDistance s c : ℝ) < 7 * (s : ℝ) := by exact_mod_cast hlo
          exact le_abs.mpr (Or.inr (by linarith))
        · have hhi' : (9 : ℝ) * (s : ℝ) < 16 * (gridDistance s c : ℝ) := by exact_mod_cast hhi
          exact le_abs.mpr (Or.inl (by linarith)))
    have hcap := mul_le_mul_of_nonneg_left (binary_abs_tail hs') (Nat.cast_nonneg B : 0 ≤ (B : ℝ))
    rw [hb]
    calc
      _ ≤ (B : ℝ) * ((2 : ℝ) ^ s * (2 * Real.exp (-(s : ℝ) / 128))) := hcard.trans hcap
      _ = 2 * ((2 : ℝ) ^ s * (2 : ℝ) ^ s * Real.exp (-(1 / 128 : ℝ) * s)) := by
        rw [hb]
        rw [show -(s : ℝ) / 128 = -(1 / 128 : ℝ) * s by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exponential_grid_bound s (d := 1 / 128) (e := 1 / 128)
          (by linarith [Real.log_two_lt_d9])) (by norm_num)

theorem partition_crossPairs_count {B s r : ℕ} (hB : B = 2 ^ s) :
    ((partition B r).crossPairs.card : ℝ) ≤ (B : ℝ) ^ ((2 : ℝ) - 1 / 64) := by
  by_cases hs : s = 0
  · subst s B
    rw [show (2 : ℕ) ^ 0 = 1 by decide, Nat.cast_one, Real.one_rpow]
    have hcard : (partition 1 r).crossPairs.card ≤ 1 := by
      simpa only [Fintype.card_prod, Fintype.card_fin, one_mul] using
        Finset.card_le_univ (partition 1 r).crossPairs
    exact_mod_cast hcard
  · have hs' := Nat.pos_of_ne_zero hs
    have hb : (B : ℝ) = (2 : ℝ) ^ s := by exact_mod_cast hB
    have hcard := gridDistance_count_le_choose hB (partition B r).crossPairs
      (fun k => (s : ℝ) * (5 / 64) ≤ s * (1 / 2) - (k : ℝ)) (by
        intro c hc
        have hh := partition_crossPair_dist hB hc
        have hh' : (64 : ℝ) * (gridDistance s c : ℝ) ≤ 27 * (s : ℝ) := by exact_mod_cast hh
        linarith)
    have hcap := mul_le_mul_of_nonneg_left (binary_low_tail hs') (Nat.cast_nonneg B : 0 ≤ (B : ℝ))
    rw [hb]
    calc
      _ ≤ (B : ℝ) * ((2 : ℝ) ^ s * Real.exp (-(s : ℝ) * (25 / 2048))) := hcard.trans hcap
      _ = (2 : ℝ) ^ s * (2 : ℝ) ^ s * Real.exp (-(25 / 2048 : ℝ) * s) := by
        rw [hb, show -(s : ℝ) * (25 / 2048) = -(25 / 2048 : ℝ) * s by ring, mul_assoc]
      _ ≤ _ := exponential_grid_bound s (d := 1 / 64) (e := 25 / 2048)
        (by linarith [Real.log_two_lt_d9])

end Obfuscation.Bilinear

end
