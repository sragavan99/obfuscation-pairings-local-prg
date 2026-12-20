module

public import Obfuscation.Lib.Bilinear.GreedyColourCount

/-!
Outside Lean: Mathlib.Data.Fintype.Sigma (`Fintype.card_sigma`),
Mathlib.Data.Fintype.Card (`Finset.card_compl`, `Fintype.card_le_of_injective`),
Mathlib.Data.Finset.Powerset (`Finset.card_powersetCard`),
Mathlib.Data.Nat.Choose.Sum (`Nat.sum_range_choose`), and
Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_le_rpow_of_exponent_le`,
`Real.rpow_mul`).

Checks the number of ordinary coloured classes by counting the support,
common bits off the support, and colour of every class.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private def keySupport (s u : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun i => u.testBit i.val = true

private theorem keySupport_cell {B : ℕ} (s : ℕ) (c : GridCell B) :
    (keySupport s (partitionClass c).1).card = gridDistance s c := by
  rw [keySupport, Finset.card_filter, gridDistance, wordDistance_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [partitionClass, Nat.testBit_xor]
  cases c.1.val.testBit i.val <;> cases c.2.val.testBit i.val <;> rfl

private theorem key_facts {B s : ℕ} (hB : B = 2 ^ s) {u : (ℕ × ℕ) × ℕ}
    (hu : u ∈ partitionKeySet B) :
    let support := keySupport s u.1.1
    u.1.1 < 2 ^ s ∧ u.1.2 < 2 ^ s ∧ 7 * s ≤ 16 * support.card ∧
      u.2 < colourBudget support.card ∧ ∀ i ∈ support, u.1.2.testBit i.val = false := by
  obtain ⟨c, hc, rfl⟩ := (partitionKeySet_mem 1 u).mp hu
  have hlog : Nat.log 2 B = s := hB ▸ Nat.log_pow (by decide) s
  rw [partition_exceptional_iff, hlog] at hc
  replace hc : 7 * s ≤ 16 * gridDistance s c := by
    rw [outsideBand, decide_eq_true_eq, not_or] at hc
    exact Nat.le_of_not_gt hc.1
  have hq : gridDistance s c < ((List.range (s + 1)).map greedyColours).length := by
    simpa [gridDistance] using Nat.lt_succ_of_le (wordDistance_le s c.1.val c.2.val)
  have hget : ((List.range (s + 1)).map greedyColours).getD (gridDistance s c) [] =
      greedyColours (gridDistance s c) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some,
      List.getElem_map, List.getElem_range]
  change (partitionClass c).1 < _ ∧ (partitionClass c).2 < _ ∧
    7 * s ≤ 16 * (keySupport s (partitionClass c).1).card ∧
    ((partitionKey B c).2 < colourBudget (keySupport s (partitionClass c).1).card) ∧ _
  rw [keySupport_cell]
  have hx : c.1.val < 2 ^ s := hB ▸ c.1.isLt
  have hy : c.2.val < 2 ^ s := hB ▸ c.2.isLt
  refine ⟨Nat.xor_lt_two_pow hx hy, Nat.and_lt_two_pow _ hy, hc, ?_, ?_⟩
  · simp only [partitionKey, colouredClass, hlog, hget]
    exact greedyColour_lt_budget ⟨orientationWord s c, orientationWord_lt s c⟩
  · intro i hi
    have he : (c.1.val ^^^ c.2.val).testBit i.val = true := (Finset.mem_filter.mp hi).2
    rw [Nat.testBit_xor] at he
    change (c.1.val &&& c.2.val).testBit i.val = false
    rw [Nat.testBit_and]
    cases hxbit : c.1.val.testBit i.val <;> cases hybit : c.2.val.testBit i.val <;>
      simp_all only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_true]

private abbrev keyCodes (s q : ℕ) :=
  Σ H : ↥((Finset.univ : Finset (Fin s)).powersetCard q),
    (↥H.valᶜ → Bool) × Fin (colourBudget q)

private theorem keyCodes_card (s q : ℕ) :
    Fintype.card (keyCodes s q) = s.choose q * (2 ^ (s - q) * colourBudget q) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin]
  have hcard (H : ↥((Finset.univ : Finset (Fin s)).powersetCard q)) : H.val.card = q :=
    (Finset.mem_powersetCard.mp H.property).2
  simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

private theorem partition_keyFiber_card {B s q : ℕ} (hB : B = 2 ^ s) :
    ((partitionKeySet B).filter fun u => (keySupport s u.1.1).card = q).card ≤
      s.choose q * (2 ^ (s - q) * colourBudget q) := by
  let U := (partitionKeySet B).filter fun u => (keySupport s u.1.1).card = q
  let H := fun u : ↥U => keySupport s u.val.1.1
  have hu (u : ↥U) := key_facts hB (Finset.mem_filter.mp u.property).1
  have hq (u : ↥U) : (H u).card = q := (Finset.mem_filter.mp u.property).2
  let encode : ↥U → keyCodes s q := fun u =>
    ⟨⟨H u, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq u⟩⟩,
      (fun i => u.val.1.2.testBit i.val.val),
      ⟨u.val.2, (hq u) ▸ (hu u).2.2.2.1⟩⟩
  have hencode : Function.Injective encode := by
    intro u v he
    apply Subtype.ext
    have hsup : H u = H v := congrArg (fun d : keyCodes s q => d.1.val) he
    have hcolor : u.val.2 = v.val.2 := congrArg (fun d : keyCodes s q => d.2.2.val) he
    apply Prod.ext _ hcolor
    apply Prod.ext
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < s
      · apply Bool.eq_iff_iff.mpr
        simpa [H, keySupport] using Iff.of_eq (congrArg (⟨i, hi⟩ ∈ ·) hsup)
      · have hle : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow ((hu u).1.trans_le hle), Nat.testBit_lt_two_pow ((hu v).1.trans_le hle)]
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < s
      · let j : Fin s := ⟨i, hi⟩
        have hread := congrArg (fun d : keyCodes s q =>
          if h : j ∈ d.1.valᶜ then d.2.1 ⟨j, h⟩ else false) he
        have hextend (w : ↥U) :
            (if j ∈ (H w)ᶜ then w.val.1.2.testBit i else false) = w.val.1.2.testBit i := by
          split
          · rfl
          · rename_i hn
            exact ((hu w).2.2.2.2 j (by simpa using hn)).symm
        change (if j ∈ (H u)ᶜ then u.val.1.2.testBit i else false) =
          (if j ∈ (H v)ᶜ then v.val.1.2.testBit i else false) at hread
        exact (hextend u).symm.trans (hread.trans (hextend v))
      · have hle : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow ((hu u).2.1.trans_le hle), Nat.testBit_lt_two_pow ((hu v).2.1.trans_le hle)]
  have hh := Fintype.card_le_of_injective encode hencode
  rw [Fintype.card_coe, keyCodes_card] at hh
  exact hh

theorem partitionKeySet_card_le {B s : ℕ} (hB : B = 2 ^ s) :
    ((partitionKeySet B).card : ℝ) ≤ (B : ℝ) ^ ((2 : ℝ) - 7 / 128) := by
  let Q := (Finset.range (s + 1)).filter fun q => 7 * s ≤ 16 * q
  let weight := fun u : (ℕ × ℕ) × ℕ => (keySupport s u.1.1).card
  have hsum : (partitionKeySet B).card =
      ∑ q ∈ Q, ((partitionKeySet B).filter fun u => weight u = q).card :=
    Finset.card_eq_sum_card_fiberwise fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [weight] using Finset.card_le_univ (keySupport s u.1.1))),
        (key_facts hB hu).2.2.1⟩
  rw [hsum, Nat.cast_sum]
  have hfac (q : ℕ) (hq : q ∈ Q) :
      (2 : ℝ) ^ (s - q : ℕ) * (colourBudget q : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) - 7 * s / 128) := by
    obtain ⟨hq', hlo⟩ := Finset.mem_filter.mp hq
    have hle : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq')
    have hlo' : (7 : ℝ) * s ≤ 16 * q := by exact_mod_cast hlo
    calc
      _ ≤ (2 : ℝ) ^ (s - q : ℕ) * (2 : ℝ) ^ (7 / 8 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (colourBudget_le q) (by positivity)
      _ = (2 : ℝ) ^ ((s : ℝ) - (q : ℝ) + 7 / 8 * q) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hle, ← Real.rpow_add (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    _ ≤ ∑ q ∈ Q, (s.choose q : ℝ) * (2 : ℝ) ^ ((s : ℝ) - 7 * s / 128) := by
      apply Finset.sum_le_sum
      intro q hq
      have hf := partition_keyFiber_card (q := q) hB
      have hf' : (((partitionKeySet B).filter fun u => weight u = q).card : ℝ) ≤
          (s.choose q : ℝ) * ((2 : ℝ) ^ (s - q : ℕ) * (colourBudget q : ℝ)) := by exact_mod_cast hf
      exact hf'.trans (mul_le_mul_of_nonneg_left (hfac q hq) (Nat.cast_nonneg _))
    _ ≤ ∑ q ∈ Finset.range (s + 1), (s.choose q : ℝ) * (2 : ℝ) ^ ((s : ℝ) - 7 * s / 128) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = _ := by
      have hb : (B : ℝ) = (2 : ℝ) ^ s := by exact_mod_cast hB
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, hb, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring

theorem partition_matching_count {B s r : ℕ} (hB : B = 2 ^ s) (hr : 0 < r) :
    ((partition B r).matchings.card : ℝ) ≤
      (B : ℝ) ^ ((2 : ℝ) - 7 / 128) + (B : ℝ) ^ (2 : ℕ) / r := by
  have hBpos : 0 < B := hB ▸ pow_pos (by decide) s
  exact (partition_matchings_le_keys hBpos hr).trans
    (add_le_add_left (partitionKeySet_card_le hB) _)

end Obfuscation.Bilinear

end
