module

public import Obfuscation.Lib.FE1.SelectiveNativeCharges
import Mathlib.Tactic.Ring

/-!
Outside Lean: Lean's `List.foldl` and `List.map` equations, Mathlib's
finite arithmetic and natural number casts into `ℝ≥0`.

Checks the comparison maxima and the final statistical arithmetic of
lem:fe-selective. Two native endpoints and two endpoints per comparison
give the factor `2 + 2 * K`; repairs and opening changes add `4 * F`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Theorem
open scoped NNReal

variable {C : Configuration} {I : Instance}

private theorem foldl_max_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    ∀ a b : ℕ, a ≤ b → (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l with
  | nil => exact fun _ _ hab => hab
  | cons x xs ih =>
    intro a b hab
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ _ (max_le_max hab (h x))

theorem SecurityCounts.twoPairingComparisons_le_twoSidedComparisons (counts : SecurityCounts) :
    2 * counts.maxPairingComparisons ≤ counts.twoSidedComparisons :=
  Nat.mul_le_mul_left _ (foldl_max_map_le _ _ _ (fun _ => Nat.le_add_left _ _) 0 0 le_rfl)

private theorem foldl_max_le_of_mem (l : List ℕ) (cap : ℕ) (h : ∀ a ∈ l, a ≤ cap) (seed : ℕ)
    (hseed : seed ≤ cap) : l.foldl max seed ≤ cap := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a as ih =>
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ (max_le hseed (h _ List.mem_cons_self))

theorem PublicPlan.prgComparisons_eq_max (P : PublicPlan C I) (hasRoot : 0 < C.levels)
    (hchoice : P.toFECounts ∈ (C.securityCounts I hasRoot).choices) :
    (C.securityCounts I hasRoot).prgComparisons P.toFECounts = (C.securityCounts I hasRoot).maxPRGComparisons := by
  let counts := C.securityCounts I hasRoot
  apply le_antisymm (counts.prgComparisons_le_max P.toFECounts hchoice)
  apply foldl_max_le_of_mem
  · intro a ha
    obtain ⟨choice, hchoice, rfl⟩ := List.mem_map.mp ha
    change choice ∈ (C.publicPlans I hasRoot).map PublicPlan.toFECounts at hchoice
    obtain ⟨other, _, rfl⟩ := List.mem_map.mp hchoice
    exact le_rfl
  · exact Nat.zero_le _

theorem PublicPlan.prgComparisons_eq (P : PublicPlan C I) (hasRoot : 0 < C.levels) :
    (C.securityCounts I hasRoot).prgComparisons P.toFECounts = C.shares I * C.matrixTypes I * C.matrixSide I := by
  unfold SecurityCounts.prgComparisons Configuration.securityCounts Instance.securityCounts
  change I.shareCount C.generator C.compression C.constants * C.matrixTypes I *
    I.matrixWidth C.generator C.compression C.constants = _
  simp only [Configuration.shares, Configuration.matrixSide, Configuration.sharingIndex, Configuration.gridLog,
    I.sharingIndex_succ, I.routingWidth_eq]

theorem PublicPlan.twoPairingAndPRGComparisons_le (P : PublicPlan C I) (hasRoot : 0 < C.levels)
    (hchoice : P.toFECounts ∈ (C.securityCounts I hasRoot).choices) :
    2 * (C.securityCounts I hasRoot).maxPairingComparisons +
      2 * (C.shares I * C.matrixTypes I * C.matrixSide I) ≤
      (C.securityCounts I hasRoot).twoSidedComparisons := by
  let counts := C.securityCounts I hasRoot
  let prg := C.shares I * C.matrixTypes I * C.matrixSide I
  have hprg : prg ≤ counts.maxCombinedComparisons := by
    have h := counts.combinedComparisons_le_max P.toFECounts hchoice
    rw [P.prgComparisons_eq hasRoot] at h
    exact (Nat.le_add_right _ _).trans h
  have hpair : counts.maxPairingComparisons ≤ counts.maxCombinedComparisons - prg := by
    unfold SecurityCounts.maxPairingComparisons
    apply foldl_max_le_of_mem
    · intro a ha
      obtain ⟨choice, hchoice, rfl⟩ := List.mem_map.mp ha
      have h := counts.combinedComparisons_le_max choice hchoice
      change choice ∈ (C.publicPlans I hasRoot).map PublicPlan.toFECounts at hchoice
      obtain ⟨other, _, rfl⟩ := List.mem_map.mp hchoice
      rw [other.prgComparisons_eq hasRoot] at h
      exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm, prg] using h)
    · exact Nat.zero_le _
  change 2 * counts.maxPairingComparisons + 2 * prg ≤ 2 * counts.maxCombinedComparisons
  omega

theorem PublicPlan.garblingOpeningWords_le_fieldOperationBound (P : PublicPlan C I) (hasRoot : 0 < C.levels)
    (hchoice : P.toFECounts ∈ (C.securityCounts I hasRoot).choices) :
    2 * wB (C.scalarTapeWidth I) + 2 * (Routing.D (C.gridLog I) * C.matrixSide I ^ 2) +
      AM (C.gridLog I) (C.scalarTapeWidth I) * C.matrixSide I ^ 2 ≤
      (C.securityCounts I hasRoot).fieldOperationBound := by
  let counts := C.securityCounts I hasRoot
  let B := wB (C.scalarTapeWidth I)
  let A := AM (C.gridLog I) (C.scalarTapeWidth I)
  let T := Routing.D (C.gridLog I)
  let M := C.matrixSide I ^ 2
  have hM : 1 ≤ M := by
    exact Nat.pow_pos (Nat.two_pow_pos _)
  have first : 2 * B ≤ 2 * B * M := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * B) hM
  calc
    _ ≤ 2 * B * M + 2 * (T * M) + A * M := Nat.add_le_add_right (Nat.add_le_add_right first _) _
    _ = (2 * B + 2 * T + A) * M := by ring
    _ ≤ (2 * (1 + B + A + T)) * M := Nat.mul_le_mul_right M (by omega)
    _ = 2 * ((1 + B + A + T) * M) := by ring
    _ ≤ 2 * counts.fieldOperations P.toFECounts := by
      apply Nat.mul_le_mul_left
      have widthEq : counts.matrixWidth = C.matrixSide I := (I.routingWidth_eq _ _ _).symm
      unfold SecurityCounts.fieldOperations
      rw [widthEq]
      exact Nat.le_add_left _ _
    _ ≤ _ := counts.scaledFieldOperations_le_fieldOperationBound P.toFECounts hchoice (by decide)

/-- The explicit total for bounded draws, repairs, raw and interval changes, and rank events. -/
theorem SecurityCounts.statisticalCharges_le (counts : SecurityCounts) :
    (2 + 2 * counts.twoSidedComparisons) * counts.fieldOperationBound +
      2 * counts.fieldOperationBound + 2 * counts.fieldOperationBound + 2 * counts.twoSidedComparisons ≤
      counts.fieldCharge := by
  let K := counts.twoSidedComparisons
  let F := counts.fieldOperationBound
  change (2 + 2 * K) * F + 2 * F + 2 * F + 2 * K ≤ 32 * (1 + K) * (1 + F)
  have left : (2 + 2 * K) * F + 2 * F + 2 * F + 2 * K = 6 * F + 2 * (K * F) + 2 * K := by ring
  have right : 32 * (1 + K) * (1 + F) = 32 + 32 * F + 32 * K + 32 * (K * F) := by ring
  rw [left, right]
  omega

/-- The computational terms retain the separate maxima while all draw and rank charges fit `fieldCharge`. -/
theorem SecurityCounts.comparisonAndStatisticalCharges_le (counts : SecurityCounts)
    (W : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0) :
    let δ := SecurityCounts.fieldErrorUnit W
    let F := (counts.fieldOperationBound : ℝ≥0)
    (2 * counts.maxPRGComparisons : ℕ) * epsS +
      (2 * counts.maxPairingComparisons : ℕ) * (epsP + 2 * F * δ + δ) +
      MainConstruction.badMass theta counts.shares + 6 * F * δ ≤ counts.sharpError W theta epsS epsP := by
  intro δ F
  let K := (counts.twoSidedComparisons : ℝ≥0)
  let P := ((2 * counts.maxPairingComparisons : ℕ) : ℝ≥0)
  have P_le : P ≤ K := by
    dsimp only [P, K]
    exact_mod_cast counts.twoPairingComparisons_le_twoSidedComparisons
  have h := counts.statisticalCharges_le
  have charge : (2 + 2 * K) * F + 2 * F + 2 * F + 2 * K ≤ (counts.fieldCharge : ℝ≥0) := by
    dsimp only [K, F]
    exact_mod_cast h
  have stat : P * (2 * F * δ + δ) + 6 * F * δ ≤ (counts.fieldCharge : ℝ≥0) * δ := calc
    _ ≤ K * (2 * F * δ + δ) + 6 * F * δ := by gcongr
    _ ≤ ((2 + 2 * K) * F + 2 * F + 2 * F + 2 * K) * δ := by
      calc
        _ = ((2 + 2 * K) * F + 2 * F + 2 * F + K) * δ := by ring
        _ ≤ _ := by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right charge zero_le
  unfold SecurityCounts.sharpError SecurityCounts.statisticalError
  calc
    _ = (2 * counts.maxPRGComparisons : ℕ) * epsS + P * epsP +
      MainConstruction.badMass theta counts.shares + (P * (2 * F * δ + δ) + 6 * F * δ) := by
      change _ + P * _ + _ + _ = _
      ring
    _ ≤ (2 * counts.maxPRGComparisons : ℕ) * epsS + P * epsP +
      MainConstruction.badMass theta counts.shares + (counts.fieldCharge : ℝ≥0) * δ := add_le_add le_rfl stat
    _ = _ := by unfold P δ; ac_rfl

/-- Replacing a terminal by its bounded sampler costs four endpoint changes across the share switch. -/
theorem SecurityCounts.comparisonAndStatisticalCharges_withShareDraws_le (counts : SecurityCounts)
    (W : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0)
    (comparisonCount : 2 * counts.maxPairingComparisons + 2 ≤ counts.twoSidedComparisons) :
    let δ := SecurityCounts.fieldErrorUnit W
    let F := (counts.fieldOperationBound : ℝ≥0)
    (2 * counts.maxPRGComparisons : ℕ) * epsS +
      (2 * counts.maxPairingComparisons : ℕ) * (epsP + 2 * F * δ + δ) +
      MainConstruction.badMass theta counts.shares + 10 * F * δ ≤ counts.sharpError W theta epsS epsP := by
  intro δ F
  let K := (counts.twoSidedComparisons : ℝ≥0)
  let P := ((2 * counts.maxPairingComparisons : ℕ) : ℝ≥0)
  have P_le : P + 2 ≤ K := by
    dsimp only [P, K]
    exact_mod_cast comparisonCount
  have h := counts.statisticalCharges_le
  have charge : (2 + 2 * K) * F + 2 * F + 2 * F + 2 * K ≤ (counts.fieldCharge : ℝ≥0) := by
    dsimp only [K, F]
    exact_mod_cast h
  have stat : P * (2 * F * δ + δ) + 10 * F * δ ≤ (counts.fieldCharge : ℝ≥0) * δ := calc
    _ = (P + 2) * (2 * F * δ) + P * δ + 6 * F * δ := by ring
    _ ≤ K * (2 * F * δ) + K * δ + 6 * F * δ := by
      have hP : P ≤ K := (le_add_right le_rfl).trans P_le
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right P_le zero_le)
        (mul_le_mul_of_nonneg_right hP zero_le)) le_rfl
    _ = ((2 + 2 * K) * F + 2 * F + 2 * F + K) * δ := by ring
    _ ≤ ((2 + 2 * K) * F + 2 * F + 2 * F + 2 * K) * δ := by
      gcongr
      exact le_mul_of_one_le_left zero_le (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right charge zero_le
  unfold SecurityCounts.sharpError SecurityCounts.statisticalError
  calc
    _ = (2 * counts.maxPRGComparisons : ℕ) * epsS + P * epsP +
      MainConstruction.badMass theta counts.shares + (P * (2 * F * δ + δ) + 10 * F * δ) := by
      change _ + P * _ + _ + _ = _
      ring
    _ ≤ (2 * counts.maxPRGComparisons : ℕ) * epsS + P * epsP +
      MainConstruction.badMass theta counts.shares + (counts.fieldCharge : ℝ≥0) * δ := add_le_add le_rfl stat
    _ = _ := by unfold P δ; ac_rfl

end Obfuscation.FE1

end
