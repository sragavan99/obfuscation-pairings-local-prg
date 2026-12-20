module

public import Obfuscation.Lib.SPRG.ProjectedWeight
public import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Data.Fintype.Fin

/-!
Outside Lean: `CslibFrontier.Probability.PMF.UniformEval`
(`sum_uniformOfFintype_toReal_mul_eq_div`), `CslibFrontier.Probability.PMF.Variance`
(`expect`), `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype`),
`Mathlib.Data.Fintype.Fin` (`Fin.card_filter_val_lt`), and
`Mathlib.Data.Nat.Find` (`Nat.find_spec`, `Nat.find_min'`).

A uniform u-bit threshold integer enables exactly the first
V hits, where V is the first threshold strictly greater than the integer.
The count is supported on 0 through A. Its cumulative probability at j is
the integer threshold divided by 2^u.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib.Probability.PMF (expect sum_uniformOfFintype_toReal_mul_eq_div uniformOfFintype)

private theorem exists_crossing {A bound : ℕ} (threshold : ℕ → ℕ)
    (top : bound ≤ threshold A) (U : Fin bound) : ∃ j, U.val < threshold j :=
  ⟨A, U.isLt.trans_le top⟩

/-- The first threshold crossing is the number of enabled hits. -/
def enabledHitCount {A bound : ℕ} (threshold : ℕ → ℕ) (top : bound ≤ threshold A)
    (U : Fin bound) : Fin (A + 1) :=
  let crosses : ∃ j, U.val < threshold j := ⟨A, U.isLt.trans_le top⟩
  ⟨Nat.find crosses, Nat.lt_succ_of_le (Nat.find_min' crosses (U.isLt.trans_le top))⟩

/-- Reaching a threshold is equivalent to the hit count lying at or below its index. -/
theorem enabledHitCount_le_iff {A bound : ℕ} (threshold : ℕ → ℕ) (top : bound ≤ threshold A)
    (mono : Monotone threshold) (U : Fin bound) (j : ℕ) :
    (enabledHitCount threshold top U).val ≤ j ↔ U.val < threshold j := by
  change Nat.find (exists_crossing threshold top U) ≤ j ↔ _
  exact ⟨fun h => (Nat.find_spec (exists_crossing threshold top U)).trans_le (mono h),
    Nat.find_min' (exists_crossing threshold top U)⟩

/-- A hit at zero-based position h is enabled exactly when h is below the chosen count. -/
theorem lt_enabledHitCount_iff {A bound : ℕ} (threshold : ℕ → ℕ) (top : bound ≤ threshold A)
    (mono : Monotone threshold) (U : Fin bound) (h : ℕ) :
    h < (enabledHitCount threshold top U).val ↔ threshold h ≤ U.val := by
  simpa only [not_le, not_lt] using not_congr (enabledHitCount_le_iff threshold top mono U h)

/-- The threshold law obtained from a uniformly drawn u-bit integer. -/
def thresholdCountLaw {A u : ℕ} (threshold : ℕ → ℕ) (top : 2 ^ u ≤ threshold A) : PMF (Fin (A + 1)) :=
  (uniformOfFintype (Fin (2 ^ u))).map (enabledHitCount threshold top)

theorem thresholdCountLaw_cdf {A u : ℕ} (threshold : ℕ → ℕ) (top : 2 ^ u ≤ threshold A)
    (mono : Monotone threshold) (j : ℕ) (hBound : threshold j ≤ 2 ^ u) :
    (∑ a : Fin (A + 1), if a.val ≤ j then (thresholdCountLaw threshold top a).toReal else 0) =
      (threshold j : ℝ) / ((2 ^ u : ℕ) : ℝ) := by
  classical
  calc
    _ = expect (thresholdCountLaw threshold top) (fun a => if a.val ≤ j then 1 else 0) := by
      simp only [expect, mul_ite, mul_one, mul_zero]
    _ = expect (uniformOfFintype (Fin (2 ^ u))) (fun U => if U.val < threshold j then 1 else 0) := by
      unfold thresholdCountLaw
      rw [expect_pushforward]
      simp only [enabledHitCount_le_iff threshold top mono]
    _ = _ := by
      rw [expect, sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt, Nat.min_eq_right hBound]

end Obfuscation.SPRG

end
