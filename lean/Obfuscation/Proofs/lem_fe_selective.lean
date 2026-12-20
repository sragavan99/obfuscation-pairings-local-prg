module

public import Obfuscation.Lib.FE1.SecurityCounts
public import Obfuscation.Statements.lem_fe_selective
import Obfuscation.Lib.FE1.NativePairingAssembly
import Obfuscation.Lib.FE1.OrderSelectorNativeReductions
import Obfuscation.Lib.FE1.OrderQuadNativeReductions
import Obfuscation.Lib.FE1.SelectiveViewWidth
import Obfuscation.Lib.FE1.TerminalCompilerReserve
import Obfuscation.Lib.FE1.TerminalLiveRootReserve
import Obfuscation.Lib.FE1.TerminalLiveSelectorReserve
import Obfuscation.Lib.FE1.OrderFormWidthBound

/-!
Outside Lean: Mathlib.Algebra.Order.Monoid.Unbundled.Basic (`mul_le_mul_left`, `add_le_add`)
and Mathlib.Data.NNReal.Defs (natural casts into ℝ≥0).
Checks `lem:fe-selective` with one polynomial reserve for the SPRG and
bilateral reductions, explicit bounded field draws, and the fair-bit
one-share simulator.
-/

@[expose] public section

namespace Obfuscation

open FE1
open scoped NNReal

private theorem foldl_max_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    ∀ a b : ℕ, a ≤ b → (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l with
  | nil =>
    intro a b hab
    exact hab
  | cons x xs ih =>
    intro a b hab
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ _ (max_le_max hab (h x))

private theorem sharp_le_common (counts : SecurityCounts) (W : ℕ) (theta : unitInterval)
    (epsS epsP : ℝ≥0) : counts.sharpError W theta epsS epsP ≤ counts.commonError W theta epsS epsP := by
  have hS : counts.maxPRGComparisons ≤ counts.maxCombinedComparisons :=
    foldl_max_map_le _ _ _ (fun a => Nat.le_add_right _ _) 0 0 le_rfl
  have hP : counts.maxPairingComparisons ≤ counts.maxCombinedComparisons :=
    foldl_max_map_le _ _ _ (fun a => Nat.le_add_left _ _) 0 0 le_rfl
  unfold SecurityCounts.sharpError SecurityCounts.commonError SecurityCounts.twoSidedComparisons
  have h₁ : ((2 * counts.maxPRGComparisons : ℕ) : ℝ≥0) ≤
      ((2 * counts.maxCombinedComparisons : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hS
  have h₂ : ((2 * counts.maxPairingComparisons : ℕ) : ℝ≥0) ≤
      ((2 * counts.maxCombinedComparisons : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hP
  have hComputational : ((2 * counts.maxPRGComparisons : ℕ) : ℝ≥0) * epsS +
      ((2 * counts.maxPairingComparisons : ℕ) : ℝ≥0) * epsP ≤
      ((2 * counts.maxCombinedComparisons : ℕ) : ℝ≥0) * (epsS + epsP) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_left h₁ epsS) (mul_le_mul_left h₂ epsP)
  exact add_le_add hComputational le_rfl

theorem lem_fe_selective : Statements.lem_fe_selective := by
  intro C valid
  obtain ⟨width, hWidth⟩ := exists_nativeViewWidth C valid
  obtain ⟨formWidth, hFormWidth⟩ := exists_orderFormWidth_poly C valid
  obtain ⟨dims, hDimsAll⟩ := exists_suffixGateDimensions C valid (orderFormWidth C) formWidth hFormWidth
  obtain ⟨shared, hShared⟩ := exists_terminalSharedMajorant C valid
  obtain ⟨root, hRoot⟩ := exists_terminalRootReserve C valid dims hDimsAll
  obtain ⟨form, hForms⟩ := exists_terminalLiveSelectorReserve C valid dims shared hShared
  obtain ⟨suffix, hSuffix⟩ := exists_terminalLiveSuffixReserve C valid dims shared form hShared
  have hDims I shape {o} (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk)
      (p : TerminalLiveData C I) :=
    hDimsAll I shape (seed.terminalPlanOn coin p) rfl (seed.terminalLiveInstructionsCorrect coin valid shape p)
  have transitions := exists_nativeWiredTerminalCompiler_of_local C valid width dims root suffix hDims (by
    intro I shape Y b o f x seed hLayout hSharing coin hCoin
    let bounds (p : TerminalLiveData C I) : TerminalSuffixFits (seed.terminalPlanOn coin p) b b b :=
      fun t => ⟨(hDims I shape seed coin p).first t, (hDims I shape seed coin p).second t,
        (hDims I shape seed coin p).columns t⟩
    exact ⟨hRoot I shape seed coin x, hSuffix I shape seed coin bounds (hForms I shape seed coin bounds)⟩)
  obtain ⟨computeReserve, hCompute⟩ := transitions
  obtain ⟨terminalReserve, hTerminal⟩ := exists_nativeTerminalReductions_of_compiler C valid width computeReserve hCompute
  obtain ⟨pairingReserve, hPairing⟩ := exists_nativePairingReductions C valid width
    (exists_nativeQuadraticReductions C valid width) (exists_nativeSelectorReductions C valid width)
    (exists_nativeGarblingReductions C valid width)
  obtain ⟨reserve, hGuarantee⟩ := exists_nativeSelectiveGuarantee C valid width terminalReserve pairingReserve
    hWidth hTerminal hPairing
  exact ⟨width, reserve, hWidth, hGuarantee⟩

theorem cor_fe_selective_common : Statements.cor_fe_selective_common := by
  intro C valid viewWidth reserve h I hI
  obtain ⟨hReserve, hSecure⟩ := h I hI
  refine ⟨hReserve, ?_⟩
  intro t theta epsS epsP hθ hS hP hprg hpair o f x₀ x₁ hf D hD
  exact (hSecure t theta epsS epsP hθ hS hP hprg hpair f x₀ x₁ hf D hD).trans
    (sharp_le_common _ _ _ _ _)

end Obfuscation

end
