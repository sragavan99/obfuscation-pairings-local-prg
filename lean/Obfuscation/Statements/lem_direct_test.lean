module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule
public import Mathlib.NumberTheory.Real.Irrational

/-!
Provenance: new-here — `lem:direct-test`, `def:schedule` and `cor:descents`.

The paper presents the public threshold as a function of k and α. The integer
comparison uses k and b with 1/α = b+1, witnessed by a natural-number inverse
of α. The rational enclosure
clause uses a closed interval and requires that its scaled image contain
no integer. The ceiling minus one applies even at an exact tie.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear

/-- `lem:direct-test` gives the integer test, both threshold methods, and the quoted value. -/
def lem_direct_test : Prop :=
  (∀ (M k a : ℕ) (α : ℝ) (hk : 0 < k) (hα : 0 < α),
    α < 1 → 1 / α = (a : ℝ) → M.isPowerOfTwo →
    let integerTest := M ^ (3 ^ (k - 1)) < (2 * k) ^ (constructionWeightTotal k * a)
    let scale := directThresholdScale k α
    let logDouble := Real.logb 2 (2 * k)
    let threshold := directThreshold k α
    (Direct M hk hα ↔ integerTest) ∧
    (integerTest ↔ Real.logb 2 M ≤ (threshold : ℝ)) ∧
    (∀ e : ℕ, 2 * k = 2 ^ e → threshold = directThresholdPowerOfTwo k a e) ∧
    (¬ (2 * k).isPowerOfTwo →
      Irrational (scale * logDouble) ∧
      ∀ lo hi : ℚ, (lo : ℝ) ≤ logDouble → logDouble ≤ (hi : ℝ) →
        (∀ z : ℤ, ¬ (scale * (lo : ℝ) ≤ z ∧ (z : ℝ) ≤ scale * (hi : ℝ))) →
        threshold = ⌈scale * (lo : ℝ)⌉ - 1 ∧ threshold = ⌈scale * (hi : ℝ)⌉ - 1)) ∧
  directThreshold 8 (1 / 3) = 35555718823260

end Obfuscation.Statements

end
