module

public import Obfuscation.Statements.def_schedule
public import Obfuscation.Lib.Bilinear.ConstructionWeights
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib.Tactic.Ring (`ring`).

Proof of `def_schedule`.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

theorem def_schedule : Statements.def_schedule := by
  refine ⟨?_, ?_⟩
  · intro k M α hk hα _
    exact ⟨constructionWeight_last hk, constructionWeight_step, (constructionWeight_sum k).symm,
      rfl, fun _ => rfl, fun _ => rfl, Iff.rfl⟩
  · intro G hk α hα
    change α / (constructionWeightTotal (Theorem.depthCount G) : ℝ) = 4 * Theorem.succinctnessSaving G
    simp only [Theorem.succinctnessSaving, Theorem.feGamma, Theorem.feAlpha, constructionWeightTotal, α]
    ring

end Obfuscation

end
