module

public import Obfuscation.Statements.lem_exp_garbling_hybrid
import Obfuscation.Lib.FE1.GarblingComparison
import Obfuscation.Lib.FE1.GarblingNextLaw
import Obfuscation.Lib.FE1.GarblingTerminal
import Obfuscation.Lib.Routing.Shape

/-!
Outside Lean: Mathlib's `Finset.sum_le_sum`, `Finset.sum_const`,
`Fintype.card_fin`, and the natural-cast and distributivity laws for real numbers.

Checks lem:exp-garbling-hybrid by advancing the prefix, comparing the
challenge laws under a common kernel, and summing the bounded-draw costs.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1 ExpGarbling Routing
open scoped BigOperators

theorem lem_exp_garbling_hybrid : Statements.lem_exp_garbling_hybrid := by
  intro F P B c C I jP o valid instanceValid hj
  dsimp only
  intro layout x
  let q := I.gridLog B c C
  let κ := I.groupParameter B c C P jP
  let ellP := I.drawBits B c C P jP
  let δ : ℝ := 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4)
  have orderCount : (orderedPositions q).length = D q * I.matrixWidth B c C ^ 2 := by
    rw [orderedPositions_length, ← I.routingWidth_eq B c C]
    rw [siteCount_eq, pow_two]
  refine ⟨orderCount, garblingChallengeLaw_next F κ ellP layout x,
    garblingPrefixLaw_terminal F κ ellP layout x, garblingChallenge_widthComparison_encode layout x, ?_⟩
  intro m readout
  have matrix := garbling_matrixChange_le P B c C I jP valid instanceValid hj layout x readout
  have word := fun step => garbling_wordChange_le P B c C I jP valid instanceValid hj layout x step readout
  refine ⟨matrix, word, ?_, fun _ _ step => garblingChallenge_widthComparison layout x step readout⟩
  calc
    _ ≤ (2 * wB ellP : ℕ) * δ + ∑ _ : Fin (orderedPositions q).length, 2 * δ :=
      add_le_add matrix (Finset.sum_le_sum fun step _ => word step)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, orderCount]
      push_cast
      ring

end Obfuscation

end
