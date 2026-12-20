module

public import Obfuscation.Statements.lem_pattern_forms
public import Obfuscation.Lib.FE1.RootDescentLaw
public import Obfuscation.Lib.FE1.RootColumnEvaluation

/-!
Outside Lean: Lean's function extensionality and finite equivalence laws (`funext_iff`,
`Equiv.symm_apply_apply`, `Equiv.apply_symm_apply`).

Proof of `lem_pattern_forms`, including the indicator, emitted bit, and mask evaluations.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1 Bilinear ExpGarbling OpenPower Sharing

theorem lem_pattern_forms : Statements.lem_pattern_forms := by
  classical
  intro q ellP W h S₀ XLen arity nG pBits α hk hα hαOne hnG hGrid hA ℓ₁ ℓ₂ data wire hWire
  let roots := rootCount q ellP W h S₀ arity
  let D : DescentPlan (6 * arity) (Routing.M q) nG roots pBits := DescentPlan.forSchedule (pBits := pBits) α hk (Nat.two_pow_pos q) hα hA ℓ₁ ℓ₂
    (rootAddress (arity := arity) wire hnG)
  refine ⟨templateSlotList_length_le, rfl, ?_, ?_⟩
  · unfold rootColumnCount
    rw [pow_two, Nat.mul_comm]
  intro seeds xs weights
  let arrays : Fin roots → Arrays (6 * arity) (Routing.M q) nG := rootArrays (arity := arity) seeds
  let forest := D.numericalForest weights arrays
  let left := DescentPlan.padValues (D.numericalFirst forest 0)
  let right := DescentPlan.padValues (D.numericalSecond arrays forest 0 true)
  let ordinal := rootOrdinal q ellP W h S₀ arity
  have hArrays (root : Fin roots) : BitArrays (arrays root) :=
    patternArrays_bit (ordinal.symm root).1 seeds (ordinal.symm root).2
  have hProduct (template : Template q ellP W h S₀) (pattern : RootPattern arity)
      (cell : SharingCell (Routing.M q)) :
      arrayProduct (D.addresses (ordinal (template, pattern))) (arrays (ordinal (template, pattern))) cell.1 cell.2 =
        if pattern = rootMatchedPattern wire hnG seeds template cell then 1 else 0 := by
    simpa only [D, DescentPlan.forSchedule, arrays, rootAddress, rootArrays, ordinal, Equiv.symm_apply_apply] using
      patternArrays_product wire hnG seeds template cell pattern
  have setup : Setup (6 * arity) (Routing.M q) nG α := ⟨hk, Nat.two_pow_pos q, hnG, hα, hαOne, hGrid.le⟩
  have hCoeff (template : Template q ellP W h S₀) (pattern : RootPattern arity)
      (cell : SharingCell (Routing.M q)) :
      quadValue left right (D.paddedRootCoefficients (ordinal (template, pattern)) cell) =
        if pattern = rootMatchedPattern wire hnG seeds template cell then 1 else 0 := by
    exact (paddedRootCoefficient_value D weights arrays _ _).trans
      ((rootCoefficients_eval D setup weights arrays hArrays _ _).trans (hProduct template pattern cell))
  refine ⟨?_, ?_, ?_⟩
  · intro template pattern i j
    refine ⟨hArrays (ordinal (template, pattern)), (hProduct template pattern (i, j)).trans ?_⟩
    have hMatch : (pattern = rootMatchedPattern wire hnG seeds template (i, j)) ↔
        ∀ b : Fin (6 * arity),
          let slot := paddedTemplateSlot template b.divNat
          let column := OutputMatrix.columnPermutation q (Routing.offsetCode slot.2.2) j
          seeds slot.1 slot.2.1 column (D.addresses (ordinal (template, pattern)) b i) = pattern b := by
      rw [funext_iff]
      simp only [D, DescentPlan.forSchedule, ordinal, rootAddress, Equiv.symm_apply_apply, rootMatchedPattern, eq_comm]
    simp only [hMatch, D, ordinal]
  · intro cell emitted
    exact emissionRootColumn_eval data wire hnG hWire seeds xs D.paddedRootCoefficients left right cell emitted
      fun pattern => hCoeff (.inl emitted) pattern cell
  · intro cell scalar
    exact aggregateRootColumn_eval data wire hnG hWire seeds xs D.paddedRootCoefficients left right cell scalar
      fun u j pattern => hCoeff (.inr (u, maskType scalar j)) pattern cell

end Obfuscation

end
