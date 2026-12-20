module

public import Obfuscation.Defs.FE1.Descents

/-!
Provenance: new-here — `lem:pattern-forms`.

The construction has six assigned read slots per template and a separate
tuple of row-address maps for each template. All patterns of one template
use the same tuple. Depth zero keys exactly
the emitted bits and the aggregate smudging words, using one constant
block and the input-share blocks. Zero padding on either base list does
not affect the integer column identities.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1 Bilinear ExpGarbling OpenPower Sharing

/-- `lem:pattern-forms` states the per-template address and root-column identities. -/
def lem_pattern_forms : Prop :=
  ∀ {q ellP W h S₀ XLen arity nG pBits : ℕ} (alpha : ℝ)
    (hk : 0 < 6 * arity) (hAlpha : 0 < alpha) (_hAlphaOne : alpha < 1) (hnG : 0 < nG)
    (_sizeGrid : (nG : ℝ) = (Routing.M q : ℝ) ^ (1 - alpha))
    (hA : (constructionSchedule hk hAlpha).Admissible)
    (ell₁ ell₂ : ℕ) (data : Sharing.SharingPublic q ellP W h S₀ XLen)
    (wire : PrefixRows q (h + 1) nG), (∀ u r, (wire u r).arity = arity) →
    let roots := rootCount q ellP W h S₀ arity
    let descend := DescentPlan.forSchedule (pBits := pBits) alpha hk
      (Nat.two_pow_pos q) hAlpha hA ell₁ ell₂ (rootAddress (arity := arity) wire hnG)
    (∀ template : Sharing.Template q ellP W h S₀, (templateSlotList template).length ≤ 6) ∧
    roots = templateCount q ellP W h S₀ * 2 ^ (6 * arity) ∧
    rootColumnCount q ellP W h S₀ = (emittedTemplates q ellP W h S₀ + AM q ellP) * Routing.M q ^ 2 ∧
    ∀ (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
      (xs : SharingInputShares XLen (h + 1)) (weights : descend.Weights),
      let arrays := rootArrays (arity := arity) seeds
      let forest := descend.numericalForest weights arrays
      let left := DescentPlan.padValues (descend.numericalFirst forest 0)
      let right := DescentPlan.padValues (descend.numericalSecond arrays forest 0 true)
      let z₁ := rootFirstList xs left
      let output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q) :=
        fun u a j i => (wire u i).eval (seeds u a j)
      let coefficients := rootColumn data wire descend.paddedRootCoefficients
      (∀ (template : Sharing.Template q ellP W h S₀) (pattern : RootPattern arity) i j,
        let root := rootOrdinal q ellP W h S₀ arity (template, pattern)
        BitArrays (arrays root) ∧
        arrayProduct (descend.addresses root) (arrays root) i j =
          if ∀ b : Fin (6 * arity),
            let slot := paddedTemplateSlot template b.divNat
            let column := OutputMatrix.columnPermutation q (Routing.offsetCode slot.2.2) j
            seeds slot.1 slot.2.1 column (descend.addresses root b i) = pattern b
          then 1 else 0) ∧
      (∀ cell emitted, quadValue z₁ right (coefficients (cell, .inl emitted)) =
        ((templateValue data xs output cell (.inl emitted)).val : ℤ)) ∧
      (∀ cell scalar, quadValue z₁ right (coefficients (cell, .inr scalar)) =
        (maskValue (readMaskWord (slotPrefixFits q ellP W h S₀) output
          (Routing.gridSite cell.1 cell.2) scalar) : ℤ))

end Obfuscation.Statements

end
