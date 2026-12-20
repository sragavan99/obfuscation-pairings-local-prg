module

public import Obfuscation.Statements.lem_pattern_forms
import Obfuscation.Defs.FE1.Instructions
import Mathlib.Algebra.BigOperators.Fin

/-!
Provenance: new-here — checks of `lem:pattern-forms`.
The fixtures pin the constant and input blocks, the six read slots, and every
share and power-of-two weight of an aggregate mask column.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling OpenPower Sharing
open scoped BigOperators

example :
    let xs : SharingInputShares 2 2 := fun u i => if u = 0 ∧ i = 1 then 1 else 0
    let left : Fin 3 → ℤ := fun i => if i = 0 then 2 else if i = 1 then 3 else 5
    List.ofFn (rootFirstList (h := 1) xs left) =
      [2, 3, 5, 0, 0, 0, 2, 3, 5, 0, 0, 0, 0, 0, 0] ∧
    rootInputPointer 2 2 0 = none ∧ rootInputPointer 2 2 2 = some (0, 1) := by
  decide

example (typ : Fin (maskTypeCount 0 0 0)) :
    let raw : Sharing.Template 0 0 0 1 1 := .inr (1, typ)
    let read := (1, maskSlot (slotPrefixFits 0 0 0 1 1) typ, none)
    let pad := (0, outputSlot 0 0 0 1 1 (.inl (.inl 0)), none)
    templateSlotList raw = [read] ∧
    List.ofFn (paddedTemplateSlot raw) = [read, pad, pad, pad, pad, pad] := by
  dsimp only
  have slots : templateSlotList (.inr (1, typ) : Sharing.Template 0 0 0 1 1) =
      [(1, maskSlot (slotPrefixFits 0 0 0 1 1) typ, none)] := by
    simp [templateSlotList, templateSlots]
  refine ⟨slots, ?_⟩
  simp [paddedTemplateSlot, firstTemplateSlot, slots, List.ofFn_succ]

/-- Both shares contribute all eight positions of this mask word. -/
example (data : Sharing.SharingPublic 0 0 0 1 1 2)
    (wire : PrefixRows 0 2 1) (coeff : PatternCoefficients 0 0 0 1 1 1 3 3)
    (cell : SharingCell 1) (scalar : ExpGarbling.Scalar 0 0) :
    let contribution := fun (u : Fin 2) (j : Fin 8) =>
      ∑ p : RootPattern 1,
        patternValue data wire cell (.inr (u, maskType scalar j)) p false *
        coeff (rootOrdinal 0 0 0 1 1 1 (.inr (u, maskType scalar j), p)) cell (0, 0)
    rootColumn data wire coeff (cell, .inr scalar) (0, 0) =
      (∑ j : Fin 8, (2 : ℤ) ^ j.val * contribution 0 j) +
      (∑ j : Fin 8, (2 : ℤ) ^ j.val * contribution 1 j) := by
  dsimp only
  exact Fin.sum_univ_two (fun u : Fin 2 => ∑ j : Fin 8, (2 : ℤ) ^ j.val *
    ∑ p : RootPattern 1, patternValue data wire cell (.inr (u, maskType scalar j)) p false *
      coeff (rootOrdinal 0 0 0 1 1 1 (.inr (u, maskType scalar j), p)) cell (0, 0))

/-- The second message bit of share zero uses block two, after the constant block. -/
example (data : Sharing.SharingPublic 0 0 0 1 1 2) (wire : PrefixRows 0 2 1)
    (coeff : PatternCoefficients 0 0 0 1 1 1 3 3) (cell : SharingCell 1)
    (emitted : Emission 0 0 0 1 1)
    (reads : templateInputRead data cell (.inl emitted) = some (0, 1)) :
    let contribution := fun p beta => patternValue data wire cell (.inl emitted) p beta *
      coeff (rootOrdinal 0 0 0 1 1 1 (.inl emitted, p)) cell (0, 0)
    rootColumn data wire coeff (cell, .inl emitted) (6, 0) =
      ∑ p : RootPattern 1, (contribution p true - contribution p false) := by
  simp only [rootColumn, reads, Option.map_some]
  rfl

/-- A single-read row gives 64 patterns per template at two shares of a two-bit input. -/
example (h : Statements.lem_pattern_forms) {q ellP W S₀ nG pBits : ℕ} (alpha : ℝ)
    (hk : 0 < 6 * 1) (hAlpha : 0 < alpha) (hAlphaOne : alpha < 1) (hnG : 0 < nG)
    (sizeGrid : (nG : ℝ) = (Routing.M q : ℝ) ^ (1 - alpha))
    (hA : (constructionSchedule hk hAlpha).Admissible)
    (ell₁ ell₂ : ℕ) (data : Sharing.SharingPublic q ellP W 1 S₀ 2)
    (wire : PrefixRows q 2 nG) (arityOne : ∀ u r, (wire u r).arity = 1) :
  let roots := rootCount q ellP W 1 S₀ 1
  let descend := DescentPlan.forSchedule (pBits := pBits) alpha hk
    (Nat.two_pow_pos q) hAlpha hA ell₁ ell₂ (rootAddress (arity := 1) wire hnG)
  (∀ template : Sharing.Template q ellP W 1 S₀, (templateSlotList template).length ≤ 6) ∧
  roots = templateCount q ellP W 1 S₀ * 64 ∧
  rootColumnCount q ellP W 1 S₀ = (emittedTemplates q ellP W 1 S₀ + AM q ellP) * Routing.M q ^ 2 ∧
  ∀ (seeds : SeedColumns q 2 (outputTypeCount q ellP W 1 S₀) nG)
    (xs : SharingInputShares 2 2) (weights : descend.Weights),
    let arrays := rootArrays (arity := 1) seeds
    let forest := descend.numericalForest weights arrays
    let left := DescentPlan.padValues (descend.numericalFirst forest 0)
    let right := DescentPlan.padValues (descend.numericalSecond arrays forest 0 true)
    let z₁ := rootFirstList xs left
    let output : OutputMatrix 2 (outputTypeCount q ellP W 1 S₀) (Routing.M q) :=
      fun u a j i => (wire u i).eval (seeds u a j)
    let coefficients := rootColumn data wire descend.paddedRootCoefficients
    (∀ (template : Sharing.Template q ellP W 1 S₀) (pattern : RootPattern 1) i j,
      let root := rootOrdinal q ellP W 1 S₀ 1 (template, pattern)
      BitArrays (arrays root) ∧
      arrayProduct (descend.addresses root) (arrays root) i j =
        if ∀ b : Fin 6,
          let slot := paddedTemplateSlot template (show Fin (6 * 1) from b).divNat
          let column := OutputMatrix.columnPermutation q (Routing.offsetCode slot.2.2) j
          seeds slot.1 slot.2.1 column (descend.addresses root b i) = pattern b
        then 1 else 0) ∧
    (∀ cell emitted, quadValue z₁ right (coefficients (cell, .inl emitted)) =
      ((templateValue data xs output cell (.inl emitted)).val : ℤ)) ∧
    (∀ cell scalar, quadValue z₁ right (coefficients (cell, .inr scalar)) =
      (maskValue (readMaskWord (slotPrefixFits q ellP W 1 S₀) output
        (Routing.gridSite cell.1 cell.2) scalar) : ℤ)) :=
  h (pBits := pBits) alpha hk hAlpha hAlphaOne hnG sizeGrid hA ell₁ ell₂ data wire arityOne

end Obfuscation.FE1

end
