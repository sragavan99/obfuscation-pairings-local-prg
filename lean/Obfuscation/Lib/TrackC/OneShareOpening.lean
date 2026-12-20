module

public import Obfuscation.Defs.Sharing.Simulation
public import Obfuscation.Lib.TrackC.OneShareSmudging
public import CslibFrontier.Probability.StatisticalDistance.Product

/-!
Outside Lean: `CslibFrontier.Probability.StatisticalDistance.Product` (`CloseTo.piFin`),
`CslibFrontier.Probability.StatisticalDistance.CloseTo` (`CloseTo.map`), and
`Mathlib.Basic.ENNReal.Basic` arithmetic on the total distance charge.

Conditional on the garbling exponents and the retained arrays, each true
opening adds one fresh uniform mask word to its fixed exponent and outside
sum. Apply the smudging step of the proof of `lem:one-share-sim` (step 2, which
draws y afresh and outputs [ω]₂ = [y]₂/[ϱ]₂) independently to the `A_m M²`
coordinates and carry the product comparison back along the public index
equivalence.
-/

@[expose] public section

namespace Obfuscation.Sharing

open ExpGarbling OpenPower Routing
open Cslib.Probability
open scoped ENNReal

/-- The openings with real shifts after fixing the garbling exponents. -/
noncomputable def trueOpeningLaw {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (exponents : OpeningIndex q ellP → ℕ) : PMF (OpeningIndex q ellP → ℕ) :=
  let index := openingIndex q ellP
  let matrix := omittedArray u outside
  (PMF.piFin fun i =>
    (PMF.uniformOfFintype (Fin (2 ^ maskWidth ellP W))).map fun fair =>
      maskValue (ellP := ellP) (W := W) (maskWords matrix (index.symm i)) +
        exponents (index.symm i) + fair.val).map fun values i => values (index i)

/-- The joint change of all openings in the smudging step, conditional on the exponents. -/
theorem trueOpeningLaw_closeTo {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (exponents : OpeningIndex q ellP → ℕ)
    (bounded : ∀ i, exponents i < 2 ^ (2 * ellP + 4)) :
    CloseTo (trueOpeningLaw u outside exponents) (replacementOpeningLaw u outside)
      ((↑(AM q ellP * M q ^ 2) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * W ^ 4))⁻¹) := by
  let index := openingIndex q ellP
  let matrix := omittedArray u outside
  have h := CloseTo.piFin fun i =>
    maskWordShift_closeTo ellP W (exponents (index.symm i))
      (maskValue (ellP := ellP) (W := W) (maskWords matrix (index.symm i)))
      (bounded (index.symm i))
  have transported := h.map (fun values i => values (index i))
  simpa only [trueOpeningLaw, replacementOpeningLaw, index, matrix, pow_two,
    mul_comm (AM q ellP) (M q * M q)] using transported

end Obfuscation.Sharing

end
