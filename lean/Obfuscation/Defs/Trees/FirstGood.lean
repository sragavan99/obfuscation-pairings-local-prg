module

public import Obfuscation.Defs.SPRG.Hypothesis
public import CslibFrontier.Probability.Product

/-!
Provenance: new-here — `lem:first-good`.

The first-good density at coordinate v is g_v times the product of 1−g_u over all
earlier coordinates. The remaining density is the product over all coordinates.
The geometric sum starts with the zeroth power. Lean indexes coordinates from zero
and uses finite PMFs for the independent laws and real-valued expectations.
-/

@[expose] public noncomputable section

namespace Obfuscation.Trees

open Cslib.Probability.PMF (expect)

def firstGoodWeight {h : ℕ} (g : Fin h → unitInterval) (v : Fin h) : ℝ :=
  (g v : ℝ) * ∏ u ∈ (Finset.univ.filter (fun u : Fin h => u < v)), (1 - (g u : ℝ))

def noGoodWeight {h : ℕ} (g : Fin h → unitInterval) : ℝ :=
  ∏ u : Fin h, (1 - (g u : ℝ))

def geometricWeight (h : ℕ) (theta : unitInterval) : ℝ :=
  ∑ v : Fin h, (1 - (theta : ℝ)) ^ v.val

/-- The expectation over a single coordinate after fixing the other coordinates and advice. -/
def coordinateGap {h : ℕ} {X : Fin h → Type} [∀ v, Fintype (X v)] {Z : Type}
    (laws : (v : Fin h) → PMF (X v)) (g : (v : Fin h) → X v → unitInterval)
    (gap : ((v : Fin h) → X v) → Z → ℝ) (v : Fin h)
    (indices : (u : Fin h) → X u) (advice : Z) : ℝ :=
  expect (laws v) (fun i => (g v i : ℝ) * gap (Function.update indices v i) advice)

/-- Independent averaging of a signed gap, with a weight on the advice law. -/
def weightedAdviceGap {X Z : Type} [Fintype X] [Fintype Z]
    (law : PMF X) (adviceLaw : PMF Z) (weight : Z → unitInterval)
    (gap : X → Z → ℝ) : ℝ :=
  expect adviceLaw (fun advice => (weight advice : ℝ) * expect law (fun i => gap i advice))

end Obfuscation.Trees

end
