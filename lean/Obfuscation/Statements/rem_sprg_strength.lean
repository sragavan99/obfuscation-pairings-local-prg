module

public import Obfuscation.Defs.SPRG.Hypothesis
public import CslibFrontier.GameTheory.VonNeumannMorgenstern
public import CslibFrontier.Probability.PMF.Map

/-!
Provenance: new-here — `rem:sprg-strength`.

For every capped test let Δ(I) be its conditional signed acceptance difference.
A per-mask bound controls the average of Δ over the remaining randomness conditional on
each admissible mask. Integrating its absolute value over admissible masks bounds the
signed integral on the good event, which is weighted security with the event's indicator.
The absolute integral can also be taken over the full index if that stronger hypothesis
is given. A per-mask premise averages over the graph before taking the absolute
value, so it does not give an absolute integral over full graph–mask pairs.
The per-mask implication uses the mask marginal.

For a Good/Bad mixture with mass μ and a projection to the actual index, the weight is
μ times the projected Good mass divided by the projected sampler mass, or zero at a
zero-mass index. Its mean is μ. Against every index function the weighted sampler
integral equals μ times its integral against the projected Good law. This is
the finite-space formula in `eq:projected-weight` and gives the unnormalized
reading of [RVV24] Definitions 5 and 7.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib.Probability.PMF (expect)

def maskIntegral {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (mask : α → β) (a : β) (f : α → ℝ) : ℝ :=
  expect P (fun I => if mask I = a then f I else 0)

def eventWeight {β : Type*} (good : Finset β) [DecidableEq β] (a : β) :
    unitInterval :=
  if a ∈ good then 1 else 0

end Obfuscation.SPRG

namespace Obfuscation.Statements

open Obfuscation.SPRG
open Cslib.Probability.PMF (expect)
open Cslib.GameTheory.VonNeumannMorgenstern (mix)
open scoped NNReal

/-- `rem:sprg-strength` gives the strength implications and the mixture-to-weight projection. -/
def rem_sprg_strength : Prop :=
  (∀ {m out : ℕ} (B : AtLength m out) (theta : unitInterval) (t : ℕ) (eps : ℝ≥0)
      {Mask : Type} [Fintype Mask] [DecidableEq Mask]
      (mask : def_bits B.indexWidth → Mask) (good : Finset Mask),
    let g := fun I => eventWeight good (mask I)
    (theta : ℝ) ≤ B.weightMean g →
    ((∀ D, def_test t D → ∀ a ∈ good,
        |maskIntegral B.indexLaw mask a (B.conditionalGap D)| ≤
          ((B.indexLaw.map mask) a).toReal * (eps : ℝ)) →
      ∀ D, def_test t D →
        ∑ a ∈ good, |maskIntegral B.indexLaw mask a (B.conditionalGap D)| ≤ (eps : ℝ)) ∧
    ((∀ D, def_test t D →
        ∑ a ∈ good, |maskIntegral B.indexLaw mask a (B.conditionalGap D)| ≤ (eps : ℝ)) →
      ∀ D, def_test t D →
        |∑ a ∈ good, maskIntegral B.indexLaw mask a (B.conditionalGap D)| ≤ (eps : ℝ)) ∧
    ((∀ D, def_test t D →
        |∑ a ∈ good, maskIntegral B.indexLaw mask a (B.conditionalGap D)| ≤ (eps : ℝ)) →
      B.Secure theta t eps)) ∧
  (∀ {α β : Type} [Fintype α] [Fintype β]
      (P G Bad : PMF α) (mu : unitInterval) (project : α → β),
    P = mix mu G Bad →
    ∃ g : β → unitInterval,
      (∀ j, (g j : ℝ) =
        if (P.map project) j = 0 then 0
        else (mu : ℝ) * ((G.map project) j).toReal / ((P.map project) j).toReal) ∧
      expect (P.map project) (fun j => (g j : ℝ)) = (mu : ℝ) ∧
      ∀ f : β → ℝ,
        expect (P.map project) (fun j => (g j : ℝ) * f j) =
          (mu : ℝ) * expect G (fun i => f (project i)))

end Obfuscation.Statements

end
