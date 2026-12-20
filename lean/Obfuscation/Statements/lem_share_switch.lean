module

public import Obfuscation.Defs.FE1.ShareSwitch

/-!
Provenance: new-here — `lem:share-switch`.

For the two terminal evaluators use the same index weight, fixed before
the conditioned tests. The bound has two switching errors of h_s P₀ M ε_S
and one common discarded mass. The remaining signed sum uses the terminal
laws for the tape collections r_β with one whole share switched, weighted
by the first-good densities.
The paper uses h_s in the switching error and states a concrete cap t′ and
gap ε_S. The input layout and seed-tape fit are explicit. Independent coins
for the terminal evaluators have arbitrary PMF laws, allowing exact uniform
field draws.

The preparation premise specifies a Boolean circuit on the full challenge
and the index, with the matrix columns as outputs. The cost of these output
ports covers the composition's constant gates. The coefficient of
|I| + (P₀M)M is one, and the cap is the sum of the terminal and preparation
size bounds, including the full challenge width.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1
open scoped BigOperators NNReal

/-- `lem:share-switch` states the weighted two-sided switch with one residual mass. -/
def lem_share_switch : Prop :=
  ∀ {native outputWidth shares types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape)
    (A₀ A₁ : ShareTerminal block.indexWidth shares types grid)
    (terminalSize seedSize t' : ℕ) (theta : unitInterval) (epsS : ℝ≥0)
    (g : def_bits block.indexWidth → unitInterval),
    0 < shares → 0 < types * grid → 0 < (theta : ℝ) →
    (theta : ℝ) ≤ block.weightMean g → block.WeightControls g t' epsS →
    A₀.HasSize terminalSize → A₁.HasSize terminalSize →
    SharePreparationFits (types := types) block fits tapeFits seedSize 1 →
    terminalSize +
      sharePreparationSize seedSize 1 block.indexWidth types grid outputWidth ≤ t' →
    let real := shareRealLaw (shares := shares) (types := types) block fits tapeFits
    let switched := fun share : Fin shares =>
      shareSwitchedLaw (types := types) block fits tapeFits share
    |shareAcceptance A₀ real (fun _ => 1) - shareAcceptance A₁ real (fun _ => 1)| ≤
      (2 * shares * types * grid : ℕ) * (epsS : ℝ) + (1 - (theta : ℝ)) ^ shares +
        |∑ share, (shareAcceptance A₀ (switched share) (firstGoodDensity g share) -
          shareAcceptance A₁ (switched share) (firstGoodDensity g share))|

end Obfuscation.Statements

end
