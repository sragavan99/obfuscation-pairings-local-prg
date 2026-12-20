module

public import Obfuscation.Statements.lem_share_switch

/-!
Provenance: new-here — checks of `lem:share-switch`.
The checks exercise the prefix order and the full input-port charge.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped BigOperators NNReal

/-- Even when earlier values and later tapes are supplied, this slot reads the challenge. -/
example {native outputWidth types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) (typ : Fin types) (column : Fin grid)
    (earlier : SlotColumns types grid) (later : Fin types → Fin grid → def_bits tape)
    (index : def_bits block.indexWidth) (challenge : def_bits outputWidth) (row : Fin grid) :
    prepareShareColumns block fits tapeFits (finProdFinEquiv (typ, column)) earlier later
      index challenge typ column row = challenge (row.castLE fits) := by
  simp [prepareShareColumns, slotPrefix]

/-- The unused challenge suffix still contributes to the input-port charge. -/
example (seed coefficient indexWidth types grid outputWidth : ℕ) (h : grid < outputWidth) :
    sharePreparationSize seed coefficient indexWidth types grid grid <
      sharePreparationSize seed coefficient indexWidth types grid outputWidth := by
  unfold sharePreparationSize
  omega

/-- At two shares of three types and four columns each, the whole share switches twelve strings. -/
example (h : Statements.lem_share_switch) (block : SPRG.AtLength 3 8)
    (tapeFits : block.seedSampler.coins ≤ 5)
    (A₀ A₁ : ShareTerminal block.indexWidth 2 3 4)
    (terminalSize seedSize t' : ℕ) (theta : unitInterval) (epsS : ℝ≥0)
    (g : def_bits block.indexWidth → unitInterval) :
    let fits : 4 ≤ 8 := by decide
    0 < (theta : ℝ) → (theta : ℝ) ≤ block.weightMean g → block.WeightControls g t' epsS →
      A₀.HasSize terminalSize → A₁.HasSize terminalSize →
      SharePreparationFits (types := 3) block fits tapeFits seedSize 1 →
      terminalSize + sharePreparationSize seedSize 1 block.indexWidth 3 4 8 ≤ t' →
      let real := matrixSlotLaw (shares := 2) (types := 3) block fits tapeFits none
      let switched := fun share : Fin 2 => matrixSlotLaw (types := 3) block fits tapeFits (some (share, 12))
      |shareAcceptance A₀ real (fun _ => 1) - shareAcceptance A₁ real (fun _ => 1)| ≤
        (48 : ℝ) * (epsS : ℝ) + (1 - (theta : ℝ)) ^ (2 : ℕ) +
          |∑ share, (shareAcceptance A₀ (switched share) (firstGoodDensity g share) -
            shareAcceptance A₁ (switched share) (firstGoodDensity g share))| :=
  h block (by decide) tapeFits A₀ A₁ terminalSize seedSize t' theta epsS g (by decide) (by decide)

end Obfuscation.FE1

end
