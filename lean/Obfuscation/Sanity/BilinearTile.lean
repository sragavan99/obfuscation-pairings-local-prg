module

public import Obfuscation.Defs.Bilinear.TileSchedule
public import Obfuscation.Defs.Bilinear.TileReadout
public import Obfuscation.Defs.Bilinear.BilinearForm

/-!
Small checks of the warm-up parameters and readout encoding.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private def sampleArrays : Arrays 1 1 1 := fun _ _ _ => -3

private def sampleReadout : TileOutput :=
  ([[[(0, 0, 0)]]], [[(0, 0, 1)]])

example :
    (tileSchedule (by decide : 0 < (2 : ℕ)) (by norm_num : 0 < (1 / 2 : ℝ))).gamma =
      (1 / 134217728 : ℝ) := by
  norm_num [tileSchedule, tileRho, tileBeta, firstRound, lastRound]

example : tileLengthConstant 1 = 244 ∧ tileLengthConstant 2 = 2408 := by decide

example : tileSaving 2 (1 / 2) = (1 / 134217728 : ℝ) := by norm_num [tileSaving]

example : tileFirstList sampleArrays = [1, -3] := by decide

example : tileSecondList sampleArrays sampleReadout = [-3] := by decide

example :
    let l₁ := tileFirstList sampleArrays
    let l₂ := tileSecondList sampleArrays sampleReadout
    bilinearValue l₁.get (tileMatrix sampleReadout (0 : Fin 1) 0) l₂.get = -3 := by
  decide

-- A column equal to M is outside the array even when the matrix coordinates are valid.
example : ¬ TileOutput.Valid 1 1 1 ([[[(0, 0, 1)]]], [[(0, 0, 1)]]) := by
  simp [TileOutput.Valid]

-- A two-factor monomial exceeds the bound even when both factors name valid entries.
example : ¬ TileOutput.Valid 1 1 1 ([[[(0, 0, 0), (0, 0, 0)]]], [[(0, 0, 1)]]) := by
  simp [TileOutput.Valid]

end Obfuscation.Bilinear

end
