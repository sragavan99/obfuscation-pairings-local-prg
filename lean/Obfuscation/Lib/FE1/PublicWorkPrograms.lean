module

public import Obfuscation.Lib.FE1.PublicWorkLevelPrinter
public import Obfuscation.Lib.FE1.PublicWorkInputShares
public import Obfuscation.Lib.FE1.PublicWorkLevelEvaluation

/-!
Checks that the parity, scalar, signed-product and selector circuits can be
chosen once with their evaluation, uniform printing and gate bounds.
Outside Lean: none. The certificates come from the imported project
existence theorems.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits ScalarArithmetic SelectorNetwork

theorem exists_levelPrograms :
    ∃ (_Q : InputParity) (P : LevelPrograms) (K E : ℕ),
      P.Evaluates ∧ RawLevelSource.LevelProgramsUniform P ∧ P.selectors.SizeBounds K E ∧
      (∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
        circuitSize (P.reduce a) ≤ K * (2 * (inputWidth a + outputWidth a) + w + 4) ^ E) ∧
      (∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
        circuitSize (P.multiply a) ≤ K * (2 * (inputWidth a + outputWidth a) + w + 4) ^ E) := by
  obtain ⟨Q⟩ := exists_inputParity
  obtain ⟨products⟩ := exists_productCircuits
  obtain ⟨S, K, E, print, eval, size, scalar⟩ := Primitives.exists_certified_primitives
  let P : LevelPrograms := ⟨S.scalar .reduce, S.scalar .mul, products, S⟩
  exact ⟨Q, P, K, E, ⟨scalar .reduce, scalar .mul, eval⟩, ⟨print.scalar .reduce, print.scalar .mul, print⟩,
    size, size.scalar .reduce, size.scalar .mul⟩

end Obfuscation.FE1.PublicWorkNetwork

end
