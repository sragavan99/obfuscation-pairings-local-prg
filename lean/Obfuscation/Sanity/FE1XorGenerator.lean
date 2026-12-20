module

public import Obfuscation.Statements.lem_xor_generator

/-!
Provenance: new-here — boundary check for `lem:xor-generator` and `rem:prg-from-hypothesis`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Obfuscation.Theorem
open scoped NNReal

/-- The split into h tapes is explicit even when r = 1, with the raw-index
reserve and bad-mass term unchanged. -/
example (claim : Statements.lem_xor_generator) (B : SPRG.Family) (valid : B.Valid)
    (e : ℕ) (he : B.costExponent ≤ e) (m : ℕ) (hm : 0 < m)
    (hq : (B.atLength m).seedSampler.coins ≤ SPRG.tapeLength m e)
    (fit : 1 * 2 * SPRG.tapeLength m e ≤ SPRG.outputLength m B.stretch)
    (t : ℕ) (eps : ℝ≥0) (heps : eps ≤ 1) (theta : unitInterval) (hθ : 0 < (theta : ℝ))
    (secure : (B.atLength m).Secure theta
      (t + (3 * (1 * 2 * SPRG.tapeLength m e) + SPRG.outputLength m B.stretch)) eps) :
    let D := B.atLength m
    def_indist t (Real.toNNReal (min (2 : ℝ) (1 / (theta : ℝ))) * eps +
      MainConstruction.badMass theta 2)
      (xorReal D (h := 2) hq fit) (xorIdeal D 2 (1 * 2 * SPRG.tapeLength m e)) := by
  obtain ⟨_, _, security⟩ := claim B e valid he
  exact security m 2 1 hm (by decide) (by decide) (by decide) hq fit t eps theta heps hθ secure

end Obfuscation.FE1

end
