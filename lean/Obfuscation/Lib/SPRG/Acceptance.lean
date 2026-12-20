module

public import Obfuscation.Defs.SPRG.Hypothesis
public import CslibFrontier.Probability.PMF.Map

/-!
Outside Lean: `CslibFrontier.Crypto.Game` (`Game.coe_succProbability`),
`CslibFrontier.Probability.PMF` (`bind_apply_toReal`),
`CslibFrontier.Probability.PMF.Map` (`map_apply_toReal`), and Mathlib's finite sums.

The probability of a Boolean test accepting is its real-valued bit expectation.
For finite laws, binding averages the expectation of each conditional law.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Crypto
open Cslib.Probability.PMF (expect bind_apply_toReal map_apply_toReal)

/-- Expand the expectation of a finite law sampled in two stages. -/
theorem expect_bind {α β : Type*} [Fintype α] [Fintype β] (P : PMF α) (K : α → PMF β)
    (f : β → ℝ) : expect (P.bind K) f = expect P (fun a => expect (K a) f) := by
  simp only [expect, bind_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

/-- A constant real factor can be pulled out of a finite expectation. -/
theorem expect_const_mul {α : Type*} [Fintype α] (P : PMF α) (c : ℝ) (f : α → ℝ) :
    expect P (fun a => c * f a) = c * expect P f := by
  simp only [expect, Finset.mul_sum, mul_left_comm]

/-- The acceptance probability of a deterministic circuit is its bit expectation. -/
theorem testSuccess_expect {n : ℕ} (T : def_circuit n 1) (P : BitLaw n) :
    (Game.succProbability (testGame T P) : ℝ) =
      expect P (fun x => BitString.bitVal ℝ (evalCircuit T x 0)) := by
  rw [Game.coe_succProbability, testGame, map_apply_toReal, expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases evalCircuit T x 0 <;> simp

end Obfuscation.SPRG

end
