module

public import Obfuscation.Lib.FE1.SelectiveSelectorCharges
public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Proofs.lem_exp_garbling_hybrid
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `Game.advantage_triangle` and Mathlib's
`Finset.sum_const` and `Finset.card_range`.

Checks the exponent-garbling telescope of lem:fe-selective, charging one
bounded comparison per wire and the matrix and inactive-vector word changes.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto ExpGarbling Routing
open scoped NNReal

theorem garblingOrderAdv_le {C : Configuration} {I : Instance} {o n : ℕ}
    (valid : C.Valid) (shape : C.ValidInstance I) (D : def_circuit n 1)
    (layout : Layout (C.gridLog I) I.messageWidth o) (x : def_bits I.messageWidth)
    (readout : GarblingView C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I) → BitLaw n)
    (comparisonError : ℝ≥0)
    (reductions : ∀ s : Fin (orderedPositions (C.gridLog I)).length,
      def_adv D
        ((garblingChallengeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) layout x s true).bind readout)
        ((garblingChallengeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) layout x s false).bind readout) ≤
        comparisonError + SecurityCounts.fieldErrorUnit (C.groupW I)) :
    let wires := Routing.D (C.gridLog I) * C.matrixSide I ^ 2
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    def_adv D ((garblingHonestLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) layout x).bind readout)
      ((garblingTerminalLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) layout (layout.eval x)).bind readout) ≤
      (wires : ℝ≥0) * (comparisonError + δ) +
        ((2 * wB (C.scalarTapeWidth I) + 2 * wires : ℕ) : ℝ≥0) * δ := by
  let q := C.gridLog I
  let ellP := C.scalarTapeWidth I
  let κ := C.groupIndex I
  let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
  let len := (orderedPositions q).length
  let processed (j : ℕ) := (garblingPrefixLaw C.pairing κ ellP layout x j).bind readout
  let challenge (s : Fin len) (b : Bool) := (garblingChallengeLaw C.pairing κ ellP layout x s b).bind readout
  let honest := (garblingHonestLaw C.pairing κ ellP layout x).bind readout
  let terminal := (garblingTerminalLaw C.pairing κ ellP layout (layout.eval x)).bind readout
  obtain ⟨hlen, hnext, hfinish, _, charges⟩ := lem_exp_garbling_hybrid C.implementation C.generator C.compression
    C.constants I C.groupExponent o valid.2.1 shape valid.2.2.1 layout x
  obtain ⟨matrixChange, wordChange, _, _⟩ := charges readout
  have first : def_adv D honest (processed 0) ≤ ((2 * wB ellP : ℕ) : ℝ≥0) * δ := by
    apply testAdvantage_le_of_dist D
    simpa only [δ, NNReal.coe_mul, NNReal.coe_natCast, SecurityCounts.coe_fieldErrorUnit, one_div] using matrixChange
  have step (j : ℕ) (hj : j < len) : def_adv D (processed j) (processed (j + 1)) ≤
      2 * δ + (comparisonError + δ) := by
    let s : Fin len := ⟨j, hj⟩
    have hword : def_adv D (processed j) (challenge s true) ≤ 2 * δ := by
      apply testAdvantage_le_of_dist D
      simpa only [δ, NNReal.coe_mul, NNReal.coe_ofNat, SecurityCounts.coe_fieldErrorUnit, one_div] using wordChange s
    have hreplace : challenge s false = processed (j + 1) := congrArg (PMF.bind · readout) (hnext s)
    have hg := reductions s
    change def_adv D (challenge s true) (challenge s false) ≤ comparisonError + δ at hg
    rw [hreplace] at hg
    exact (Game.advantage_triangle _ (testGame D (challenge s true)) _).trans (add_le_add hword hg)
  have allSteps := testAdvantage_chain_le D processed (fun _ => 2 * δ + (comparisonError + δ)) len step
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at allSteps
  have hterminal : processed len = terminal := congrArg (PMF.bind · readout) hfinish
  rw [hterminal] at allSteps
  change def_adv D honest terminal ≤ ((Routing.D q * C.matrixSide I ^ 2 : ℕ) : ℝ≥0) * (comparisonError + δ) +
    ((2 * wB ellP + 2 * (Routing.D q * C.matrixSide I ^ 2) : ℕ) : ℝ≥0) * δ
  have wires_eq : len = Routing.D q * C.matrixSide I ^ 2 := by
    change len = Routing.D q * Routing.M (I.gridLog C.generator C.compression C.constants) ^ 2
    rw [I.routingWidth_eq C.generator C.compression C.constants]
    exact hlen
  rw [← wires_eq]
  refine ((Game.advantage_triangle _ (testGame D (processed 0)) _).trans (add_le_add first allSteps)).trans_eq ?_
  push_cast
  ring

end Obfuscation.FE1

end
