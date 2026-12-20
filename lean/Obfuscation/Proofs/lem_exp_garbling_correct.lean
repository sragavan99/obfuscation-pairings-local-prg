module

public import Obfuscation.Statements.lem_exp_garbling_correct
import Obfuscation.Lib.ExpGarbling.ExponentIdentities
import Obfuscation.Lib.ExpGarbling.OrderedEvaluation

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Local` (`IsLocal.eq_of_isFixed`)
and `Mathlib.Data.List.NodupEquivFin` (`List.Nodup.getEquivOfForallMemList`) through
`OrderedEvaluation`. `ExponentIdentities` uses
`CslibFrontier.Foundations.Data.BitString.BitVec` (`Cslib.BitString.getLsbD_equivBitVec`),
`CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup`
(`PrimeOrderGroupFamily.generator_ne_zero`),
`CslibFrontier.Crypto.Computational.Pairing`
(`PairingGroupFamily.pair_smul_generator_smul_generator`, via `pair_bracketElement`),
and Mathlib's finite products, finite sums and module operations.

Clear evaluation obeys the local source or gate table equation. Its ideal
active labels therefore form a fixed point of the decoding equations, by
`eq:exp-row` and the two equality tests. The ordered array pass computes a fixed
point of the same local round. The fixed-point equality yields each active
label, after which the designated mask removes the colour offset.
-/

public section

namespace Obfuscation

open Routing ExpGarbling

private theorem activeLabels_fixed (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (order : OrderedCandidateGraph q) (layout : Layout q n o) (coins : WireCoins q ellP)
    (x : def_bits n) (rawB : def_bits (NB ellP)) :
    let opened := openedTranscript F κ d rawB (scalarExponent layout coins x rawB)
    let ideal := fun v => label coins v (layout.values x v)
    decodeLabelStep F κ d layout opened ideal = ideal := by
  dsimp only
  funext v k
  have value := layoutValues_fixed order layout x v
  cases cell : layout.cell v with
  | gate g =>
    simp only [cell, Cell.value] at value
    simp only [decodeLabelStep, cell]
    rw [gateBitPower_eq F κ d layout coins x rawB g cell, readBit_bracket, value]
  | zero | const _ | input _ =>
    simp only [cell, Cell.value] at value
    simp only [decodeLabelStep, cell, openedTranscript, scalarPowers, scalarExponent_source,
      sourceValue, Option.map_some, Option.getD_some, readBit_bracket, value]

theorem lem_exp_garbling_correct : Statements.lem_exp_garbling_correct := by
  intro F κ d q n o ellP hS P0 _ order layout output reserve x rawB
  dsimp only [transcriptExponent]
  refine ⟨fun v g isGate b k => gateBitPower_eq F κ d layout (wireCoins output reserve) x rawB g isGate b k, ?_⟩
  let coins := wireCoins output reserve
  let opened := openedTranscript F κ d rawB (scalarExponent layout coins x rawB)
  let ideal := fun v => label coins v (layout.values x v)
  have active_eq : decodeLabels F κ d layout opened = ideal :=
    orderedRound_fixed_unique order (decodeLabelStep F κ d layout opened)
      (decodeLabelStep_local F κ d order layout opened) (decodeLabels_fixed F κ d order layout opened)
      (activeLabels_fixed F κ d order layout coins x rawB)
  refine ⟨congrFun active_eq, ?_⟩
  change decodeOutputs F κ d layout opened = layout.eval x
  funext j
  unfold decodeOutputs
  dsimp only
  rw [active_eq]
  simp [ideal, labelColour_label, opened, openedTranscript, scalarPowers, scalarExponent_mask,
    readBit_bracket, Layout.eval]

end Obfuscation

end
