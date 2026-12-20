module

public import Obfuscation.Statements.lem_exp_garbling_hybrid

/-!
Outside Lean: Mathlib's `Function.Injective.extend_apply`, `PMF.bind_map` and `PMF.bind_bind`.

Checks the two common-kernel comparisons in `lem:exp-garbling-hybrid`.
-/

public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing

/-- Any shared readout of the challenge continuation uses one kernel on the encoded input. -/
theorem garblingChallenge_widthComparison {F : def_pairing} {κ q n o ellP m : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (readout : GarblingView F κ q ellP → BitLaw m) :
    WidthComparison F κ (wB ellP) (some .two)
      ((garblingChallengeLaw F κ ellP layout x step true).bind readout)
      ((garblingChallengeLaw F κ ellP layout x step false).bind readout) := by
  let encode := encodeMDDHChallenge F κ .two 2 (wB ellP) 1
  let continuation : MDDHChallenge F κ 2 (wB ellP) 1 → PMF (GarblingView F κ q ellP) := fun sample =>
    let d := sample.desc
    let matrix := def_bracket F .two κ d sample.matrix.transpose
    let row := fun j => bracketElement F .two κ d (sample.response j 0)
    (garblingLayerLaw layout x matrix ((orderedPositions q).take step.val)
      (some ((orderedPositions q).get step, row))).map (fun powers => ⟨d, powers⟩)
  let kernel := Function.extend encode (fun sample => (continuation sample).bind readout)
    (fun _ => PMF.pure (fun _ => false))
  have agrees (real : Bool) : (garblingChallengeLaw F κ ellP layout x step real).bind readout =
      (widthChallengeLaw F κ (wB ellP) (some .two) real).bind kernel := by
    change ((mddhSample F κ 2 (wB ellP) 1 (uniformMDDHBase F κ 2 (wB ellP)) real).bind
      continuation).bind readout = _
    rw [PMF.bind_bind]
    change _ = ((mddhSample F κ 2 (wB ellP) 1 (uniformMDDHBase F κ 2 (wB ellP)) real).map encode).bind kernel
    rw [PMF.bind_map]
    congr 1
    funext sample
    exact ((encodeMDDHChallenge_injective F κ .two 2 (wB ellP) 1).extend_apply
      (fun sample => (continuation sample).bind readout) (fun _ => PMF.pure (fun _ => false)) sample).symm
  exact ⟨kernel, agrees true, agrees false⟩

/-- Taking the view encoding as the common readout gives the first comparison. -/
theorem garblingChallenge_widthComparison_encode {F : def_pairing} {κ q n o ellP : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length) :
    WidthComparison F κ (wB ellP) (some .two)
      ((garblingChallengeLaw F κ ellP layout x step true).map encodeGarblingView)
      ((garblingChallengeLaw F κ ellP layout x step false).map encodeGarblingView) :=
  garblingChallenge_widthComparison layout x step (PMF.pure ∘ encodeGarblingView)

end Obfuscation.FE1

end
