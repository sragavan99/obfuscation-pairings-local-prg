module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderSuffixLaw

/-!
Outside Lean: Mathlib's `PMF.map_bind`, `PMF.pure_map`, and
`Function.update_self`.

Checks that the root quadratic endpoint and the terminal kernel have the
same continuation when supplied with the root's matrix and column powers.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ} {S : SetupPlan C I o}

theorem quadOrderRoot_fromPowers (H : OrderHonestState S)
    (powers : RootPowerView C I (S.groups ⟨0, S.hk⟩))
    (hB : H.encryption.powerB =
      encodeGroupMatrix C.pairing (C.groupIndex I) .two (S.groups ⟨0, S.hk⟩) powers.matrixPower)
    (hcolumns : ∀ j : Fin (S.plan.columns ⟨0, S.hk⟩),
      let data := H.quadData ⟨0, S.hk⟩
      let order := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I)
      bracketElement C.pairing .two (C.groupIndex I) (S.groups ⟨0, S.hk⟩)
        (quadValue data.z₁ data.z₂ (data.forms j)) =
      powers.columnPower (order.symm (Fin.cast (by rfl) j))) :
    ((quadOrderGivenGroup (H.quadData ⟨0, S.hk⟩) .uniformSecondRow).bind
      (H.finishOrderLevel (n := n) ⟨0, S.hk⟩)) = S.orderTerminalFromPowers powers := by
  classical
  unfold SetupPlan.orderTerminalFromPowers PublicPlan.simulateOrderFromRoot quadOrderGivenGroup
  dsimp only
  rw [show (fun j => bracketElement C.pairing .two (C.groupIndex I) (S.groups ⟨0, S.hk⟩)
      (quadValue (H.quadData ⟨0, S.hk⟩).z₁ (H.quadData ⟨0, S.hk⟩).z₂
        ((H.quadData ⟨0, S.hk⟩).forms j))) =
      fun j => powers.columnPower ((rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I)).symm (Fin.cast (by rfl) j)) from funext hcolumns]
  rw [PMF.map_bind]
  congr 1
  funext result
  cases result with
  | none => simp [finishOrderLevel, SetupPlan.packOrderView]
  | some word =>
    simp only [finishOrderLevel, hB]
    apply congrArg (PMF.map _)
    apply PublicPlan.simulateOrderSuffix_congr
    intro i hi
    change i.val < 1 at hi
    have hi₀ : i = (⟨0, S.hk⟩ : Fin C.levels) := Fin.ext (by change i.val = 0; omega)
    subst i
    simp

end Obfuscation.FE1.OrderHonestState

end
