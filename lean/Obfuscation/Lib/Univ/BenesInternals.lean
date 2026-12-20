module

public import Obfuscation.Lib.Univ.BenesAgreement
import all CslibFrontier.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2

/-!
The routing and coloring equations needed for the project's forward Beneš evaluator.
Outside Lean: CslibFrontier.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2
(`benesNetwork`, `benesRoute`, `benesStepColor`, `benesStepColor_spec`).
This file checks the switch and routing equations of the Beneš construction [Beneš 1964]
and [Waksman 1968] through cslib-frontier.
-/

public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds

/-- The order-one equation of cslib-frontier's `benesNetwork` on the selected lane. -/
theorem benesNetwork_one_apply (c side : Bool) :
    benesNetwork 1 (fun _ => c) ⟨side.toNat, by cases side <;> decide⟩ =
      if side != c then 1 else 0 := by
  cases c <;> cases side <;> rfl

/-- The order-one equation of cslib-frontier's `benesRoute`. -/
theorem benesRoute_one_apply (π : Equiv.Perm (Fin (2 ^ 1))) (j : Fin (benesSwitchCount 1)) :
    benesRoute 1 π j = decide (π 0 ≠ 0) := by rfl

/-- The input layer equation of cslib-frontier's `benesRoute` in sum coordinates. -/
theorem benesRoute_input_apply (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2))))
    (j : Fin (2 ^ (k + 1))) :
    benesRoute (k + 2) π (Fin.castAdd (2 ^ (k + 1))
      (Fin.castAdd (benesSwitchCount (k + 1) + benesSwitchCount (k + 1)) j)) =
      sumRouteColor (Nat.two_pow_pos (k + 1)) (sumPerm π) ((sumPerm π).symm (.inl j)) := by
  simp only [benesRoute, Fin.append_left]
  rfl

/-- The output layer equation of cslib-frontier's `benesRoute` in sum coordinates. -/
theorem benesRoute_output_apply (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2))))
    (j : Fin (2 ^ (k + 1))) :
    benesRoute (k + 2) π (Fin.natAdd
      (2 ^ (k + 1) + (benesSwitchCount (k + 1) + benesSwitchCount (k + 1))) j) =
      sumRouteColor (Nat.two_pow_pos (k + 1)) (sumPerm π) (.inl j) := by
  simp only [benesRoute, Fin.append_right]
  rfl

/-- The pairing-edge equation for cslib-frontier's `benesStepColor`, from `benesStepColor_spec`. -/
theorem benesStepColor_swap {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m))
    (u : Fin m ⊕ Fin m) :
    sumRouteColor hm π u.swap = !sumRouteColor hm π u :=
  (benesStepColor_spec hm π).1 u

/-- The conjugate pairing-edge equation for cslib-frontier's `benesStepColor`, from `benesStepColor_spec`. -/
theorem benesStepColor_conj_swap {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m))
    (u : Fin m ⊕ Fin m) :
    sumRouteColor hm π (π.symm (π u).swap) = !sumRouteColor hm π u :=
  (benesStepColor_spec hm π).2 u

end Obfuscation.Universal

end
