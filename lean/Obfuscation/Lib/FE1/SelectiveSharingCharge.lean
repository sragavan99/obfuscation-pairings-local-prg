module

public import Obfuscation.Lib.FE1.SelectiveFieldCharges
public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Lib.FE1.GarblingCoins
import Obfuscation.Lib.TrackC.OneShareCoins
import Obfuscation.Lib.TrackD.Seams
import Obfuscation.Proofs.lem_one_share_sim
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: cslib-frontier's `PMF.uniformOfFintype_map_equiv`,
`Game.advantage_bind_le_of_support`, `Game.coe_advantage_bind_le_of_closeTo`,
Mathlib's `finProdFinEquiv`, and PMF bind and map laws.

Checks the one-share statistical change in lem:fe-selective. The simulator's
input is the honest exponent-garbling disclosure law for every fixed outside
array. The sharing error survives any common randomized continuation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto Cslib.Probability.PMF ExpGarbling Routing Sharing
open scoped NNReal ENNReal

private theorem garblingPositionAt_number_inverse {q : ℕ} (i : Fin (Routing.D q * siteCount q)) :
    (garblingPositionAt i).number = i := by
  let e : Fin (Routing.D q) × Site q ≃ Fin (Routing.D q * siteCount q) := finProdFinEquiv
  let pair := e.symm i
  let v : Position q := ⟨Track.ofNumber pair.1, pair.2⟩
  have hnum : v.number = i := calc
    _ = e pair := by
      apply Fin.ext
      simp only [v, e, Position.number, Track.number_ofNumber, finProdFinEquiv_apply_val]
      ac_rfl
    _ = _ := e.apply_symm_apply i
  rw [← hnum, garblingPositionAt_number]

private def garblingGridTape (q ellP : ℕ) :
    ShareArray (Routing.M q) (wireCoinCount q ellP) ≃
      (Fin (Routing.D q * siteCount q) → def_bits (wireCoinWidth ellP)) where
  toFun grid i k :=
    let v := garblingPositionAt i
    grid (wireCoinSlot v.track k) v.site.column v.site.row
  invFun tape typ column row :=
    let (track, k) := finProdFinEquiv.symm typ
    tape (⟨Track.ofNumber track, gridSite row column⟩ : Position q).number k
  left_inv grid := by
    funext typ column row
    simp only [garblingPositionAt_number, Track.number_ofNumber, wireCoinSlot,
      gridSite_row, gridSite_column]
    exact congrArg (fun typ => grid typ column row) (finProdFinEquiv.apply_symm_apply typ)
  right_inv tape := by
    funext i k
    simp only [wireCoinSlot, finProdFinEquiv.symm_apply_apply, Track.ofNumber_number,
      gridSite_row_column]
    exact congrArg (fun j => tape j k) (garblingPositionAt_number_inverse i)

/-- The selected share gives a fair word at each wire, independently for the whole layout. -/
theorem selectedShare_wireCoins_law {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    (uniformOfFintype (ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))).map
      (fun own => wireCoins (q := q) (ellP := ellP) (Fin.insertNth u own outside)
        ((Nat.le_add_right _ _).trans (slotPrefixFits q ellP W h S₀))) =
      garblingWordLaw q (wireCoinWidth ellP) := by
  let fromGrid (grid : ShareArray (Routing.M q) (wireCoinCount q ellP)) : WireCoins q ellP :=
    fun v k => grid (wireCoinSlot v.track k) v.site.column v.site.row
  let fromTape (tape : Fin (Routing.D q * siteCount q) → def_bits (wireCoinWidth ellP)) : WireCoins q ellP :=
    fun v => tape v.number
  have hgrid : (wireCoinsLaw u outside).map fromGrid = garblingWordLaw q (wireCoinWidth ellP) := by
    rw [wireCoinsLaw_uniform]
    have h : fromGrid = fromTape ∘ garblingGridTape q ellP := by
      funext grid v k
      simp only [fromGrid, fromTape, Function.comp_apply, garblingGridTape, Equiv.coe_fn_mk,
        garblingPositionAt_number]
    rw [h, ← PMF.map_comp, uniformOfFintype_map_equiv]
    rfl
  rw [← hgrid]
  unfold wireCoinsLaw
  rw [PMF.map_comp]
  apply congrArg ((uniformOfFintype _).map)
  funext own v k
  exact TrackD.wireCoins_eq_grid (Fin.insertNth u own outside) v k

private theorem coe_fieldErrorUnit_ennreal (W : ℕ) :
    (SecurityCounts.fieldErrorUnit W : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (2 * W ^ 4))⁻¹ := by
  have h : SecurityCounts.fieldErrorUnit W = ((2 : ℝ≥0) ^ (2 * W ^ 4))⁻¹ := by
    apply NNReal.eq
    rw [SecurityCounts.coe_fieldErrorUnit, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [h, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

private theorem idealLaw_eq_garbling_bind {q ellP W h S₀ n o : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ (n + NB ellP)) (layout : Layout q n o) (x : def_bits n)
    (u : Fin (h + 1)) (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))
    (test : (d : F.Desc κ) → SimulationView F κ d q ellP W h S₀ → Game) :
    ((F.setup κ).bind fun d => (uniformBits (NB ellP)).bind fun rawB =>
      (idealLaw F κ d data layout x rawB u outside).bind (test d)) =
      (garblingHonestLaw F κ ellP layout x).bind fun view =>
        (simLaw F κ view.1 data u outside view.2).bind (test view.1) := by
  unfold garblingHonestLaw
  simp only [PMF.bind_bind, PMF.bind_map]
  apply congrArg (F.setup κ).bind
  funext d
  apply congrArg (uniformBits (NB ellP)).bind
  funext rawB
  unfold idealLaw
  rw [PMF.bind_bind, ← selectedShare_wireCoins_law u outside, PMF.bind_map]
  rfl

theorem oneShareGarblingAdv_le {q ellP W h S₀ n o : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ (n + NB ellP)) (layout : Layout q n o) (x : def_bits n)
    (u : Fin (h + 1)) (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))
    (realizes : ∀ rawB, RealizesOpening data layout x rawB)
    (test : (d : F.Desc κ) → SimulationView F κ d q ellP W h S₀ → Game) :
    Game.advantage ((F.setup κ).bind fun d => (uniformBits (NB ellP)).bind fun rawB =>
      (realLaw F κ d data layout x rawB u outside).bind (test d))
      ((garblingHonestLaw F κ ellP layout x).bind fun view =>
        (simLaw F κ view.1 data u outside view.2).bind (test view.1)) ≤
      ((AM q ellP * Routing.M q ^ 2 : ℕ) : ℝ≥0) * SecurityCounts.fieldErrorUnit W := by
  rw [← idealLaw_eq_garbling_bind F κ data layout x u outside test]
  apply Game.advantage_bind_le_of_support
  intro d _
  apply Game.advantage_bind_le_of_support
  intro rawB _
  have close := lem_one_share_sim.2.2.2.2 F κ d q n o ellP W h S₀ data layout x rawB u outside (realizes rawB)
  apply ENNReal.coe_le_coe.mp
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, coe_fieldErrorUnit_ennreal] using
    Game.coe_advantage_bind_le_of_closeTo close (test d)

end Obfuscation.FE1

end
