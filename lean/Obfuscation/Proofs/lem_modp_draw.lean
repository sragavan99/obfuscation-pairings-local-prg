module

public import Obfuscation.Statements.lem_modp_draw
import Obfuscation.Proofs.lem_group_params
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Outside Lean: cslib-frontier's `PMF.dist_map_natCast_uniformOfFintype_le_div`
and `PMF.uniformOfFintype_map_equiv`, the bit-string equivalence
`Cslib.BitString.equivFin`, and Mathlib's `PMF.map_comp` and power laws.
-/

@[expose] public section

namespace Obfuscation

open FE1 Cslib.Probability
open scoped Cslib.Probability.PMF

theorem lem_modp_draw : Statements.lem_modp_draw := by
  intro F P B c C I jP valid _ _
  dsimp only
  intro d sampled
  let κ := I.groupParameter B c C P jP
  let p := F.order κ d
  let ellP := I.drawBits B c C P jP
  have orderPos : 0 < p :=
    Nat.zero_lt_two.trans_le ((F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d))
  let _ : NeZero p := ⟨orderPos.ne'⟩
  let _ : NeZero (2 ^ ellP) := ⟨pow_ne_zero _ (by decide)⟩
  change dist (modPDrawLaw ellP p) (PMF.uniformOfFintype (ZMod p)) ≤
    (p : ℝ) / (2 : ℝ) ^ ellP ∧
    (p : ℝ) / (2 : ℝ) ^ ellP ≤ 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4)
  constructor
  · have lawEq : modPDrawLaw ellP p = (PMF.uniformOfFintype (Fin (2 ^ ellP))).map
          (fun x => (x.val : ZMod p)) := by
      unfold modPDrawLaw uniformBits
      rw [← PMF.uniformOfFintype_map_equiv (Cslib.BitString.equivFin ellP), PMF.map_comp]
      rfl
    rw [lawEq]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ ellP) p
  · have bound : (p : ℝ) ≤ (2 : ℝ) ^ (P.upperOrderCoefficient * κ) := by
      exact_mod_cast generated_order_le_power P valid B c C I jP sampled
    change (p : ℝ) / (2 : ℝ) ^ (P.upperOrderCoefficient * κ + 2 * (I.groupW B c C) ^ 4) ≤ _
    rw [pow_add]
    refine (div_le_div_of_nonneg_right bound (by positivity)).trans_eq ?_
    field_simp

end Obfuscation

end
