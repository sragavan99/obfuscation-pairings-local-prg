module

public import Obfuscation.Defs.OpenPower.Arithmetic
public import CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete
public import CslibFrontier.Crypto.Game.CloseTo

/-!
Outside Lean: `CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete`
(`indistinguishableWithin_edaBitMask_div`), `CslibFrontier.Crypto.Protocols.MPC.DaBit`
(`bitsToZMod`), `CslibFrontier.Crypto.Game.CloseTo` (`closeTo_iff_forall_advantage_map_le`),
`CslibFrontier.Languages.Probabilistic.Basic` (`ProbComp.eval_pure`),
`Cslib.Probability.PMF` (`PMF.uniformOfFintype_map_equiv`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`, `PMF.bind_pure_comp`),
`Mathlib.Data.ZMod.Basic` (`ZMod.val_natCast_of_lt`) and
`Mathlib.Basic.ENNReal.Inv` (`ENNReal.coe_inv`).

The integer interval is obtained by decoding an edaBit opening at a modulus
large enough that neither endpoint wraps. A common outside sum is a
deterministic translation of both experiments.
-/

@[expose] public section

namespace Obfuscation.Sharing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped ENNReal NNReal

/-- A one-sided shift of a uniform `len`-bit integer has distance at most `shift / 2^len`. -/
theorem intervalShift_closeTo (len shift base : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (Fin (2 ^ len))).map fun r => base + shift + r.val)
      ((PMF.uniformOfFintype (Fin (2 ^ len))).map fun r => base + r.val)
      (((shift : ℝ≥0) / (2 : ℝ≥0) ^ len : ℝ≥0) : ℝ≥0∞) := by
  let q := shift + 2 ^ len
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun test => ?_
  let predicate : ZMod q → Bool := fun z => test (base + z.val)
  let distinguish : ZMod q → ProbComp Bool := fun z => pure (predicate z)
  have h := indistinguishableWithin_edaBitMask_div (q := q) (len := len) (x := shift)
    (Resource := Unit) (fun _ _ _ => True) 0 () distinguish trivial
  have hreal : ∀ r : BitString len,
      ((shift : ZMod q) + bitsToZMod q r).val = shift + (BitString.equivFin len r).val := by
    intro r
    have hr := (BitString.equivFin len r).isLt
    rw [bitsToZMod, ← Nat.cast_add, ZMod.val_natCast_of_lt]
    dsimp [q]
    omega
  have hzero : ∀ r : BitString len, (bitsToZMod q r).val = (BitString.equivFin len r).val := by
    intro r
    have hr := (BitString.equivFin len r).isLt
    rw [bitsToZMod, ZMod.val_natCast_of_lt]
    dsimp [q]
    omega
  have huniform := PMF.uniformOfFintype_map_equiv (BitString.equivFin len)
  simp only [edaBitMaskRealGame, edaBitMaskZeroGame, distinguish, ProbComp.eval_pure] at h
  change Game.advantage
    (((PMF.uniformOfFintype (BitString len)).map fun r => (shift : ZMod q) + bitsToZMod q r).bind
      (PMF.pure ∘ predicate))
    (((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod q r).bind
      (PMF.pure ∘ predicate)) ≤ _ at h
  rw [PMF.bind_pure_comp, PMF.bind_pure_comp, PMF.map_comp, PMF.map_comp] at h
  rw [← huniform, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  simpa only [Function.comp_def, predicate, hreal, hzero, ← Nat.add_assoc] using h

/-- The garbled-scalar range and the mask-word width imply the charge of the smudging step
in the proof of `lem:one-share-sim`. -/
theorem maskWordShift_closeTo (ellP W shift base : ℕ) (hshift : shift < 2 ^ (2 * ellP + 4)) :
    CloseTo
      ((PMF.uniformOfFintype (Fin (2 ^ OpenPower.maskWidth ellP W))).map
        fun r => base + shift + r.val)
      ((PMF.uniformOfFintype (Fin (2 ^ OpenPower.maskWidth ellP W))).map
        fun r => base + r.val)
      (((2 : ℝ≥0∞) ^ (2 * W ^ 4))⁻¹) := by
  apply (intervalShift_closeTo (OpenPower.maskWidth ellP W) shift base).mono
  have hdenom : (2 : ℝ≥0) ^ (2 * W ^ 4) ≠ 0 := by positivity
  have hcast_rhs : ((((2 : ℝ≥0) ^ (2 * W ^ 4))⁻¹ : ℝ≥0) : ℝ≥0∞) =
      (((2 : ℝ≥0∞) ^ (2 * W ^ 4))⁻¹) := by
    rw [ENNReal.coe_inv hdenom, ENNReal.coe_pow, ENNReal.coe_two]
  rw [← hcast_rhs, ENNReal.coe_le_coe]
  rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ≥0) ^ OpenPower.maskWidth ellP W)]
  have hcast : (shift : ℝ≥0) ≤ (2 : ℝ≥0) ^ (2 * ellP + 4) := by
    exact_mod_cast hshift.le
  refine hcast.trans ?_
  rw [show OpenPower.maskWidth ellP W = 2 * W ^ 4 + (2 * ellP + 8) by
    unfold OpenPower.maskWidth
    omega, pow_add (2 : ℝ≥0) (2 * W ^ 4) (2 * ellP + 8),
    ← mul_assoc, inv_mul_cancel₀ hdenom, one_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

end Obfuscation.Sharing

end
