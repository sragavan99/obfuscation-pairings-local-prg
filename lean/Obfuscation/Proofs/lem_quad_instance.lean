module

public import Obfuscation.Statements.lem_quad_instance
public import Obfuscation.Proofs.lem_bilateral_width
import Obfuscation.Lib.TrackC.QuadGameSwitches
import Mathlib.Tactic.Ring

@[expose] public section

namespace Obfuscation

open Cslib.Crypto
open scoped NNReal

set_option maxHeartbeats 1600000 in
private theorem quadResponse_gap {P : def_pairing} {κ u v Q a c_aux t : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω)
    (hu : 3 ≤ u) (hv : 3 ≤ v) {eps : ℝ≥0}
    (h : Statements.asm_mddh P κ .one 2 3 1 (t + c_aux + c_quad P κ u v Q) eps) :
    def_indist t eps (quadRealLaw coins aux) (quadResponseLaw coins aux false) := by
  have hlen := (quadMddhLength_le_bilateral P κ 3 .one).trans
    (quadBilateralLength_mono P κ (le_max_left 3 (max u v)))
  have hcmp := quadComparison_of_postprocessors (ι := QuadResponseTape u v)
    (cap := quadViewGateBound P κ u v Q) coins aux (encodeMDDHChallenge P κ .one 2 3 1)
    (Fin.castAdd _) (quadMddh_description P κ 3 .one)
    (fun X ω tape => quadResponseOutput (aux.output X.desc ω) X.matrix.transpose
      (fun j => X.response j 0) tape)
    (quadViewGateBound_le hlen) (fun ω tape => quadResponseOutput_computes aux ω tape hu hv) h
  rw [quadResponse_fixedCoin_correct, quadResponse_fixedCoin_correct, quadResponseLaw_true] at hcmp
  exact hcmp

set_option maxHeartbeats 1600000 in
private theorem quadFirst_gap {P : def_pairing} {κ u v Q a c_aux t : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω)
    (hu : 3 ≤ u) (hv : 3 ≤ v) {eps : ℝ≥0}
    (h : Statements.asm_bilateral_row P κ u (t + c_aux + c_quad P κ u v Q) eps) :
    def_indist t eps (quadHybridLaw coins aux true true) (quadHybridLaw coins aux false true) := by
  have hlen := quadBilateralLength_mono P κ
    ((le_max_left u v).trans (le_max_right 3 (max u v)))
  have hcmp := quadComparison_of_postprocessors (ι := QuadFirstTape u v)
    (cap := quadViewGateBound P κ u v Q) coins aux (encodeBilateralRowChallenge P κ u)
    (Fin.castAdd _) (quadBilateral_description P κ u)
    (fun X ω tape => quadFirstOutput (aux.output X.desc ω) X.matrix.transpose
      (fun j => X.response j 0) tape)
    (quadViewGateBound_le hlen) (fun ω tape => quadFirstOutput_computes aux ω tape hu hv) h
  rw [quadFirst_fixedCoin_correct, quadFirst_fixedCoin_correct] at hcmp
  exact hcmp

set_option maxHeartbeats 1600000 in
private theorem quadSecond_gap {P : def_pairing} {κ u v Q a c_aux t : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω)
    (hu : 3 ≤ u) (hv : 3 ≤ v) {eps : ℝ≥0}
    (h : Statements.asm_mddh P κ .two 2 v 1 (t + c_aux + c_quad P κ u v Q) eps) :
    def_indist t eps (quadHybridLaw coins aux false true) (quadIdealLaw coins aux) := by
  have hlen := (quadMddhLength_le_bilateral P κ v .two).trans
    (quadBilateralLength_mono P κ ((le_max_right u v).trans (le_max_right 3 (max u v))))
  have hcmp := quadComparison_of_postprocessors (ι := QuadSecondTape u v)
    (cap := quadViewGateBound P κ u v Q) coins aux (encodeMDDHChallenge P κ .two 2 v 1)
    (Fin.castAdd _) (quadMddh_description P κ v .two)
    (fun X ω tape => quadSecondOutput (aux.output X.desc ω) X.matrix.transpose
      (fun j => X.response j 0) tape)
    (quadViewGateBound_le hlen) (fun ω tape => quadSecondOutput_computes aux ω tape hu hv) h
  rw [quadSecond_fixedCoin_correct, quadSecond_fixedCoin_correct, quadHybridLaw_false_false] at hcmp
  exact hcmp

private theorem quadIndist_trans {t n : ℕ} {eps eps' : ℝ≥0} {X Y Z : BitLaw n}
    (h : def_indist t eps X Y) (h' : def_indist t eps' Y Z) : def_indist t (eps + eps') X Z :=
  fun D hD => (Game.advantage_triangle _ _ _).trans (add_le_add (h D hD) (h' D hD))

set_option maxHeartbeats 1600000 in
theorem lem_quad_instance : Statements.lem_quad_instance := by
  intro P κ u v Q a t c_aux Ω coins aux hu hv
  dsimp only
  let b := t + c_aux + c_quad P κ u v Q
  have hthree (eps₁ eps₂ eps₃ : ℝ≥0)
      (h₁ : Statements.asm_mddh P κ .one 2 3 1 b eps₁)
      (h₂ : Statements.asm_bilateral_row P κ 3 (b + c_bilateral_width P κ u) eps₂)
      (h₃ : Statements.asm_mddh P κ .two 2 3 1 (b + c_bilateral_width P κ v) eps₃) :
      def_indist t (quadInstanceGap P κ eps₁ eps₂ eps₃) (quadRealLaw coins aux)
        (quadIdealLaw coins aux) := by
    have h₂wide := (lem_bilateral_width P κ u b eps₂).2.1 h₂
    have h₃wide := (lem_bilateral_width P κ v b eps₃).2.2.1 .two h₃
    have hresponse := quadResponse_gap (t := t) coins aux hu hv h₁
    have habort := quadResponse_abort_gap (t := t) coins aux
    have hfirst := quadFirst_gap (t := t) coins aux hu hv h₂wide
    have hsecond := quadSecond_gap (t := t) coins aux hu hv h₃wide
    exact quadIndist_trans (quadIndist_trans (quadIndist_trans hresponse habort) hfirst) hsecond
  refine ⟨hthree, ?_⟩
  intro eps h
  change Statements.asm_bilateral_row P κ 3 (b + c_quad_bilateral P κ u v) eps at h
  have hmono (s : ℕ) (hs : s ≤ b + c_quad_bilateral P κ u v) :
      Statements.asm_bilateral_row P κ 3 s eps := fun D hD => h D (hD.trans hs)
  have huWidth := le_max_left (c_bilateral_width P κ u) (c_bilateral_width P κ v)
  have hvWidth := le_max_right (c_bilateral_width P κ u) (c_bilateral_width P κ v)
  have h₁ := (lem_bilateral_width P κ 3 b eps).2.2.2 .one
    (hmono _ (by unfold c_quad_bilateral; omega))
  have h₂ := hmono (b + c_bilateral_width P κ u) (by unfold c_quad_bilateral; omega)
  have h₃ := (lem_bilateral_width P κ 3 (b + c_bilateral_width P κ v) eps).2.2.2 .two
    (hmono _ (by unfold c_quad_bilateral; omega))
  have hgap : quadInstanceGap P κ eps eps eps = 3 * eps + 5 * quadSingularSlack P κ := by
    have hw : quadWidthSlack P κ = 2 * quadSingularSlack P κ := by
      unfold quadWidthSlack quadSingularSlack
      rw [← mul_div_assoc, mul_one]
    unfold quadInstanceGap
    rw [hw]
    ring
  rw [← hgap]
  exact hthree eps eps eps h₁ h₂ h₃

end Obfuscation

end
