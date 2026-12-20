module

public import Obfuscation.Defs.FE1.QuadOrderHybrid
import Obfuscation.Lib.TrackC.QuadHybridLaws
import Obfuscation.Lib.TrackC.BilateralRank
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: Mathlib's `Function.Injective.extend_apply`, `PMF.bind_map`,
`PMF.bind_comm`, `PMF.bind_bind`, `PMF.map_bind`, and `ZMod.card`, and cslib-frontier's
`PMF.toOuterMeasure_uniformOfFintype_toReal`, `PMF.toOuterMeasure_toReal_eq_sum_ite`,
and `PMF.dist_le_one` and `PMF.tsum_toReal`.

Checks the quadratic order chain's common-kernel stack comparison and
the statistical charge incurred by aborting on singular uniform stacks.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Matrix NNReal Cslib.Probability.PMF

variable {F : def_pairing} {κ u v Q a n : ℕ} {d : F.Desc κ}

private theorem bind_congr_all {α β : Type} (law : PMF α) (f g : α → PMF β)
    (h : ∀ input, f input = g input) : law.bind f = law.bind g :=
  congrArg law.bind (funext h)

private def quadOrderStackAt (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin 3) (F.Scalar κ d)) (row : Fin 3 → F.Scalar κ d) :
    PMF (Option (def_bits (quadViewLength F κ u v Q))) :=
  (PMF.uniformOfFintype _).bind fun a₁ =>
    (PMF.uniformOfFintype _).bind fun a₂ =>
      (PMF.uniformOfFintype _).bind fun w₀ =>
        (PMF.uniformOfFintype _).bind fun r₁ =>
          (PMF.uniformOfFintype _).map fun r₂ =>
            some (quadResponseView out (def_bracket F .one κ d A)
              (bracketElement F .one κ d ∘ row) a₁ a₂ w₀ r₁ r₂)

set_option maxHeartbeats 1400000 in
private theorem quadOrderStackAt_law (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (real : Bool) :
    ((quadRowSample (F.Scalar κ d) 3 real).bind fun s => quadOrderStackAt out s.1 s.2) =
      quadOrderGivenGroup out (if real then .honest else .uniformStack) := by
  cases real
  · simp only [Bool.false_eq_true, ↓reduceIte, quadOrderGivenGroup, quadOrderUniformStack,
      quadOrderStackAt, PMF.map_bind, PMF.map_comp, Function.comp_def]
  · simp only [↓reduceIte, quadOrderGivenGroup, quadOrderHonest, quadOrderStackAt, quadRowSample,
      QuadScheme.encrypt, quadSetupTapeLaw, quadEncTapeLaw, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply bind_congr_all
    intro A
    let firstRow := PMF.uniformOfFintype (Fin 2 → F.Scalar κ d)
    rw [PMF.bind_comm firstRow (PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) (F.Scalar κ d)))]
    apply bind_congr_all
    intro a₁
    rw [PMF.bind_comm firstRow (PMF.uniformOfFintype (Matrix (Fin 2) (Fin v) (F.Scalar κ d)))]
    apply bind_congr_all
    intro a₂
    rw [PMF.bind_comm firstRow (PMF.uniformOfFintype (Matrix (Fin 3) (QuadStackIndex u v) (F.Scalar κ d)))]
    apply bind_congr_all
    intro w₀
    apply bind_congr_all
    intro r₀
    apply bind_congr_all
    intro r₁
    exact congrArg (fun output : (Fin 2 → F.Scalar κ d) → Option (def_bits (quadViewLength F κ u v Q)) =>
      (PMF.uniformOfFintype _).map output) (funext fun r₂ =>
        congrArg some (quadResponseView_real F κ d out ⟨A, a₁, a₂, w₀⟩ ⟨r₀, r₁, r₂⟩))

private def quadOrderStackReadout {X : Type}
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n)
    (d : F.Desc κ) (A : Matrix (Fin 2) (Fin 3) (F.Scalar κ d)) (row : Fin 3 → F.Scalar κ d) :
    BitLaw n :=
  (aux d).bind fun pair => (quadOrderStackAt pair.2 A row).bind (finish d pair.1)

theorem quadOrderView_stack {X : Type}
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n) :
    WidthComparison F κ 3 (some .one) (quadOrderView aux finish .honest)
      (quadOrderView aux finish .uniformStack) := by
  let enc := encodeMDDHChallenge F κ .one 2 3 1
  let readout := quadOrderStackReadout aux finish
  let useSample : MDDHChallenge F κ 2 3 1 → BitLaw n :=
    fun s => readout s.desc s.matrix.transpose (fun j => s.response j 0)
  let kernel := Function.extend enc useSample (fun _ => PMF.pure (fun _ => false))
  have law (real : Bool) :
      quadOrderView aux finish (if real then .honest else .uniformStack) =
        (widthChallengeLaw F κ 3 (some .one) real).bind kernel := by
    change _ = ((mddhSample F κ 2 3 1 (uniformMDDHBase F κ 2 3) real).map enc).bind kernel
    rw [PMF.bind_map]
    rw [show kernel ∘ enc = useSample from funext fun s =>
      (encodeMDDHChallenge_injective F κ .one 2 3 1).extend_apply useSample
        (fun _ => PMF.pure (fun _ => false)) s]
    change _ = (mddhSample F κ 2 3 1 (uniformMDDHBase F κ 2 3) real).bind
      (fun s => readout s.desc s.matrix.transpose (fun j => s.response j 0))
    rw [quadBind_mddhRows]
    unfold quadOrderView
    congr 1
    funext d
    unfold readout quadOrderStackReadout
    rw [PMF.bind_comm]
    apply bind_congr_all
    rintro ⟨earlier, out⟩
    dsimp only
    rw [← quadOrderStackAt_law, PMF.bind_bind]
  exact ⟨kernel, law true, law false⟩

theorem quadOrderAbortProbability_le (F : def_pairing) (κ : ℕ) (d : F.Desc κ) :
    quadOrderAbortProbability F κ d ≤ 1 / ((F.order κ d : ℝ) - 1) := by
  classical
  let R := F.Scalar κ d
  let U := PMF.uniformOfFintype (Matrix (Fin 3) (Fin 3) R)
  let event : Set (Matrix (Fin 3) (Fin 3) R) := {J | J.det = 0}
  have law : (quadRowSample R 3 false).map (fun (A, row) => decide ((quadSimStack A row).det = 0)) =
      U.map (fun J => decide (J.det = 0)) := by
    rw [show quadRowSample R 3 false = (PMF.uniformOfFintype _).bind
      (fun A => (PMF.uniformOfFintype _).map (A, ·)) from rfl]
    simp only [Function.comp_def, ← PMF.bind_pure_comp]
    rw [quadBind_stackUniform, PMF.bind_bind]
    simp only [PMF.pure_bind]
    exact congrArg U.bind (funext fun J =>
      congrArg (fun M : Matrix (Fin 3) (Fin 3) R => PMF.pure (decide (M.det = 0)))
        ((quadStackRowsEquiv R (Fin 3)).apply_symm_apply J))
  unfold quadOrderAbortProbability
  rw [law, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rw [show (fun J : Matrix (Fin 3) (Fin 3) R => decide (J.det = 0)) ⁻¹' {true} = event by
    ext J
    simp [event]]
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  have h := uniformMatrixThree_singular_ratio R
  change ((Finset.univ.filter (fun J : Matrix (Fin 3) (Fin 3) R => J.det = 0)).card : ℝ) /
    Fintype.card (Matrix (Fin 3) (Fin 3) R) ≤ _
  have hcard : 1 ≤ Fintype.card R := Fintype.card_pos
  have hsub : (1 : ℝ≥0) ≤ Fintype.card R := by exact_mod_cast hcard
  have hc : Fintype.card R = F.order κ d := ZMod.card _
  rw [← hc]
  have hreal := NNReal.coe_le_coe.mpr h
  rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub hsub] at hreal
  simpa only [NNReal.coe_natCast, NNReal.coe_one] using hreal

private theorem quadOrderStackAt_eq_hybrid (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (A₀ : Matrix (Fin 2) (Fin 3) (F.Scalar κ d)) (c₀ : Fin 3 → F.Scalar κ d)
    (hn : (quadSimStack A₀ c₀).det ≠ 0) :
    quadOrderStackAt out A₀ c₀ = (quadHybridGivenStack out A₀ c₀ true true).map some := by
  simp only [quadHybridGivenStack, quadOrderStackAt, hn, ↓reduceIte, quadRowSample,
    PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  let R := F.Scalar κ d
  let products := PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) R)
  let row := PMF.uniformOfFintype (QuadStackIndex u v → R)
  let first := PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) R)
  let second := PMF.uniformOfFintype (Matrix (Fin 2) (Fin v) R)
  let r := PMF.uniformOfFintype (Fin 2 → R)
  let W := PMF.uniformOfFintype (Matrix (Fin 3) (QuadStackIndex u v) R)
  let original A₁ A₂ W₀ r₁ r₂ :=
    some (quadResponseView out (def_bracket F .one κ d A₀) (bracketElement F .one κ d ∘ c₀) A₁ A₂ W₀ r₁ r₂)
  let changed B y A₁ A₂ r₁ r₂ :=
    some (quadViewWithStack out A₀ c₀ B y A₁ A₂ (r₁ ᵥ* A₁ + out.z₁) (r₂ ᵥ* A₂ + out.z₂))
  change (first.bind fun A₁ => second.bind fun A₂ => W.bind fun W₀ => r.bind fun r₁ => r.map
      (original A₁ A₂ W₀ r₁)) =
    products.bind (fun B => row.bind fun y => first.bind fun A₁ => r.bind fun r₁ =>
      second.bind fun A₂ => r.map (changed B y A₁ A₂ r₁))
  have reorder : (products.bind fun B => row.bind fun y => first.bind fun A₁ => r.bind fun r₁ =>
      second.bind fun A₂ => r.map (changed B y A₁ A₂ r₁)) =
      first.bind (fun A₁ => second.bind fun A₂ => products.bind fun B => row.bind fun y =>
        r.bind fun r₁ => r.map (changed B y A₁ A₂ r₁)) := by
    simp_rw [PMF.bind_comm row first, PMF.bind_comm products first]
    apply bind_congr_all
    intro A₁
    simp_rw [PMF.bind_comm r second, PMF.bind_comm row second, PMF.bind_comm products second]
  rw [reorder]
  apply bind_congr_all
  intro A₁
  apply bind_congr_all
  intro A₂
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  simp_rw [PMF.bind_comm W r, PMF.bind_comm row r, PMF.bind_comm products r]
  apply bind_congr_all
  intro r₁
  apply bind_congr_all
  intro r₂
  let cross := Sum.elim (quadTensor r₁ out.z₂) (quadTensor (r₁ ᵥ* A₁ + out.z₁) r₂)
  let emit : Matrix (Fin 2) (QuadStackIndex u v) R × (QuadStackIndex u v → R) →
        PMF (Option (def_bits (quadViewLength F κ u v Q))) :=
    fun p => PMF.pure (changed p.1 p.2 A₁ A₂ r₁ r₂)
  have destination : products.bind (fun B => row.bind fun y => PMF.pure (changed B y A₁ A₂ r₁ r₂)) =
      (PMF.uniformOfFintype _).bind emit := by
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    rfl
  rw [destination, ← quadProductRows_uniform A₀ c₀ cross hn, PMF.bind_map]
  apply bind_congr_all
  intro W₀
  exact congrArg (PMF.pure ∘ some)
    (quadResponseView_eq_stack out A₀ c₀ A₁ A₂ W₀ r₁ r₂ hn)

private theorem quadOrder_abort_given (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (finish : Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n) :
    dist ((quadOrderGivenGroup out .uniformStack).bind finish)
      ((quadOrderGivenGroup out .abortSingular).bind finish) ≤ quadOrderAbortProbability F κ d := by
  classical
  have stackEq : ((quadRowSample (F.Scalar κ d) 3 false).bind fun s => quadOrderStackAt out s.1 s.2) =
      quadOrderGivenGroup out .uniformStack := quadOrderStackAt_law out false
  rw [← stackEq]
  simp only [quadOrderGivenGroup, quadOrderGivenUniformStack, PMF.bind_bind]
  let stackLaw := quadRowSample (F.Scalar κ d) 3 false
  let bad := fun pair : Matrix (Fin 2) (Fin 3) (F.Scalar κ d) × (Fin 3 → F.Scalar κ d) =>
    (quadSimStack pair.1 pair.2).det = 0
  let charge := fun pair => if bad pair then (1 : ℝ) else 0
  have hsum := summable_pmf_score (cap := 1) stackLaw charge (fun pair => by by_cases h : bad pair <;> simp [charge, h])
    (fun pair => by by_cases h : bad pair <;> simp [charge, h])
  refine (bind_dist_le_average _ _ _ charge hsum ?_).trans_eq ?_
  · rintro ⟨A₀, c₀⟩ _
    by_cases h : (quadSimStack A₀ c₀).det = 0
    · simpa only [charge, bad, h, ↓reduceIte] using Cslib.Probability.PMF.dist_le_one _ _
    · dsimp [charge, bad]
      rw [ite_eq_right h, ite_eq_right h, quadOrderStackAt_eq_hybrid out A₀ c₀ h, dist_self]
  · unfold quadOrderAbortProbability
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_toReal_eq_sum_ite, tsum_fintype]
    apply Finset.sum_congr rfl
    rintro ⟨A₀, c₀⟩ _
    by_cases h : (quadSimStack A₀ c₀).det = 0 <;> simp [charge, bad, h, stackLaw]

theorem quadOrderView_abort {X : Type}
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n) :
    dist (quadOrderView aux finish .uniformStack) (quadOrderView aux finish .abortSingular) ≤
      quadOrderAbortCharge F κ := by
  let charge (d : F.Desc κ) : ℝ := 1 / ((F.order κ d : ℝ) - 1)
  have order_ge (d : F.Desc κ) : (2 : ℝ) ≤ F.order κ d := by
    exact_mod_cast (F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d)
  have h₀ (d : F.Desc κ) : 0 ≤ charge d := one_div_nonneg.mpr (by linarith [order_ge d])
  have h₁ (d : F.Desc κ) : charge d ≤ 1 := by
    change 1 / ((F.order κ d : ℝ) - 1) ≤ 1
    exact (div_le_one (by linarith [order_ge d])).mpr (by linarith [order_ge d])
  unfold quadOrderView quadOrderAbortCharge groupAverage
  refine bind_dist_le_average _ _ _ charge (summable_pmf_score _ _ h₀ h₁) ?_
  intro d _
  have average := bind_dist_le_average (aux d) _ _ (fun _ => charge d)
      (summable_pmf_score _ _ (fun _ => h₀ d) (fun _ => h₁ d))
      (fun pair _ => (quadOrder_abort_given pair.2 (finish d pair.1)).trans (quadOrderAbortProbability_le F κ d))
  rw [tsum_mul_right, PMF.tsum_toReal, one_mul] at average
  exact average

end Obfuscation.FE1

end
