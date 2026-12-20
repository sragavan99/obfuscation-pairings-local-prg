module

public import Obfuscation.Lib.FE1.QuadOrderLocalCircuits
public import Obfuscation.Defs.FE1.QuadOrderHybrid
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: cslib-frontier's `PMF.uniformOfFintype_map_equiv`,
`PMF.uniformOfFintype_prod`, and Mathlib's PMF bind and map laws.
Checks the exact coins of the three local quadratic comparisons, including
the preservation of the Option abort and the final uniform row shifts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Matrix

variable {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}

private theorem splitSum {α β R X : Type} [Fintype (α ⊕ β → R)]
    [Fintype (α → R)] [Fintype (β → R)] [Nonempty R] (f : (α ⊕ β → R) → PMF X) :
    (PMF.uniformOfFintype _).bind f =
      (PMF.uniformOfFintype (α → R)).bind fun a =>
        (PMF.uniformOfFintype (β → R)).bind fun b => f (Sum.elim a b) := by
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.sumArrowEquivProdArrow α β R).symm,
    ← PMF.uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem curryTape {α β R X : Type} [Fintype (α × β → R)]
    [Fintype (Matrix α β R)] [Nonempty R] [Nonempty (Matrix α β R)]
    (f : (α × β → R) → PMF X) :
    (PMF.uniformOfFintype _).bind f =
      (PMF.uniformOfFintype (Matrix α β R)).bind fun M => f (fun i => M i.1 i.2) := by
  let e : Matrix α β R ≃ (α × β → R) := (Equiv.curry α β R).symm
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  rfl

private theorem bindCongr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x, f x = g x) : p.bind f = p.bind g :=
  congrArg p.bind (funext h)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 512 in
theorem quadOrderResponseOnTape_uniform (out : QuadAuxData (P.Scalar κ d) u v Q a) (b : Bool) :
    ((quadRowSample (P.Scalar κ d) 3 b).bind fun pair =>
      (PMF.uniformOfFintype (QuadResponseTape u v → P.Scalar κ d)).map (quadOrderResponseOnTape out pair.1 pair.2)) =
      quadOrderGivenGroup out (if b then .honest else .uniformStack) := by
  classical
  let R := P.Scalar κ d
  simp only [quadOrderResponseOnTape, ← PMF.bind_pure_comp, Function.comp_def, splitSum,
    curryTape, Sum.elim_inl, Sum.elim_inr]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, quadOrderGivenGroup, quadOrderUniformStack,
      Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  · simp only [↓reduceIte, quadOrderGivenGroup, quadOrderHonest, quadRowSample,
      QuadScheme.encrypt, quadSetupTapeLaw, quadEncTapeLaw, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, ← PMF.bind_pure_comp]
    apply bindCongr
    intro A
    let firstRow := PMF.uniformOfFintype (Fin 2 → R)
    rw [PMF.bind_comm firstRow (PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) R))]
    apply bindCongr
    intro a₁
    rw [PMF.bind_comm firstRow (PMF.uniformOfFintype (Matrix (Fin 2) (Fin v) R))]
    apply bindCongr
    intro a₂
    rw [PMF.bind_comm firstRow (PMF.uniformOfFintype (Matrix (Fin 3) (QuadStackIndex u v) R))]
    apply bindCongr
    intro w₀
    apply bindCongr
    intro r₀
    apply bindCongr
    intro r₁
    apply bindCongr
    intro r₂
    exact congrArg (PMF.pure ∘ some)
      (quadResponseView_real P κ d out ⟨A, a₁, a₂, w₀⟩ ⟨r₀, r₁, r₂⟩)

private theorem exactRowSimulator (out : QuadAuxData (P.Scalar κ d) u v Q a) :
    quadOrderFromPowers out.forms (fun j => bracketElement P .two κ d (quadValue out.z₁ out.z₂ (out.forms j))) =
      quadOrderGivenUniformStack (fun A₀ c₀ => quadHybridGivenStack out A₀ c₀ false false) := by
  classical
  unfold quadOrderFromPowers quadOrderGivenUniformStack
  apply bindCongr
  rintro ⟨A₀, c₀⟩
  by_cases hs : (quadSimStack A₀ c₀).det = 0
  · simp only [hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte, quadHybridGivenStack, quadSimGivenStack, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    apply bindCongr
    intro prod'
    apply bindCongr
    intro y₀
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    have resample (p : Matrix (Fin 2) (Fin u) (P.Scalar κ d) × (Fin u → P.Scalar κ d)) :
        (quadRowSample (P.Scalar κ d) v false).bind (fun q =>
          PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ p.1 q.1 (p.2 + out.z₁) (q.2 + out.z₂)))) =
        (PMF.uniformOfFintype _).bind (fun A₂ => (PMF.uniformOfFintype _).bind fun y₂ =>
          PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ p.1 A₂ (p.2 + out.z₁) y₂))) :=
      quadBind_rowSample_shift out.z₂
        (fun A₂ y₂ => PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ p.1 A₂ (p.2 + out.z₁) y₂))) false
    simp_rw [resample]
    rw [quadBind_rowSample_shift out.z₁
      (fun A₁ y₁ => (PMF.uniformOfFintype _).bind fun A₂ =>
        (PMF.uniformOfFintype _).bind fun y₂ => PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ A₁ A₂ y₁ y₂))) false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply bindCongr
    intro A₁
    rw [PMF.bind_comm]
    rfl

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 512 in
theorem quadOrderFirstOnTape_uniform (out : QuadAuxData (P.Scalar κ d) u v Q a) (b : Bool) :
    ((quadRowSample (P.Scalar κ d) u b).bind fun pair =>
      (PMF.uniformOfFintype (QuadFirstTape u v → P.Scalar κ d)).map (quadOrderFirstOnTape out pair.1 pair.2)) =
      quadOrderGivenGroup out (if b then .abortSingular else .uniformFirstRow) := by
  classical
  let R := P.Scalar κ d
  have hp : quadOrderGivenGroup out (if b then .abortSingular else .uniformFirstRow) =
      quadOrderGivenUniformStack (fun A₀ c₀ => quadHybridGivenStack out A₀ c₀ b true) := by cases b <;> rfl
  rw [hp]
  simp only [quadOrderGivenUniformStack, quadOrderFirstOnTape, quadOrderRowsOnTape,
    ← PMF.bind_pure_comp, Function.comp_def,
    splitSum (α := QuadStackTape u v), splitSum (α := Fin 2 × Fin 3), splitSum (α := Fin 3),
    splitSum (α := Fin 2 × QuadStackIndex u v), splitSum (α := Fin 2 × Fin v) (β := Fin 2),
    curryTape, Sum.elim_inl, Sum.elim_inr]
  rw [show quadRowSample R 3 false = (PMF.uniformOfFintype _).bind (fun A =>
    (PMF.uniformOfFintype _).map (A, ·)) from rfl]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (quadRowSample R u b) (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 3) R))]
  apply bindCongr
  intro A₀
  rw [PMF.bind_comm (quadRowSample R u b) (PMF.uniformOfFintype (Fin 3 → R))]
  apply bindCongr
  intro c₀
  unfold quadOrderStackA₀ quadOrderStackC₀ quadOrderStackProduct quadOrderStackY₀
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hs : (quadSimStack A₀ c₀).det = 0
  · simp only [hs, ↓reduceIte, PMF.bind_const]
  · simp only [hs, ↓reduceIte, quadHybridGivenStack, PMF.bind_bind]
    rw [PMF.bind_comm (quadRowSample R u b) (PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) R))]
    apply bindCongr
    intro prod'
    rw [PMF.bind_comm (quadRowSample R u b) (PMF.uniformOfFintype (QuadStackIndex u v → R))]
    apply bindCongr
    intro y₀
    apply bindCongr
    intro pair
    simp only [quadRowSample, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 512 in
theorem quadOrderSecondOnTape_uniform (out : QuadAuxData (P.Scalar κ d) u v Q a) (b : Bool) :
    ((quadRowSample (P.Scalar κ d) v b).bind fun pair =>
      (PMF.uniformOfFintype (QuadSecondTape u v → P.Scalar κ d)).map (quadOrderSecondOnTape out pair.1 pair.2)) =
      quadOrderGivenGroup out (if b then .uniformFirstRow else .uniformSecondRow) := by
  classical
  let R := P.Scalar κ d
  have hp : quadOrderGivenGroup out (if b then .uniformFirstRow else .uniformSecondRow) =
      quadOrderGivenUniformStack (fun A₀ c₀ => quadHybridGivenStack out A₀ c₀ false b) := by
    cases b
    · exact exactRowSimulator out
    · rfl
  rw [hp]
  simp only [quadOrderGivenUniformStack, quadOrderSecondOnTape, quadOrderRowsOnTape,
    ← PMF.bind_pure_comp, Function.comp_def,
    splitSum (α := QuadStackTape u v), splitSum (α := Fin 2 × Fin 3), splitSum (α := Fin 3),
    splitSum (α := Fin 2 × QuadStackIndex u v), splitSum (α := Fin 2 × Fin u) (β := Fin u),
    curryTape, Sum.elim_inl, Sum.elim_inr]
  rw [show quadRowSample R 3 false = (PMF.uniformOfFintype _).bind (fun A =>
    (PMF.uniformOfFintype _).map (A, ·)) from rfl]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (quadRowSample R v b) (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 3) R))]
  apply bindCongr
  intro A₀
  rw [PMF.bind_comm (quadRowSample R v b) (PMF.uniformOfFintype (Fin 3 → R))]
  apply bindCongr
  intro c₀
  unfold quadOrderStackA₀ quadOrderStackC₀ quadOrderStackProduct quadOrderStackY₀
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hs : (quadSimStack A₀ c₀).det = 0
  · simp only [hs, ↓reduceIte, PMF.bind_const]
  · simp only [hs, ↓reduceIte, quadHybridGivenStack, PMF.bind_bind]
    rw [PMF.bind_comm (quadRowSample R v b) (PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) R))]
    apply bindCongr
    intro prod'
    rw [PMF.bind_comm (quadRowSample R v b) (PMF.uniformOfFintype (QuadStackIndex u v → R))]
    apply bindCongr
    intro y₀
    rw [PMF.bind_comm (quadRowSample R v b) (PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) R))]
    rw [show quadRowSample R u false = (PMF.uniformOfFintype _).bind
      (fun A => (PMF.uniformOfFintype _).map (A, ·)) from rfl]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    apply bindCongr
    intro A₁
    rw [PMF.bind_comm (quadRowSample R v b) (PMF.uniformOfFintype (Fin u → R))]

end Obfuscation.FE1

end
