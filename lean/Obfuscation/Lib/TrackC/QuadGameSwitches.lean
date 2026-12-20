module

public import Obfuscation.Lib.TrackC.QuadGameViews

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability
open scoped Matrix NNReal

private theorem quadBind_congr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x, f x = g x) : p.bind f = p.bind g :=
  congrArg p.bind (funext h)

private theorem quadBindUniformSum {α β R O : Type} [Fintype (α ⊕ β → R)]
    [Fintype (α → R)] [Fintype (β → R)] [Nonempty R] (f : (α ⊕ β → R) → PMF O) :
    (PMF.uniformOfFintype _).bind f =
      (PMF.uniformOfFintype (α → R)).bind fun a =>
        (PMF.uniformOfFintype (β → R)).bind fun b => f (Sum.elim a b) := by
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.sumArrowEquivProdArrow α β R).symm,
    ← PMF.uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem quadBindUniformMatrix {α β R O : Type} [Fintype (α × β → R)]
    [Fintype (Matrix α β R)] [Nonempty R] [Nonempty (Matrix α β R)]
    (f : (α × β → R) → PMF O) :
    (PMF.uniformOfFintype _).bind f =
      (PMF.uniformOfFintype (Matrix α β R)).bind fun M => f (fun i => M i.1 i.2) := by
  let e : Matrix α β R ≃ (α × β → R) := (Equiv.curry α β R).symm
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  rfl

private theorem quadFixedCoinLaw_rows {P : def_pairing} {κ w o : ℕ} {Ω ι : Type} [Fintype ι]
    [DecidableEq ι] (coins : PMF Ω)
    (f : (d : P.Desc κ) → Ω → Matrix (Fin 2) (Fin w) (P.Scalar κ d) → (Fin w → P.Scalar κ d) →
      (ι → P.Scalar κ d) → def_bits o) (real : Bool) :
    quadFixedCoinLaw coins (fun X ω tape => f X.desc ω X.matrix.transpose
      (fun j => X.response j 0) tape) real =
    (P.setup κ).bind fun d => coins.bind fun ω =>
      (quadRowSample (P.Scalar κ d) w real).bind fun pair =>
        (PMF.uniformOfFintype _).map (f d ω pair.1 pair.2) := by
  rw [quadFixedCoinLaw_exact, quadBind_mddhRows P κ w real
    (fun d A row => coins.bind fun ω => (PMF.uniformOfFintype _).map (f d ω A row))]
  exact quadBind_congr _ _ _ fun d => PMF.bind_comm _ _ _

set_option maxHeartbeats 1800000 in
theorem quadResponse_fixedCoin_correct {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) (real : Bool) :
    quadFixedCoinLaw coins (fun X ω tape => quadResponseOutput (aux.output X.desc ω)
      X.matrix.transpose (fun j => X.response j 0) tape) real = quadResponseLaw coins aux real := by
  classical
  rw [quadFixedCoinLaw_rows coins (fun d ω A row => quadResponseOutput (aux.output d ω) A row) real]
  simp only [quadResponseLaw, quadResponseOutput, ← PMF.bind_pure_comp, Function.comp_def]
  refine quadBind_congr _ _ _ fun d => quadBind_congr _ _ _ fun ω =>
    quadBind_congr _ _ _ fun _ => ?_
  simp only [quadBindUniformSum, quadBindUniformMatrix, Sum.elim_inl, Sum.elim_inr]

set_option maxHeartbeats 1800000 in
theorem quadFirst_fixedCoin_correct {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) (real : Bool) :
    quadFixedCoinLaw coins (fun X ω tape => quadFirstOutput (aux.output X.desc ω)
      X.matrix.transpose (fun j => X.response j 0) tape) real = quadHybridLaw coins aux real true := by
  classical
  rw [quadFixedCoinLaw_rows coins (fun d ω A row => quadFirstOutput (aux.output d ω) A row) real]
  simp only [quadHybridLaw, quadFirstOutput_eq, ← PMF.bind_pure_comp, Function.comp_def]
  refine quadBind_congr _ _ _ fun d => quadBind_congr _ _ _ fun ω => ?_
  simp only [quadBindUniformSum (α := QuadStackTape u v),
    quadBindUniformSum (α := Fin 2 × Fin 3), quadBindUniformSum (α := Fin 3),
    quadBindUniformSum (α := Fin 2 × QuadStackIndex u v),
    quadBindUniformSum (α := Fin 2 × Fin v) (β := Fin 2),
    quadBindUniformMatrix, Sum.elim_inl, Sum.elim_inr]
  let R := P.Scalar κ d
  let adv := quadRowSample R u real
  rw [PMF.bind_comm (quadRowSample (P.Scalar κ d) _ real) (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 3) (P.Scalar κ d)))]
  refine quadBind_congr _ _ _ fun a₀ => ?_
  rw [PMF.bind_comm adv (PMF.uniformOfFintype (Fin 3 → R))]
  refine quadBind_congr _ _ _ fun c₀ => ?_
  by_cases hJ : (quadSimStack a₀ c₀).det = 0
  · simp only [quadHybridGivenStack, hJ, ↓reduceIte, PMF.bind_const, PMF.pure_bind]
  · simp only [quadHybridGivenStack, hJ, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    rw [PMF.bind_comm adv (PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) R))]
    refine quadBind_congr _ _ _ fun prod' => ?_
    rw [PMF.bind_comm adv (PMF.uniformOfFintype (QuadStackIndex u v → R))]
    refine quadBind_congr _ _ _ fun y₀ => quadBind_congr _ _ _ fun first => ?_
    simp only [quadRowSample, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]

set_option maxHeartbeats 1800000 in
theorem quadSecond_fixedCoin_correct {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω) (real : Bool) :
    quadFixedCoinLaw coins (fun X ω tape => quadSecondOutput (aux.output X.desc ω)
      X.matrix.transpose (fun j => X.response j 0) tape) real = quadHybridLaw coins aux false real := by
  classical
  rw [quadFixedCoinLaw_rows coins (fun d ω A row => quadSecondOutput (aux.output d ω) A row) real]
  simp only [quadHybridLaw, quadSecondOutput_eq, ← PMF.bind_pure_comp, Function.comp_def]
  refine quadBind_congr _ _ _ fun d => quadBind_congr _ _ _ fun ω => ?_
  simp only [quadBindUniformSum (α := QuadStackTape u v),
    quadBindUniformSum (α := Fin 2 × Fin 3), quadBindUniformSum (α := Fin 3),
    quadBindUniformSum (α := Fin 2 × QuadStackIndex u v),
    quadBindUniformSum (α := Fin 2 × Fin u) (β := Fin u),
    quadBindUniformMatrix, Sum.elim_inl, Sum.elim_inr]
  let R := P.Scalar κ d
  let adv := quadRowSample R v real
  rw [PMF.bind_comm (quadRowSample (P.Scalar κ d) _ real) (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 3) (P.Scalar κ d)))]
  refine quadBind_congr _ _ _ fun a₀ => ?_
  rw [PMF.bind_comm adv (PMF.uniformOfFintype (Fin 3 → R))]
  refine quadBind_congr _ _ _ fun c₀ => ?_
  by_cases hJ : (quadSimStack a₀ c₀).det = 0
  · simp only [quadHybridGivenStack, hJ, ↓reduceIte, PMF.bind_const, PMF.pure_bind]
  · simp only [quadHybridGivenStack, hJ, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    rw [PMF.bind_comm adv (PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) R))]
    refine quadBind_congr _ _ _ fun prod' => ?_
    rw [PMF.bind_comm adv (PMF.uniformOfFintype (QuadStackIndex u v → R))]
    refine quadBind_congr _ _ _ fun y₀ => ?_
    rw [PMF.bind_comm adv (PMF.uniformOfFintype (Matrix (Fin 2) (Fin u) R))]
    rw [show quadRowSample R u false = (PMF.uniformOfFintype _).bind
      (fun A => (PMF.uniformOfFintype _).map (A, ·)) from rfl]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine quadBind_congr _ _ _ fun a₁ => ?_
    rw [PMF.bind_comm adv (PMF.uniformOfFintype (Fin u → R))]

end Obfuscation

end
