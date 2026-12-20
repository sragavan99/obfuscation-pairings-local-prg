module

public import Obfuscation.Defs.FE1.QuadOrderHybrid
import Obfuscation.Lib.TrackC.QuadHybridLaws

/-!
Outside Lean: Mathlib's `Function.Injective.extend_apply`, `PMF.bind_bind`,
`PMF.bind_comm`, `PMF.bind_map`, and `PMF.map_bind`.

Checks the conditional row laws and the common-kernel comparison form of
the last two quadratic changes in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Matrix

variable {F : def_pairing} {κ u v Q a n : ℕ} {d : F.Desc κ}

private theorem bind_congr_all {α β : Type} (law : PMF α) (f g : α → PMF β)
    (h : ∀ input, f input = g input) : law.bind f = law.bind g :=
  congrArg law.bind (funext h)

/-- The same readout of the transposed base matrix and response row in both worlds. -/
theorem widthComparison_rows {w : ℕ} (side : Option SourceSide)
    (run : (d : F.Desc κ) → Matrix (Fin 2) (Fin w) (F.Scalar κ d) →
      (Fin w → F.Scalar κ d) → BitLaw n) (view : Bool → BitLaw n)
    (hview : ∀ real, view real = (F.setup κ).bind fun d =>
      (quadRowSample (F.Scalar κ d) w real).bind fun pair => run d pair.1 pair.2) :
    WidthComparison F κ w side (view true) (view false) := by
  let encode : MDDHChallenge F κ 2 w 1 → def_bits (widthChallengeLength F κ w side) :=
    match side with
    | none => encodeBilateralChallenge F κ 2 w 1
    | some s => encodeMDDHChallenge F κ s 2 w 1
  have injective : Function.Injective encode := by
    cases side with
    | none => exact encodeBilateralChallenge_injective F κ 2 w 1
    | some s => exact encodeMDDHChallenge_injective F κ s 2 w 1
  let useSample : MDDHChallenge F κ 2 w 1 → BitLaw n :=
    fun s => run s.desc s.matrix.transpose (fun j => s.response j 0)
  let kernel := Function.extend encode useSample (fun _ => PMF.pure (fun _ => false))
  have view_eq (real : Bool) : view real = (widthChallengeLaw F κ w side real).bind kernel := by
    have challenge_eq :
        widthChallengeLaw F κ w side real =
          (mddhSample F κ 2 w 1 (uniformMDDHBase F κ 2 w) real).map encode := by
      cases side <;> rfl
    rw [challenge_eq, PMF.bind_map,
      show kernel ∘ encode = useSample from funext fun s =>
        injective.extend_apply useSample (fun _ => PMF.pure (fun _ => false)) s]
    exact (hview real).trans (quadBind_mddhRows F κ w real run).symm
  exact ⟨kernel, view_eq true, view_eq false⟩

private def quadOrderRowsAt (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (A₀ : Matrix (Fin 2) (Fin 3) (F.Scalar κ d)) (c₀ : Fin 3 → F.Scalar κ d)
    (first : PMF (Matrix (Fin 2) (Fin u) (F.Scalar κ d) × (Fin u → F.Scalar κ d)))
    (second : PMF (Matrix (Fin 2) (Fin v) (F.Scalar κ d) × (Fin v → F.Scalar κ d))) :
    BitLaw (quadViewLength F κ u v Q) :=
  (PMF.uniformOfFintype _).bind fun prod' =>
    (PMF.uniformOfFintype _).bind fun y₀ =>
      first.bind fun p =>
        second.map fun q => quadViewWithStack out A₀ c₀ prod' y₀ p.1 q.1
          (p.2 + out.z₁) (q.2 + out.z₂)

private def quadOrderRows (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (first : PMF (Matrix (Fin 2) (Fin u) (F.Scalar κ d) × (Fin u → F.Scalar κ d)))
    (second : PMF (Matrix (Fin 2) (Fin v) (F.Scalar κ d) × (Fin v → F.Scalar κ d))) :
    PMF (Option (def_bits (quadViewLength F κ u v Q))) :=
  quadOrderGivenUniformStack fun A₀ c₀ => quadOrderRowsAt out A₀ c₀ first second

private theorem quadOrderRows_given (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (realFirst realSecond : Bool) :
    quadOrderRows out (quadRowSample (F.Scalar κ d) u realFirst) (quadRowSample _ v realSecond) =
      quadOrderGivenUniformStack (fun A₀ c₀ => quadHybridGivenStack out A₀ c₀ realFirst realSecond) := by
  unfold quadOrderRows quadOrderGivenUniformStack
  apply bind_congr_all
  rintro ⟨A₀, c₀⟩
  by_cases h : (quadSimStack A₀ c₀).det = 0
  · simp [h]
  · simp [h, quadOrderRowsAt, quadHybridGivenStack]

private theorem quadOrderRows_uniformSecond (out : QuadAuxData (F.Scalar κ d) u v Q a) :
    quadOrderRows out (quadRowSample (F.Scalar κ d) u false) (quadRowSample _ v false) =
      quadOrderGivenGroup out .uniformSecondRow := by
  simp only [quadOrderRows, quadOrderGivenGroup, quadOrderFromPowers, quadOrderGivenUniformStack]
  apply bind_congr_all
  rintro ⟨A₀, c₀⟩
  by_cases h : (quadSimStack A₀ c₀).det = 0
  · simp [h]
  · simp only [h, ↓reduceIte, quadOrderRowsAt, quadSimGivenStack, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    apply bind_congr_all
    intro prod'
    apply bind_congr_all
    intro y₀
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    have resample (p : Matrix (Fin 2) (Fin u) (F.Scalar κ d) × (Fin u → F.Scalar κ d)) :
        (quadRowSample (F.Scalar κ d) v false).bind (fun q =>
          PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ p.1 q.1 (p.2 + out.z₁) (q.2 + out.z₂)))) =
        (PMF.uniformOfFintype _).bind (fun A₂ => (PMF.uniformOfFintype _).bind fun y₂ =>
          PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ p.1 A₂ (p.2 + out.z₁) y₂))) :=
      quadBind_rowSample_shift out.z₂
        (fun A₂ y₂ => PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ p.1 A₂ (p.2 + out.z₁) y₂))) false
    simp_rw [resample]
    rw [quadBind_rowSample_shift out.z₁
      (fun A₁ y₁ => (PMF.uniformOfFintype _).bind fun A₂ =>
        (PMF.uniformOfFintype _).bind fun y₂ =>
          PMF.pure (some (quadViewWithStack out A₀ c₀ prod' y₀ A₁ A₂ y₁ y₂))) false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_congr_all
    intro A₁
    rw [PMF.bind_comm]
    rfl

private def quadOrderRowsFor (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (first : Matrix (Fin 2) (Fin u) (F.Scalar κ d) × (Fin u → F.Scalar κ d))
    (second : Matrix (Fin 2) (Fin v) (F.Scalar κ d) × (Fin v → F.Scalar κ d)) :
    PMF (Option (def_bits (quadViewLength F κ u v Q))) :=
  quadOrderRows out (PMF.pure first) (PMF.pure second)

private theorem quadOrderRows_bind (out : QuadAuxData (F.Scalar κ d) u v Q a)
    (first : PMF (Matrix (Fin 2) (Fin u) (F.Scalar κ d) × (Fin u → F.Scalar κ d)))
    (second : PMF (Matrix (Fin 2) (Fin v) (F.Scalar κ d) × (Fin v → F.Scalar κ d))) :
    quadOrderRows out first second = first.bind fun p => second.bind fun q => quadOrderRowsFor out p q := by
  let stackLaw := quadRowSample (F.Scalar κ d) 3 false
  let branch := fun p q (stack : Matrix (Fin 2) (Fin 3) (F.Scalar κ d) × (Fin 3 → F.Scalar κ d)) =>
    if (quadSimStack stack.1 stack.2).det = 0 then PMF.pure none
    else (quadOrderRowsAt out stack.1 stack.2 (PMF.pure p) (PMF.pure q)).map some
  have unpack (p q) : quadOrderRowsFor out p q = stackLaw.bind (branch p q) := rfl
  simp only [unpack]
  have exchange : (first.bind fun p => second.bind fun q => stackLaw.bind (branch p q)) =
      stackLaw.bind (fun stack => first.bind fun p => second.bind fun q => branch p q stack) := by
    calc
      _ = first.bind (fun p => stackLaw.bind fun stack => second.bind fun q => branch p q stack) :=
        bind_congr_all _ _ _ (fun p => PMF.bind_comm second stackLaw (branch p))
      _ = _ := PMF.bind_comm first stackLaw _
  rw [exchange]
  unfold quadOrderRows quadOrderGivenUniformStack
  apply bind_congr_all
  rintro ⟨A₀, c₀⟩
  dsimp only [branch]
  by_cases h : (quadSimStack A₀ c₀).det = 0
  · simp [h, PMF.bind_const]
  · simp only [h, ↓reduceIte, quadOrderRowsAt, PMF.pure_bind, Function.comp_def, ← PMF.bind_pure_comp]
    simp only [PMF.bind_bind, PMF.pure_bind]
    let products := PMF.uniformOfFintype (Matrix (Fin 2) (QuadStackIndex u v) (F.Scalar κ d))
    let stackRow := PMF.uniformOfFintype (QuadStackIndex u v → F.Scalar κ d)
    let emit B y (p : Matrix (Fin 2) (Fin u) (F.Scalar κ d) × (Fin u → F.Scalar κ d))
        (q : Matrix (Fin 2) (Fin v) (F.Scalar κ d) × (Fin v → F.Scalar κ d)) :=
      PMF.pure (some (quadViewWithStack out A₀ c₀ B y p.1 q.1 (p.2 + out.z₁) (q.2 + out.z₂)))
    change (products.bind fun B => stackRow.bind fun y => first.bind fun p => second.bind fun q => emit B y p q) =
      first.bind (fun p => second.bind fun q => products.bind fun B => stackRow.bind fun y => emit B y p q)
    calc
      _ = products.bind (fun B => first.bind fun p => second.bind fun q => stackRow.bind fun y => emit B y p q) :=
        bind_congr_all _ _ _ fun B => by
          rw [PMF.bind_comm stackRow first]
          exact bind_congr_all _ _ _ fun p => PMF.bind_comm stackRow second _
      _ = _ := by
        rw [PMF.bind_comm products first]
        exact bind_congr_all _ _ _ fun p => PMF.bind_comm products second _

theorem quadOrderView_first {X : Type}
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n) :
    WidthComparison F κ u none (quadOrderView aux finish .abortSingular)
      (quadOrderView aux finish .uniformFirstRow) := by
  let run (d : F.Desc κ) (A : Matrix (Fin 2) (Fin u) (F.Scalar κ d)) (row : Fin u → F.Scalar κ d) :=
    (aux d).bind fun pair =>
      (quadRowSample (F.Scalar κ d) v true).bind fun q =>
        (quadOrderRowsFor pair.2 (A, row) q).bind (finish d pair.1)
  refine widthComparison_rows none run
    (fun real => quadOrderView aux finish (if real then .abortSingular else .uniformFirstRow)) ?_
  intro real
  simp only [quadOrderView, run]
  apply bind_congr_all
  intro d
  rw [PMF.bind_comm (quadRowSample (F.Scalar κ d) u real)]
  apply bind_congr_all
  intro pair
  have law : quadOrderGivenGroup pair.2 (if real then .abortSingular else .uniformFirstRow) =
      quadOrderRows pair.2 (quadRowSample (F.Scalar κ d) u real) (quadRowSample _ v true) := by
    cases real <;> exact (quadOrderRows_given _ _ _).symm
  rw [law, quadOrderRows_bind, PMF.bind_bind]
  apply bind_congr_all
  intro p
  rw [PMF.bind_bind]

theorem quadOrderView_second {X : Type}
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n) :
    WidthComparison F κ v (some .two) (quadOrderView aux finish .uniformFirstRow)
      (quadOrderView aux finish .uniformSecondRow) := by
  let run (d : F.Desc κ) (A : Matrix (Fin 2) (Fin v) (F.Scalar κ d)) (row : Fin v → F.Scalar κ d) :=
    (aux d).bind fun pair =>
      (quadRowSample (F.Scalar κ d) u false).bind fun p =>
        (quadOrderRowsFor pair.2 p (A, row)).bind (finish d pair.1)
  refine widthComparison_rows (some .two) run
    (fun real => quadOrderView aux finish (if real then .uniformFirstRow else .uniformSecondRow)) ?_
  intro real
  simp only [quadOrderView, run]
  apply bind_congr_all
  intro d
  rw [PMF.bind_comm (quadRowSample (F.Scalar κ d) v real)]
  apply bind_congr_all
  intro pair
  have law : quadOrderGivenGroup pair.2 (if real then .uniformFirstRow else .uniformSecondRow) =
      quadOrderRows pair.2 (quadRowSample (F.Scalar κ d) u false) (quadRowSample _ v real) := by
    cases real
    · exact (quadOrderRows_uniformSecond _).symm
    · exact (quadOrderRows_given _ _ _).symm
  rw [law, quadOrderRows_bind, PMF.bind_comm, PMF.bind_bind]
  apply bind_congr_all
  intro q
  rw [PMF.bind_bind]

end Obfuscation.FE1

end
