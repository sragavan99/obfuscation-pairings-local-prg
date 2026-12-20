module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderQuadLinks
import Obfuscation.Lib.FE1.OrderQuadRows
import CslibFrontier.Probability.Product

/-!
Outside Lean: `CslibFrontier.Probability.Product` (`bind_pi_update`),
and Mathlib's `PMF.bind_map`, `PMF.bind_bind`, and `PMF.bind_const`.

Checks the factorization of the quadratic native view into its description,
auxiliary law, current instance and readout, and applies its quadratic
comparisons and abort bound in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

private abbrev OrderQuadInput (P : PublicPlan C I) (t : Fin C.levels)
    (d : C.pairing.Desc (C.groupIndex I)) (n : ℕ) :=
  (Option (P.CompleteLevelWord t) → BitLaw n) ×
    QuadAuxData (C.pairing.Scalar (C.groupIndex I) d) (P.firstWidth t) (P.secondWidth t) (P.columns t) 0

private def emptyQuadInput (P : PublicPlan C I) (t : Fin C.levels)
    (d : C.pairing.Desc (C.groupIndex I)) (n : ℕ) : OrderQuadInput P t d n :=
  ⟨fun _ => PMF.pure (fun _ => false), ⟨Fin.elim0, 0, 0, 0⟩⟩

private def packQuadInput {P : PublicPlan C I} {S : SetupPlan C I o}
    (H : OrderHonestState S) {t : Fin C.levels} {d : C.pairing.Desc (C.groupIndex I)}
    (hplan : S.plan = P) (hdesc : S.groups t = d) : OrderQuadInput P t d n := by
  subst P
  subst d
  exact ⟨H.finishOrderLevel t, H.quadData t⟩

private theorem packQuadInput_apply {P : PublicPlan C I} {S : SetupPlan C I o}
    (H : OrderHonestState S) {t : Fin C.levels} {d : C.pairing.Desc (C.groupIndex I)}
    (hplan : S.plan = P) (hdesc : S.groups t = d) (phase : QuadOrderPhase) :
    let pack : OrderQuadInput P t d n := packQuadInput H hplan hdesc
    (quadOrderGivenGroup pack.2 phase).bind pack.1 =
      (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t) := by
  subst P
  subst d
  rfl

private def orderQuadInputAt (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (wirings : C.CompiledWirings I) (t : Fin C.levels)
    (d : C.pairing.Desc (C.groupIndex I)) (groups : C.LevelDescriptions I) :
    PMF (OrderQuadInput (publicPlan C I (C.rows I wirings) hasRoot) t d n) := by
  classical
  exact if hdesc : groups t = d then
    match hS : prepareSetupFromPublic C I o f hasRoot wirings groups with
    | none => PMF.pure (emptyQuadInput _ t d n)
    | some S =>
      let shape := prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS
      (S.orderState x true).map (fun ready => ready.elim (emptyQuadInput _ t d n)
        (fun H => packQuadInput H shape.1 ((congrFun shape.2 t).trans hdesc)))
  else PMF.pure (emptyQuadInput _ t d n)

private theorem orderQuadInputAt_apply
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (wirings : C.CompiledWirings I) (t : Fin C.levels)
    (groups : C.LevelDescriptions I) (phase : QuadOrderPhase) :
    ((orderQuadInputAt (n := n) f x hasRoot wirings t (groups t) groups).bind fun input =>
      (quadOrderGivenGroup input.2 phase).bind input.1) =
    (prepareSetupFromPublic C I o f hasRoot wirings groups).elim (PMF.pure (fun _ => false)) fun S =>
      (S.orderState x true).bind fun ready =>
        ready.elim (PMF.pure fun _ => false) fun H =>
          (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t) := by
  classical
  unfold orderQuadInputAt
  rw [dite_eq_left (rfl : groups t = groups t)]
  split
  · rename_i hS
    simp [emptyQuadInput, hS]
  · rename_i S hS
    simp only [PMF.bind_map, Function.comp_def, hS, Option.elim_some]
    congr 1
    funext ready
    cases ready with
    | none => simp [emptyQuadInput]
    | some H =>
      exact packQuadInput_apply H (prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS).1
        ((congrFun (prepareSetupFromPublic_plan_groups f hasRoot wirings groups S hS).2 t).trans rfl) phase

theorem orderQuadViewGiven_links (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (t : Fin C.levels) :
    let P := publicPlan C I (C.rows I wirings) hasRoot
    QuadOrderLinks C.pairing (C.groupIndex I) (P.firstWidth t) (P.secondWidth t) (P.columns t)
      (orderQuadViewGiven (n := n) f x hasRoot indices t) := by
  classical
  let P := publicPlan C I (C.rows I wirings) hasRoot
  let D := C.pairing.Desc (C.groupIndex I)
  let μ := C.pairing.setup (C.groupIndex I)
  let : Finite D := Finite.of_injective (C.pairing.encodeDesc _) (C.pairing.format _).encodeDesc_injective
  let aux := fun d =>
    (PMF.pi (Function.update (fun _ : Fin C.levels => μ) t (PMF.pure d))).bind
      (orderQuadInputAt (n := n) f x hasRoot wirings t d)
  let finish := fun (_ : D) (run : Option (P.CompleteLevelWord t) → BitLaw n) => run
  have factor (phase : QuadOrderPhase) :
      orderQuadViewGiven (n := n) f x hasRoot indices t phase = quadOrderView aux finish phase := by
    unfold quadOrderView aux finish
    simp only [PMF.bind_bind]
    change _ = μ.bind (fun d => (PMF.pi (Function.update (fun _ : Fin C.levels => μ) t
      (PMF.pure d))).bind _)
    rw [PMF.bind_pi_update (fun _ : Fin C.levels => μ) t (fun d groups =>
      (orderQuadInputAt (n := n) f x hasRoot wirings t d groups).bind (fun input =>
        (quadOrderGivenGroup input.2 phase).bind input.1))]
    unfold orderQuadViewGiven orderWithHonestState orderSetupGivenIndices orderDescriptionLaw independentLevelGroups
    simp only [PMF.bind_map, Function.comp_def, hwirings, Option.bind_some]
    congr 1
    funext groups
    exact (orderQuadInputAt_apply f x hasRoot wirings t groups phase).symm
  refine ⟨⟨_, 0, aux, finish, factor⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [factor] using quadOrderView_stack aux finish
  · exact fun d _ => quadOrderAbortProbability_le C.pairing (C.groupIndex I) d
  · simpa only [factor] using quadOrderView_abort aux finish
  · simpa only [factor] using quadOrderView_first aux finish
  · simpa only [factor] using quadOrderView_second aux finish

end Obfuscation.FE1

end
