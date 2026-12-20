module

public import CslibFrontier.Probability.Product
import Mathlib.Logic.Equiv.Set

/-!
Outside Lean: `Cslib.Probability.PMF.uniformOfFintype_map_equiv`,
`Cslib.Probability.PMF.uniformOfFintype_prod`, `Equiv.Set.sumCompl` and
`Equiv.sumArrowEquivProdArrow`.

Restricting the uniform share tape preserves uniformity.
-/

public section

namespace Obfuscation

open Cslib.Probability.PMF (uniformOfFintype)

/-- A uniform finite tuple projects to a uniform tuple at distinct coordinates. -/
theorem sharingUniform_restrict {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A] [Nonempty A] (embed : ι → κ) (h : Function.Injective embed) :
    (uniformOfFintype (κ → A)).map (fun tape i => tape (embed i)) =
      uniformOfFintype (ι → A) := by
  classical
  let R := Set.range embed
  let c : ι ⊕ (Rᶜ : Set κ) ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective embed h) (Equiv.refl _)).trans (Equiv.Set.sumCompl R)
  let reindex : (κ → A) ≃ (ι → A) × ((Rᶜ : Set κ) → A) :=
    (Equiv.arrowCongr c.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have uniform := congrArg (PMF.map Prod.fst)
    (Cslib.Probability.PMF.uniformOfFintype_map_equiv reindex)
  change ((uniformOfFintype (κ → A)).map reindex).map Prod.fst =
    (uniformOfFintype ((ι → A) × ((Rᶜ : Set κ) → A))).map Prod.fst at uniform
  rw [PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind] at uniform
  have lhs : Prod.fst ∘ (reindex : (κ → A) → ((ι → A) × ((Rᶜ : Set κ) → A))) =
      (fun tape i => tape (embed i)) := rfl
  have rhs (a : ι → A) :
      (uniformOfFintype ((Rᶜ : Set κ) → A)).map (Prod.fst ∘ Prod.mk a) = PMF.pure a := by
    apply PMF.map_const
  simp only [lhs, PMF.map_comp, rhs, PMF.bind_pure] at uniform
  exact uniform

end Obfuscation

end
