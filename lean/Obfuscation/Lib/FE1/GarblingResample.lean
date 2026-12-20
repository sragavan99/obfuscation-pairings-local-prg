module

public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Lib.Routing.Incidence
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Logic.Equiv.Set

/-!
Outside Lean: Mathlib's `Equiv.piEquivPiSubtypeProd`, `Equiv.ofInjective`,
`Equiv.piCongrLeft'`, `Equiv.curry`, `PMF.bind_map`, `PMF.bind_comm`, and
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_map_equiv`,
`uniformOfFintype_prod`).

Checks the independent redraw of the two inactive label words in
lem:exp-garbling-hybrid.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability.PMF ExpGarbling Routing

private theorem splitUniform_tapes {ι η α β : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype α]
    [Nonempty α] (e : η ↪ ι) (run : (ι → α) → (η → α) → PMF β)
    (ignores : ∀ a b, (∀ j, j ∉ Set.range e → a j = b j) → ∀ y, run a y = run b y) :
    (uniformOfFintype (ι → α)).bind (fun tape => run tape (tape ∘ e)) =
      (uniformOfFintype (ι → α)).bind (fun tape => (uniformOfFintype (η → α)).bind (run tape)) := by
  classical
  let sel := Equiv.ofInjective e e.injective
  let outside := {j : ι // j ∉ Set.range e} → α
  let parts : (ι → α) ≃ (η → α) × outside :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => α)).trans
      ((Equiv.piCongrLeft' (fun _ => α) sel.symm).prodCongr (Equiv.refl outside))
  have selected (a : ι → α) : (parts a).1 = a ∘ e := by
    funext i
    change (Equiv.piCongrLeft' (fun _ => α) sel.symm _ i) = _
    simp [Equiv.piCongrLeft', sel]
  have notSelected (a : ι → α) (j : ι) (hj : j ∉ Set.range e) :
      (parts a).2 ⟨j, hj⟩ = a j := rfl
  let dummy := fun _ : η => Classical.choice (inferInstance : Nonempty α)
  have irrelevant (inside : η → α) (rest : outside) (y : η → α) :
      run (parts.symm (inside, rest)) y = run (parts.symm (dummy, rest)) y := by
    apply ignores
    intro j hj
    rw [← notSelected (parts.symm (inside, rest)) j hj, ← notSelected (parts.symm (dummy, rest)) j hj]
    simp only [Equiv.apply_symm_apply]
  have inside_eq (w : η → α) (rest : outside) : parts.symm (w, rest) ∘ e = w := by
    rw [← selected, Equiv.apply_symm_apply]
  let _ : Fintype {j : ι // j ∉ Set.range e} := Fintype.ofFinite _
  conv_lhs => rw [← uniformOfFintype_map_equiv parts.symm, PMF.bind_map, ← uniformOfFintype_prod]
  conv_rhs => rw [← uniformOfFintype_map_equiv parts.symm, PMF.bind_map, ← uniformOfFintype_prod]
  simp only [PMF.bind_bind, PMF.bind_map]
  change ((uniformOfFintype (η → α)).bind fun a => (uniformOfFintype outside).bind fun r =>
    run (parts.symm (a, r)) (parts.symm (a, r) ∘ e)) =
    (uniformOfFintype (η → α)).bind (fun a => (uniformOfFintype outside).bind fun r =>
      (uniformOfFintype (η → α)).bind (run (parts.symm (a, r))))
  have fixed (a : η → α) (r : outside) := funext (irrelevant a r)
  simp only [inside_eq, fixed, PMF.bind_const]
  exact PMF.bind_comm _ _ _

/-- Address of the two raw words in the inactive label of a wire of known value. -/
@[expose] def inactiveTapeIndex {ellP : ℕ} (value : Bool) (word : Fin 2) (bit : Fin ellP) :
    Fin (wireCoinWidth ellP) := labelCoinIndex (!value) word bit

private theorem inactiveTapeIndex_injective {ellP : ℕ} (value : Bool) :
    Function.Injective (fun pair : Fin 2 × Fin ellP => inactiveTapeIndex value pair.1 pair.2) := by
  intro a b h
  unfold inactiveTapeIndex labelCoinIndex at h
  have inner := finProdFinEquiv.injective (Fin.castSucc_injective _ h)
  have row := finProdFinEquiv.injective (congrArg Prod.fst inner)
  exact Prod.ext (congrArg Prod.snd row) (congrArg (fun p : Fin (2 * 2) × Fin ellP => p.2) inner)

/-- Coin tapes that agree away from the inactive words give the same fixed-advice readout. -/
@[expose] def AgreeOutsideInactive {q ellP : ℕ} (u : Position q) (value : Bool)
    (a b : WireCoins q ellP) : Prop :=
  ∀ v bit, (v ≠ u ∨ bit ∉ Set.range (fun pair : Fin 2 × Fin ellP =>
    inactiveTapeIndex value pair.1 pair.2)) → a v bit = b v bit

/-- Reuse the wire tape for everything else, and draw the two inactive words independently. -/
theorem garblingWordLaw_redrawInactive {q ellP : ℕ} (u : Position q) (value : Bool) {α : Type}
    (run : WireCoins q ellP → (Fin 2 → def_bits ellP) → PMF α)
    (ignores : ∀ a b, AgreeOutsideInactive u value a b → ∀ y, run a y = run b y) :
    (garblingWordLaw q (wireCoinWidth ellP)).bind (fun coins =>
      run coins (fun word bit => coins u (inactiveTapeIndex value word bit))) =
    (garblingWordLaw q (wireCoinWidth ellP)).bind (fun coins =>
      (uniformOfFintype (Fin 2 → def_bits ellP)).bind (run coins)) := by
  classical
  let e : Fin 2 × Fin ellP ↪ Fin (D q * siteCount q) × Fin (wireCoinWidth ellP) :=
    ⟨fun pair => (u.number, inactiveTapeIndex value pair.1 pair.2),
      fun _ _ h => inactiveTapeIndex_injective value (congrArg Prod.snd h)⟩
  let tapes := Equiv.curry (Fin (D q * siteCount q)) (Fin (wireCoinWidth ellP)) Bool
  let words := Equiv.curry (Fin 2) (Fin ellP) Bool
  let read := fun (tape : Fin (D q * siteCount q) × Fin (wireCoinWidth ellP) → Bool) (v : Position q) bit =>
    tape (v.number, bit)
  have hignore (a b : Fin (D q * siteCount q) × Fin (wireCoinWidth ellP) → Bool)
      (h : ∀ j, j ∉ Set.range e → a j = b j) (y : Fin 2 × Fin ellP → Bool) :
      run (read a) (words y) = run (read b) (words y) := by
    apply ignores
    intro v bit outside
    apply h _
    rintro ⟨pair, eq⟩
    have pos : u = v := Position.number_injective (congrArg Prod.fst eq)
    have coord : inactiveTapeIndex value pair.1 pair.2 = bit := congrArg Prod.snd eq
    exact outside.elim (fun ne => ne pos.symm) (fun notIn => notIn ⟨pair, coord⟩)
  have redraw := splitUniform_tapes e (fun tape y => run (read tape) (words y)) hignore
  unfold garblingWordLaw
  simp only [PMF.bind_map]
  conv_lhs => rw [← uniformOfFintype_map_equiv tapes, PMF.bind_map]
  conv_rhs => rw [← uniformOfFintype_map_equiv tapes, PMF.bind_map]
  change ((uniformOfFintype (Fin (D q * siteCount q) × Fin (wireCoinWidth ellP) → Bool)).bind
    fun tape => run (read tape) (words (tape ∘ e))) =
      (uniformOfFintype (Fin (D q * siteCount q) × Fin (wireCoinWidth ellP) → Bool)).bind
        (fun tape => (uniformOfFintype (Fin 2 → def_bits ellP)).bind (run (read tape)))
  rw [redraw]
  refine congrArg ((uniformOfFintype (Fin (D q * siteCount q) × Fin (wireCoinWidth ellP) → Bool)).bind)
    (funext fun tape => ?_)
  rw [← uniformOfFintype_map_equiv words, PMF.bind_map]
  rfl

end Obfuscation.FE1

end
