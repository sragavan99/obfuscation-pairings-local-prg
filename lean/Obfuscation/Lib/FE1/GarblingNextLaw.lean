module

public import Obfuscation.Lib.FE1.GarblingWordChange
public import Obfuscation.Lib.FE1.GarblingNextScalar
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform`
(`uniformOfFintype_map_equiv`, `uniformOfFintype_pi_map_comp_embedding`),
cslib's `uniformOfFintype_prod`, and Mathlib's `Equiv.sumArrowEquivProdArrow`,
`Equiv.addLeft`, `PMF.bind_comm`, and PMF map and bind laws.

Checks that a random challenge advances the garbling prefix by one wire.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability.PMF ExpGarbling Routing

private theorem uniform_shiftedCoordinates {ι α β R : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Fintype R] [AddGroup R] (address : ι ↪ α ⊕ β) (offset : ι → R) :
    (uniformOfFintype (α → R)).bind (fun first =>
      (uniformOfFintype (β → R)).map fun second i => offset i + Sum.elim first second (address i)) =
      uniformOfFintype (ι → R) := by
  classical
  let join := (Equiv.sumArrowEquivProdArrow α β R).symm
  let translate := Equiv.addLeft offset
  let project := fun (s : α ⊕ β → R) i => s (address i)
  let run := fun (p : (α → R) × (β → R)) => translate (project (join p))
  calc
    _ = (uniformOfFintype ((α → R) × (β → R))).map run := by
      rw [← uniformOfFintype_prod, PMF.map_bind]
      congr 1
      funext first
      rw [PMF.map_comp]
      rfl
    _ = (uniformOfFintype (α ⊕ β → R)).map (translate ∘ project) := by
      rw [← uniformOfFintype_map_equiv join, PMF.map_comp]
      rfl
    _ = uniformOfFintype (ι → R) := by
      rw [← PMF.map_comp, uniformOfFintype_pi_map_comp_embedding address, uniformOfFintype_map_equiv]

private theorem garblingLayerLaw_next {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n)
    (matrix : MatrixPower F κ d ellP) (prefixPositions : List (Position q)) (live : Position q) :
    (uniformOfFintype (Fin (wB ellP) → F.Scalar κ d)).bind (fun row =>
      garblingLayerLaw layout x matrix prefixPositions
        (some (live, fun j => bracketElement F .two κ d (row j)))) =
      garblingLayerLaw layout x matrix (prefixPositions ++ [live]) none := by
  classical
  simp only [garblingLayerLaw]
  rw [PMF.bind_comm]
  refine congrArg ((garblingWordLaw q (wireCoinWidth ellP)).bind) (funext fun coins => ?_)
  let Open := Sharing.OpeningIndex q ellP
  let Access := fun i : Open => GarblingPadAccess layout x coins prefixPositions live i
  let address : Open → Fin (wB ellP) ⊕ Open := fun i =>
    if h : Nonempty (Access i) then .inl (Classical.choice h).column else .inr i
  have injective : Function.Injective address := by
    intro i j h
    by_cases hi : Nonempty (Access i) <;> by_cases hj : Nonempty (Access j)
    · simp only [address, dite_eq_left hi, dite_eq_left hj, Sum.inl.injEq] at h
      exact GarblingPadAccess.index_eq_of_column_eq (Classical.choice hi) (Classical.choice hj) h
    · simp [address, hi, hj] at h
    · simp [address, hi, hj] at h
    · simpa [address, hi, hj] using h
  let base := fun i : Open => hybridScalar layout x coins matrix prefixPositions
    (some (live, fun _ => 0)) (fun _ => 0) i
  have represent (i : Open) : ∃ s : F.Scalar κ d, bracketElement F .two κ d s = base i :=
    F.family.G₁.toFamily.smul_generator_surjective (F.publicDesc κ d) _
  choose scalar scalarEq using represent
  let offset := fun i : Open => if Nonempty (Access i) then scalar i else 0
  let e : Open ↪ Fin (wB ellP) ⊕ Open := ⟨address, injective⟩
  let run := fun (fresh : Open → F.Scalar κ d) =>
    (⟨hybridScalar layout x coins matrix (prefixPositions ++ [live]) none fresh, matrix⟩ :
      Sharing.Disclosure F κ d q ellP)
  have advances (row : Fin (wB ellP) → F.Scalar κ d) (fresh : Open → F.Scalar κ d) :
      (⟨hybridScalar layout x coins matrix prefixPositions
        (some (live, fun j => bracketElement F .two κ d (row j))) fresh, matrix⟩ :
          Sharing.Disclosure F κ d q ellP) =
      run (fun i => offset i + Sum.elim row fresh (e i)) := by
    congr 1
    funext i
    let next := fun i => offset i + Sum.elim row fresh (e i)
    change hybridScalar layout x coins matrix prefixPositions
      (some (live, fun j => bracketElement F .two κ d (row j))) fresh i =
      hybridScalar layout x coins matrix (prefixPositions ++ [live]) none next i
    by_cases h : Nonempty (Access i)
    · let a : Access i := Classical.choice h
      have hl := hybridScalar_next_of_access layout x coins matrix prefixPositions live
        (fun j => bracketElement F .two κ d (row j)) fresh next i a
      rw [hl.1, hl.2]
      have nextEq : next i = scalar i + row a.column := by simp [next, offset, e, address, h, a]
      rw [nextEq]
      rw [show bracketElement F .two κ d (scalar i + row a.column) =
        bracketElement F .two κ d (scalar i) + bracketElement F .two κ d (row a.column) from add_smul _ _ _]
      rw [scalarEq]
    · apply hybridScalar_next_of_noAccess layout x coins matrix prefixPositions live _ fresh next i h
      simp [next, offset, e, address, h]
  simp only [advances]
  simp_rw [← Function.comp_def run, ← PMF.map_comp, ← PMF.map_bind]
  rw [uniform_shiftedCoordinates e offset]

/-- The random response replaces the entire newly hidden set with independent fresh draws. -/
theorem garblingChallengeLaw_next (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length) :
    garblingChallengeLaw F κ ellP layout x step false =
      garblingPrefixLaw F κ ellP layout x (step.val + 1) := by
  rw [garblingChallengeLaw_row, garblingPrefixLaw, List.take_succ_eq_append_getElem step.isLt]
  simp only [quadRowSample, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg ((F.setup κ).bind) (funext fun d => ?_)
  refine congrArg ((uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind)
    (funext fun matrix => ?_)
  rw [← PMF.map_bind, garblingLayerLaw_next]
  rfl

end Obfuscation.FE1

end
