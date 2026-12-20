module

public import Obfuscation.Defs.FE1.ShareSwitch
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Resample

/-!
Outside Lean: `CslibFrontier.Probability.Product` (`pi_map`, `pi_uniformOfFintype`),
`CslibFrontier.Probability.Product.Resample` (`bind_pi_function_update`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_prod_map_fst`,
`uniformOfFintype_prod_map_snd`), and Mathlib's PMF map and bind laws.

Checks the one-column sampling identities for lem:share-switch.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability.PMF

private theorem bind_pi_replace {ι α β : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    (p : ι → PMF α) (i : ι) (q : PMF β) (K : β → PMF α) :
    (q.bind fun x => pi (Function.update p i (K x))) = pi (Function.update p i (q.bind K)) := by
  have replace (law : PMF α) : pi (Function.update p i law) =
      law.bind (fun a => (pi p).map (fun xs => Function.update xs i a)) := by
    simpa only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_pure] using
      (bind_pi_function_update p i law (fun xs => PMF.pure xs)).symm
  simp only [replace, PMF.bind_bind]

/-- The two independent advice tapes at each slot are usable on opposite sides of the live slot. -/
abbrev ShareAdvice (types grid tape : ℕ) := Fin types → Fin grid → def_bits grid × def_bits tape

/-- The conditional column laws of one share at a specified prefix length. -/
def shareColumnsLaw {native out types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (index : def_bits B.indexWidth) (prefixLength : ℕ) : PMF (SlotColumns types grid) :=
  pi fun typ => pi fun col =>
    if (finProdFinEquiv (typ, col)).val < prefixLength then uniformBits grid
    else (B.tapeLaw tapeFits index).map (slotPrefix fits)

/-- Filling the live slot from the challenge gives the adjacent prefix law. -/
theorem shareColumnsLaw_step {native out types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (index : def_bits B.indexWidth) (j : Fin (types * grid)) (real : Bool) :
    (if real then B.tapeLaw tapeFits index else uniformBits out).bind (fun challenge =>
      (uniformOfFintype (ShareAdvice types grid tape)).map (fun advice =>
        prepareShareColumns B fits tapeFits j (fun t c => (advice t c).1)
          (fun t c => (advice t c).2) index challenge)) =
      shareColumnsLaw B fits tapeFits index (if real then j.val else j.val + 1) := by
  classical
  let cell := finProdFinEquiv.symm j
  let before : Fin types → Fin grid → PMF (def_bits grid) := fun t c =>
    if (finProdFinEquiv (t, c)) < j then uniformBits grid
    else (B.tapeLaw tapeFits index).map (slotPrefix fits)
  let fixed : def_bits out → Fin types → Fin grid → PMF (def_bits grid) := fun y t c =>
    if finProdFinEquiv (t, c) < j then uniformBits grid
    else if finProdFinEquiv (t, c) = j then PMF.pure (slotPrefix fits y)
    else (B.tapeLaw tapeFits index).map (slotPrefix fits)
  have sameCell (t : Fin types) (c : Fin grid) : finProdFinEquiv (t, c) = j ↔
      (t, c) = cell := by
    constructor
    · intro h
      exact finProdFinEquiv.injective (h.trans (finProdFinEquiv.apply_symm_apply j).symm)
    · rintro h
      rw [h]
      exact finProdFinEquiv.apply_symm_apply j
  have fixedLaw (y : def_bits out) :
      (uniformOfFintype (ShareAdvice types grid tape)).map (fun advice =>
        prepareShareColumns B fits tapeFits j (fun t c => (advice t c).1)
          (fun t c => (advice t c).2) index y) = pi (fun t => pi (fixed y t)) := by
    let draw := fun (t : Fin types) (c : Fin grid) (a : def_bits grid × def_bits tape) =>
      if finProdFinEquiv (t, c) < j then a.1
      else if finProdFinEquiv (t, c) = j then slotPrefix fits y
      else slotPrefix fits (B.tapeEval tapeFits index a.2)
    have one (t : Fin types) (c : Fin grid) :
        (uniformOfFintype (def_bits grid × def_bits tape)).map (draw t c) = fixed y t c := by
      by_cases h : finProdFinEquiv (t, c) < j
      · simp only [draw, fixed, h, ↓reduceIte]
        exact uniformOfFintype_prod_map_fst
      · by_cases he : finProdFinEquiv (t, c) = j
        · simp only [draw, fixed, he, lt_irrefl, ↓reduceIte]
          exact PMF.map_const _ _
        · simp only [draw, fixed, h, he, ↓reduceIte]
          change (uniformOfFintype (def_bits grid × def_bits tape)).map
            ((slotPrefix fits ∘ B.tapeEval tapeFits index) ∘ Prod.snd) = _
          rw [← PMF.map_comp, uniformOfFintype_prod_map_snd]
          unfold SPRG.AtLength.tapeLaw
          rw [PMF.map_comp]
          rfl
    have row (t : Fin types) : (uniformOfFintype (Fin grid → def_bits grid × def_bits tape)).map
        (fun a c => draw t c (a c)) = pi (fixed y t) := by
      rw [← pi_uniformOfFintype, ← pi_map]
      simp only [one]
    change (uniformOfFintype (ShareAdvice types grid tape)).map
      (fun a t c => draw t c (a t c)) = _
    rw [← pi_uniformOfFintype, ← pi_map
      (fun _ : Fin types => uniformOfFintype (Fin grid → def_bits grid × def_bits tape))
      (fun t a c => draw t c (a c))]
    simp only [row]
  have fixed_update (y : def_bits out) : (fun t => pi (fixed y t)) =
      Function.update (fun t => pi (before t)) cell.1
        (pi (Function.update (before cell.1) cell.2 (PMF.pure (slotPrefix fits y)))) := by
    funext t
    by_cases ht : t = cell.1
    · subst t
      rw [Function.update_self]
      congr 1
      funext c
      by_cases hc : c = cell.2
      · subst c
        have e := (sameCell cell.1 cell.2).2 Prod.mk.eta
        simp [fixed, e]
      · have ne : finProdFinEquiv (cell.1, c) ≠ j := fun h =>
          hc (congrArg Prod.snd ((sameCell _ _).1 h))
        simp [fixed, before, ne, Function.update_of_ne hc]
    · rw [Function.update_of_ne ht]
      congr 1
      funext c
      have ne : finProdFinEquiv (t, c) ≠ j := fun h =>
        ht (congrArg Prod.fst ((sameCell _ _).1 h))
      simp [fixed, before, ne]
  rw [show (fun challenge => (uniformOfFintype (ShareAdvice types grid tape)).map _) = _
      from funext fixedLaw]
  simp only [fixed_update]
  rw [bind_pi_replace, bind_pi_replace]
  rw [show (fun challenge : def_bits out => PMF.pure (slotPrefix fits challenge)) =
      PMF.pure ∘ slotPrefix fits from rfl, PMF.bind_pure_comp]
  let law := if real then B.tapeLaw tapeFits index else uniformBits out
  change pi (Function.update (fun t => pi (before t)) cell.1
    (pi (Function.update (before cell.1) cell.2 (law.map (slotPrefix fits))))) = _
  unfold shareColumnsLaw
  congr 1
  funext t
  by_cases ht : t = cell.1
  · subst t
    rw [Function.update_self]
    congr 1
    funext c
    by_cases hc : c = cell.2
    · subst c
      have e := (sameCell cell.1 cell.2).2 Prod.mk.eta
      cases real <;> simp [law, e]
      exact SPRG.uniformBits_map_prefix fits
    · rw [Function.update_of_ne hc]
      have ne : finProdFinEquiv (cell.1, c) ≠ j := fun h =>
        hc (congrArg Prod.snd ((sameCell _ _).1 h))
      have sameRank : (finProdFinEquiv (cell.1, c)).val < j.val + 1 ↔
          (finProdFinEquiv (cell.1, c)).val < j.val := by
        have neVal : (finProdFinEquiv (cell.1, c)).val ≠ j.val := fun h => ne (Fin.ext h)
        omega
      cases real <;> simp only [before, Fin.lt_def, Bool.false_eq_true, ↓reduceIte, sameRank]
  · rw [Function.update_of_ne ht]
    congr 1
    funext c
    have ne : finProdFinEquiv (t, c) ≠ j := fun h =>
      ht (congrArg Prod.fst ((sameCell _ _).1 h))
    have sameRank : (finProdFinEquiv (t, c)).val < j.val + 1 ↔
        (finProdFinEquiv (t, c)).val < j.val := by
      have neVal : (finProdFinEquiv (t, c)).val ≠ j.val := fun h => ne (Fin.ext h)
      omega
    cases real <;> simp only [before, Fin.lt_def, Bool.false_eq_true, ↓reduceIte, sameRank]

/-- The inactive share's placeholder is independent of the live index. -/
def otherShareLaw {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (indices : MatrixIndices shares B.indexWidth) (v : Fin shares) : PMF (MatrixSlots shares types grid) :=
  pi fun u => if u = v then uniformOfFintype (SlotColumns types grid)
    else shareColumnsLaw B fits tapeFits (indices u) 0

theorem otherShareLaw_update {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (indices : MatrixIndices shares B.indexWidth) (v : Fin shares) (index : def_bits B.indexWidth) :
    otherShareLaw (types := types) B fits tapeFits (Function.update indices v index) v =
      otherShareLaw B fits tapeFits indices v := by
  unfold otherShareLaw
  congr 1
  funext u
  by_cases hu : u = v
  · simp [hu]
  · simp [hu]

/-- Conditional on indices, overwrite one share of an independent set of outside columns. -/
theorem matrixSlotLawGiven_replace {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (indices : MatrixIndices shares B.indexWidth) (v : Fin shares) (j : ℕ) :
    matrixSlotLawGiven (types := types) B fits tapeFits indices (some (v, j)) =
      (otherShareLaw B fits tapeFits indices v).bind (fun slots =>
        (shareColumnsLaw B fits tapeFits (indices v) j).map (Function.update slots v)) := by
  classical
  let outside : Fin shares → PMF (SlotColumns types grid) := fun u =>
    if u = v then uniformOfFintype (SlotColumns types grid) else shareColumnsLaw B fits tapeFits (indices u) 0
  change _ = (pi outside).bind _
  rw [show (fun slots : MatrixSlots shares types grid =>
      (shareColumnsLaw B fits tapeFits (indices v) j).map (Function.update slots v)) =
      (fun slots => (shareColumnsLaw B fits tapeFits (indices v) j).bind
          fun replacement => PMF.pure (Function.update slots v replacement)) from rfl]
  rw [PMF.bind_comm]
  have combine := bind_pi_function_update outside v (shareColumnsLaw B fits tapeFits (indices v) j)
    (@PMF.pure (MatrixSlots shares types grid))
  rw [PMF.bind_pure] at combine
  rw [combine]
  unfold matrixSlotLawGiven
  congr 1
  funext u
  by_cases hu : u = v
  · subst u
    simp [shareColumnsLaw]
  · simp [outside, hu, shareColumnsLaw]

/-- An empty replacement prefix has the same law as the unswitched matrix. -/
theorem matrixSlotLaw_zero {native out shares types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out) (tapeFits : B.seedSampler.coins ≤ tape)
    (v : Fin shares) : matrixSlotLaw (types := types) B fits tapeFits (some (v, 0)) =
      shareRealLaw B fits tapeFits := by
  simp [matrixSlotLaw, shareRealLaw, matrixSlotLawGiven]

end Obfuscation.FE1

end
