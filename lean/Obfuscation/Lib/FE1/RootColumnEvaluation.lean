module

public import Obfuscation.Lib.FE1.PatternEvaluationLaw
public import Obfuscation.Lib.FE1.QuadraticValueLaw
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's finite-sum identities (Fintype.sum_equiv, Fintype.sum_prod_type,
Finset.sum_eq_single, Finset.sum_mul) and Cslib.BitString.val_equivFin_eq_sum.

Checks the emitted and aggregate mask column evaluations from the root indicator readouts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling OpenPower Sharing Routing
open scoped BigOperators

variable {q ellP W h S₀ XLen arity nG n₁ n₂ : ℕ}

private def rootBlockWeight (xs : SharingInputShares XLen (h + 1))
    (b : Fin ((h + 1) * XLen + 1)) : ℤ :=
  Fin.cases 1 (fun j =>
    let pair := finProdFinEquiv.symm j
    ((xs pair.1 pair.2).val : ℤ)) b

private theorem quadValue_rootFirstList (xs : SharingInputShares XLen (h + 1))
    (left : Fin n₁ → ℤ) (right : Fin n₂ → ℤ) (form : QuadForm ℤ (((h + 1) * XLen + 1) * n₁) n₂) :
    quadValue (rootFirstList xs left) right form =
      ∑ b : Fin ((h + 1) * XLen + 1), rootBlockWeight xs b *
        quadValue left right (fun ij => form (finProdFinEquiv (b, ij.1), ij.2)) := by
  rw [quadValue_sum_prod]
  let f (i : Fin (((h + 1) * XLen + 1) * n₁)) := ∑ j, rootFirstList xs left i * right j * form (i, j)
  let e : Fin ((h + 1) * XLen + 1) × Fin n₁ ≃ Fin (((h + 1) * XLen + 1) * n₁) := finProdFinEquiv
  change ∑ i, f i = _
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [quadValue_sum_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [e, rootFirstList, rootBlockWeight, Equiv.symm_apply_apply]
  ac_rfl

private theorem rootColumn_contribution_eval (data : SharingPublic q ellP W h S₀ XLen)
    (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (coeff : PatternCoefficients q ellP W h S₀ arity n₁ n₂)
    (left : Fin n₁ → ℤ) (right : Fin n₂ → ℤ)
    (cell : SharingCell (M q)) (template : Template q ellP W h S₀)
    (hcoeff : ∀ p : RootPattern arity,
      quadValue left right (coeff (rootOrdinal q ellP W h S₀ arity (template, p)) cell) =
        if p = rootMatchedPattern wire hnG seeds template cell then 1 else 0)
    (beta : Bool) :
    quadValue left right (fun ij => ∑ p : RootPattern arity,
      patternValue data wire cell template p beta * coeff (rootOrdinal q ellP W h S₀ arity (template, p)) cell ij) =
      patternValue data wire cell template (rootMatchedPattern (arity := arity) wire hnG seeds template cell) beta := by
  classical
  rw [quadValue_sum_form]
  simp only [quadValue_scale_form, hcoeff, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem emissionRootColumn_eval (data : SharingPublic q ellP W h S₀ XLen)
    (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG) (hw : ∀ u r, (wire u r).arity = arity)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (xs : SharingInputShares XLen (h + 1))
    (coeff : PatternCoefficients q ellP W h S₀ arity n₁ n₂)
    (left : Fin n₁ → ℤ) (right : Fin n₂ → ℤ)
    (cell : SharingCell (M q)) (emitted : Emission q ellP W h S₀)
    (hcoeff : ∀ p : RootPattern arity,
      quadValue left right (coeff (rootOrdinal q ellP W h S₀ arity (.inl emitted, p)) cell) =
        if p = rootMatchedPattern wire hnG seeds (.inl emitted) cell then 1 else 0) :
    quadValue (rootFirstList xs left) right (rootColumn data wire coeff (cell, .inl emitted)) =
      ((templateValue data xs (fun u a j i => (wire u i).eval (seeds u a j)) cell (.inl emitted)).val : ℤ) := by
  classical
  let t : Template q ellP W h S₀ := .inl emitted
  let p : RootPattern arity := rootMatchedPattern wire hnG seeds t cell
  let input := templateInputRead data cell t
  let block := input.map (fun x => (finProdFinEquiv x).succ)
  have eval := rootColumn_contribution_eval data wire hnG seeds coeff left right cell t hcoeff
  rw [quadValue_rootFirstList]
  have perBlock (b : Fin ((h + 1) * XLen + 1)) :
      quadValue left right (fun ij => rootColumn data wire coeff (cell, .inl emitted)
        (finProdFinEquiv (b, ij.1), ij.2)) =
      if b = 0 then patternValue data wire cell t p false
      else if block = some b then patternValue data wire cell t p true - patternValue data wire cell t p false
      else 0 := by
    simp only [rootColumn, Equiv.symm_apply_apply]
    change quadValue left right (fun ij => if b = 0 then _
      else if block = some b then _ else 0) = _
    by_cases hb : b = 0
    · simp only [hb, ite_true]
      exact eval false
    · by_cases hblock : block = some b
      · simp only [hb, hblock, ite_false, ite_true]
        let contribution (beta : Bool) : QuadForm ℤ n₁ n₂ := fun ij => ∑ p : RootPattern arity,
          patternValue data wire cell t p beta * coeff (rootOrdinal q ellP W h S₀ arity (t, p)) cell ij
        simp only [Finset.sum_sub_distrib]
        change quadValue left right (contribution true - contribution false) = _
        rw [quadValue_sub_form]
        exact congrArg₂ (· - ·) (eval true) (eval false)
      · simp only [hb, hblock, ite_false]
        exact quadValue_zero_form left right
  simp only [perBlock]
  cases hinput : input with
  | none =>
    change templateInputRead data cell t = none at hinput
    have hblock : block = none := by simp [block, input, hinput]
    simp only [hblock, reduceCtorEq, ite_false, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [rootBlockWeight, Fin.cases_zero, one_mul]
    exact patternValue_matched data wire hnG hw seeds xs cell t false (by simp [hinput])
  | some coord =>
    change templateInputRead data cell t = some coord at hinput
    let j := (finProdFinEquiv coord).succ
    have hblock : block = some j := by simp [block, input, hinput, j]
    have hj : j ≠ 0 := Fin.succ_ne_zero _
    simp only [hblock, Option.some.injEq]
    have hunion (b : Fin ((h + 1) * XLen + 1)) :
        (if b = 0 then patternValue data wire cell t p false
          else if j = b then patternValue data wire cell t p true - patternValue data wire cell t p false
          else 0) =
        (if b = 0 then patternValue data wire cell t p false else 0) +
          (if b = j then patternValue data wire cell t p true - patternValue data wire cell t p false else 0) := by
      by_cases hb : b = 0
      · subst b
        simp [Ne.symm hj]
      · simp [hb, eq_comm]
    simp only [hunion, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [rootBlockWeight, Fin.cases_zero, one_mul, j, Fin.cases_succ, Equiv.symm_apply_apply]
    have bitZeroOrOne : xs coord.1 coord.2 = 0 ∨ xs coord.1 coord.2 = 1 := by
      rcases Fin.eq_zero_or_eq_succ (xs coord.1 coord.2) with h | ⟨i, hi⟩
      · exact Or.inl h
      · have hh : i = 0 := Subsingleton.elim _ _
        subst i
        exact Or.inr hi
    rcases bitZeroOrOne with hz | ho
    · simp only [hz, ZMod.val_zero, Int.natCast_zero, zero_mul, add_zero]
      apply patternValue_matched data wire hnG hw seeds xs cell t false
      intro r hr
      have eq := Option.some.inj (hinput.symm.trans hr)
      simpa only [← eq, hz] using (show (0 : ZMod 2) = bitValue false from rfl)
    · simp only [ho, ZMod.val_one, Int.natCast_one, one_mul]
      rw [show patternValue data wire cell t p false +
        (patternValue data wire cell t p true - patternValue data wire cell t p false) =
          patternValue data wire cell t p true by ring]
      apply patternValue_matched data wire hnG hw seeds xs cell t true
      intro r hr
      have eq := Option.some.inj (hinput.symm.trans hr)
      simpa only [← eq, ho] using (show (1 : ZMod 2) = bitValue true from rfl)

theorem aggregateRootColumn_eval (data : SharingPublic q ellP W h S₀ XLen)
    (wire : PrefixRows q (h + 1) nG) (hnG : 0 < nG) (hw : ∀ u r, (wire u r).arity = arity)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (xs : SharingInputShares XLen (h + 1))
    (coeff : PatternCoefficients q ellP W h S₀ arity n₁ n₂)
    (left : Fin n₁ → ℤ) (right : Fin n₂ → ℤ) (cell : SharingCell (M q)) (scalar : Scalar q ellP)
    (hcoeff : ∀ (u : Fin (h + 1)) (j : Fin (maskWidth ellP W)) (p : RootPattern arity),
      quadValue left right (coeff (rootOrdinal q ellP W h S₀ arity (.inr (u, maskType scalar j), p)) cell) =
        if p = rootMatchedPattern wire hnG seeds (.inr (u, maskType scalar j)) cell then 1 else 0) :
    quadValue (rootFirstList xs left) right (rootColumn data wire coeff (cell, .inr scalar)) =
      (maskValue (readMaskWord (slotPrefixFits q ellP W h S₀)
        (fun u a j i => (wire u i).eval (seeds u a j)) (gridSite cell.1 cell.2) scalar) : ℤ) := by
  classical
  rw [quadValue_rootFirstList]
  have perBlock (b : Fin ((h + 1) * XLen + 1)) :
      quadValue left right (fun ij => rootColumn data wire coeff (cell, .inr scalar)
        (finProdFinEquiv (b, ij.1), ij.2)) =
      if b = 0 then ∑ u : Fin (h + 1), ∑ j : Fin (maskWidth ellP W),
          (2 : ℤ) ^ j.val * patternValue data wire cell (.inr (u, maskType scalar j))
            (rootMatchedPattern (arity := arity) wire hnG seeds (.inr (u, maskType scalar j)) cell) false
      else 0 := by
    simp only [rootColumn, Equiv.symm_apply_apply]
    by_cases hb : b = 0
    · simp only [hb, ite_true, quadValue_sum_form, quadValue_scale_form]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      simpa only [quadValue_sum_form, quadValue_scale_form] using
        (rootColumn_contribution_eval data wire hnG seeds coeff left right cell _ (hcoeff u j) false)
    · simp only [hb, ite_false]
      exact quadValue_zero_form left right
  simp only [perBlock, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, rootBlockWeight,
    Fin.cases_zero, one_mul, maskValue, Cslib.BitString.val_equivFin_eq_sum, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm ((2 : ℤ) ^ j.val)]
  congr 1
  rw [patternValue_matched data wire hnG hw seeds xs cell _ false (by simp [templateInputRead])]
  simp only [templateValue, readRawTemplate, slotBit, readMaskWord, pattern_grid_row, pattern_grid_column]
  cases (wire u cell.1).eval (seeds u
    (maskSlot (slotPrefixFits q ellP W h S₀) (maskType scalar j)) cell.2) <;> rfl

end Obfuscation.FE1

end
