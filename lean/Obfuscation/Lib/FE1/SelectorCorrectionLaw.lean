module

public import Obfuscation.Lib.FE1.SelectorOrderLaw
public import Obfuscation.Lib.FE1.QuadraticValueLaw
public import Obfuscation.Lib.FE1.SelectorWeightsLaw
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's finite sum and integer cast laws (`Finset.sum_ite_eq'`,
`Finset.sum_add_distrib`, `Int.cast_sum`), and Lean's finite append indices (`Fin.append_left`,
`Fin.append_right`, `List.getElem?_eq_some_iff`).

Checks the selector's two shift corrections and the payload contribution in the appended slots.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear
open scoped BigOperators

private def segmentIndex {A : Type} (n before after : ℕ) {slots : List A} (i : Fin slots.length) :
    Fin (n + (before + (slots.length + after))) := Fin.natAdd n (Fin.natAdd before (Fin.castAdd after i))

private theorem selectorSegmentSlots_eq_some {A : Type} {n before after : ℕ} {slots : List A}
    (hNodup : slots.Nodup) (i : Fin slots.length) (j : Fin (n + (before + (slots.length + after)))) :
    selectorSegmentSlots (n + before) slots j = some (slots.get i) ↔ j = segmentIndex n before after i := by
  unfold selectorSegmentSlots
  by_cases h : j.val < n + before
  · simp only [h, ite_true, reduceCtorEq, false_iff]
    intro eq
    have hv := congrArg Fin.val eq
    simp only [segmentIndex, Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  · rw [ite_eq_right h, List.getElem?_eq_some_iff]
    constructor
    · rintro ⟨hj, heq⟩
      have hIdx : (⟨j.val - (n + before), hj⟩ : Fin slots.length) = i := hNodup.injective_get heq
      have hv := congrArg Fin.val hIdx
      apply Fin.ext
      simp only [segmentIndex, Fin.val_natAdd, Fin.val_castAdd]
      dsimp only at hv
      omega
    · intro eq
      subst j
      have hVal : (segmentIndex n before after i).val - (n + before) = i.val := by
        simp only [segmentIndex, Fin.val_natAdd, Fin.val_castAdd]
        omega
      exact ⟨by rw [hVal]; exact i.isLt, by simp only [hVal, List.get_eq_getElem]⟩

private theorem appendValues_segmentIndex {A R : Type} {n before after : ℕ} (base : Fin n → R)
    (earlier : Fin before → R) (slots : List A) (value : A → R) (later : Fin after → R)
    (i : Fin slots.length) :
    selectorAppendValues base earlier slots value later (segmentIndex n before after i) = value (slots.get i) := by
  simp only [selectorAppendValues, segmentIndex, Fin.append_right, Fin.append_left, Function.comp_apply]

private theorem quadValue_single_segment {A B R : Type} [Semiring R] [DecidableEq A] [DecidableEq B]
    {n₁ b₁ a₁ n₂ b₂ a₂ : ℕ} (leftBase : Fin n₁ → R) (leftBefore : Fin b₁ → R) (leftAfter : Fin a₁ → R)
    (rightBase : Fin n₂ → R) (rightBefore : Fin b₂ → R) (rightAfter : Fin a₂ → R)
    {leftSlots : List A} {rightSlots : List B} (hl : leftSlots.Nodup) (hr : rightSlots.Nodup)
    (leftValue : A → R) (rightValue : B → R) {x : A} {y : B}
    (hx : x ∈ leftSlots) (hy : y ∈ rightSlots) (coef : R) :
    let l := selectorAppendValues leftBase leftBefore leftSlots leftValue leftAfter
    let r := selectorAppendValues rightBase rightBefore rightSlots rightValue rightAfter
    quadValue l r (fun ij => if selectorSegmentSlots (n₁ + b₁) leftSlots ij.1 = some x ∧
      selectorSegmentSlots (n₂ + b₂) rightSlots ij.2 = some y then coef else 0) =
      leftValue x * rightValue y * coef := by
  classical
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  obtain ⟨j, rfl⟩ := List.get_of_mem hy
  let l0 := segmentIndex n₁ b₁ a₁ i
  let r0 := segmentIndex n₂ b₂ a₂ j
  let l := selectorAppendValues leftBase leftBefore leftSlots leftValue leftAfter
  let r := selectorAppendValues rightBase rightBefore rightSlots rightValue rightAfter
  simp only [quadValue_sum_prod, selectorSegmentSlots_eq_some hl, selectorSegmentSlots_eq_some hr,
    ite_and, mul_ite, mul_zero]
  change (∑ p, ∑ q, if p = l0 then if q = r0 then l p * r q * coef else 0 else 0) = _
  have hSum (p : Fin (n₁ + (b₁ + (leftSlots.length + a₁)))) :
      (∑ q, if p = l0 then if q = r0 then l p * r q * coef else 0 else 0) =
        if p = l0 then l p * r r0 * coef else 0 := by
    split <;> simp [Finset.sum_ite_eq']
  simp only [hSum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, l, l0, r, r0, appendValues_segmentIndex]

variable {F : def_pairing} {κ r : ℕ} {old next : F.Desc κ} {G C : Type}
variable [DecidableEq G] [DecidableEq C]

private theorem correction_lookup (pair : G × C) (guess : SelectorGuess r) (bit : SelectorPayloadBit F κ)
    (out : Fin 2) (x : Option (SelectorLeftSlot F κ r G C))
    (y : Option (SelectorRightSlot F κ r G C)) :
    (x.bind fun a => y.map fun b => selectorCorrection (pair, guess, bit, out) a b).getD 0 =
      (∑ inner : Fin 2,
        ((if x = some (.matrix pair guess.1 bit out inner true) ∧ y = some (.column pair guess.2 bit inner false)
          then -(digitBase r : ℤ) else 0) +
        (if x = some (.matrix pair guess.1 bit out inner false) ∧ y = some (.column pair guess.2 bit inner true)
          then -1 else 0))) +
      (if out = 0 then
        match selectorPayloadSlot bit with
        | none => 0
        | some (.inl i) => if x = some (.payload pair guess.1 i) ∧ y = some .one then 1 else 0
        | some (.inr i) => if x = some .one ∧ y = some (.payload pair guess.2 i) then 1 else 0
      else 0) := by
  cases x <;> cases y <;> simp [selectorCorrection]
  all_goals first | rfl | (split <;> simp_all)

theorem selectorColumn_eval {n₁ b₁ a₁ n₂ b₂ a₂ : ℕ} (grids : List G) (matchings : List C)
    (hg : grids.Nodup) (hc : matchings.Nodup) (hgMem : ∀ g : G, g ∈ grids) (hcMem : ∀ c : C, c ∈ matchings)
    (tape : SelectorCoins F κ old next r G C) (base : G × C → QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old)
    (leftBase : Fin n₁ → F.Scalar κ next) (leftBefore : Fin b₁ → F.Scalar κ next) (leftAfter : Fin a₁ → F.Scalar κ next)
    (rightBase : Fin n₂ → F.Scalar κ next) (rightBefore : Fin b₂ → F.Scalar κ next) (rightAfter : Fin a₂ → F.Scalar κ next)
    (pair : G × C) (guess : SelectorGuess r) (bit : SelectorPayloadBit F κ) (out : Fin 2) (sum : ℕ)
    (child : Fin 2 → Matrix (Fin (n₁ + (b₁ + ((selectorLeftOrder F κ r grids matchings).length + a₁))))
      (Fin (n₂ + (b₂ + ((selectorRightOrder F κ r grids matchings).length + a₂)))) ℤ)
    (hChild :
      let l := selectorAppendValues leftBase leftBefore (selectorLeftOrder F κ r grids matchings)
        (selectorLeftValue tape base row) leftAfter
      let r := selectorAppendValues rightBase rightBefore (selectorRightOrder F κ r grids matchings)
        (selectorRightValue tape row) rightAfter
      ∀ inner, quadValue l r (fun ij => (child inner ij.1 ij.2 : F.Scalar κ next)) =
        tape.matrix bit pair.1 guess.1 out inner * tape.column bit pair.2 guess.2 inner * (sum : F.Scalar κ next)) :
    let ls := selectorLeftOrder F κ r grids matchings
    let rs := selectorRightOrder F κ r grids matchings
    let l := selectorAppendValues leftBase leftBefore ls (selectorLeftValue tape base row) leftAfter
    let l' := selectorAppendValues rightBase rightBefore rs (selectorRightValue tape row) rightAfter
    quadValue l l' (fun ij => (selectorColumn child (selectorSegmentSlots (n₁ + b₁) ls)
      (selectorSegmentSlots (n₂ + b₂) rs) (pair, guess, bit, out) ij : F.Scalar κ next)) =
      selectorOutput tape (base pair) row pair sum guess bit out := by
  classical
  let R := F.Scalar κ next
  let ls := selectorLeftOrder F κ r grids matchings
  let rs := selectorRightOrder F κ r grids matchings
  let l := selectorAppendValues leftBase leftBefore ls (selectorLeftValue tape base row) leftAfter
  let l' := selectorAppendValues rightBase rightBefore rs (selectorRightValue tape row) rightAfter
  let u := n₁ + (b₁ + (ls.length + a₁))
  let v := n₂ + (b₂ + (rs.length + a₂))
  let sl := selectorSegmentSlots (n₁ + b₁) ls (n := u)
  let sr := selectorSegmentSlots (n₂ + b₂) rs (n := v)
  have hSingle (x : SelectorLeftSlot F κ r G C) (y : SelectorRightSlot F κ r G C) (coef : R) :
      quadValue l l' (fun ij => if sl ij.1 = some x ∧ sr ij.2 = some y then coef else 0) =
      selectorLeftValue tape base row x * selectorRightValue tape row y * coef := by
    exact quadValue_single_segment leftBase leftBefore leftAfter rightBase rightBefore rightAfter
      (selectorLeftOrder_nodup F κ r hg hc) (selectorRightOrder_nodup F κ r hg hc) _ _
      (selectorLeftOrder_mem F κ r hgMem hcMem x) (selectorRightOrder_mem F κ r hgMem hcMem y) coef
  let payload : QuadForm R u v := fun ij => if out = 0 then
      match selectorPayloadSlot bit with
      | none => 0
      | some (.inl i) => if sl ij.1 = some (.payload pair guess.1 i) ∧ sr ij.2 = some .one then 1 else 0
      | some (.inr i) => if sl ij.1 = some .one ∧ sr ij.2 = some (.payload pair guess.2 i) then 1 else 0
    else 0
  have hPayload : quadValue l l' payload =
      if out = 0 then selectorBitValue (selectorPayload tape (base pair) row pair guess bit) else 0 := by
    by_cases hout : out = 0
    · simp only [payload, hout, ite_true]
      cases hSlot : selectorPayloadSlot bit with
      | none =>
        change quadValue l l' 0 = _
        rw [quadValue_zero_form]
        have hBit : bit.val = 0 := by
          unfold selectorPayloadSlot at hSlot
          split at hSlot
          · assumption
          · split at hSlot <;> simp at hSlot
        have hFlag : bit = selectorFlagBit F κ := Fin.ext hBit
        subst bit
        simp only [selectorPayload, selectorJoinPayload_flag, selectorBitValue, Bool.false_eq_true, ite_false]
      | some side => cases side with
        | inl i =>
          rw [hSingle]
          simp only [selectorPayload, selectorJoinPayload_high _ _ _ _ hSlot,
            selectorLeftValue, selectorLeftSlotValue, selectorRightValue, selectorRightSlotValue, mul_one]
        | inr i =>
          rw [hSingle]
          simp only [selectorPayload, selectorJoinPayload_low _ _ _ _ hSlot,
            selectorLeftValue, selectorLeftSlotValue, selectorRightValue, selectorRightSlotValue, one_mul, mul_one]
    · simp only [hout, ite_false, payload]
      exact quadValue_zero_form l l'
  let corr (inner : Fin 2) : QuadForm R u v := fun ij =>
      ((if sl ij.1 = some (.matrix pair guess.1 bit out inner true) ∧ sr ij.2 = some (.column pair guess.2 bit inner false)
        then -(digitBase r : R) else 0) +
      (if sl ij.1 = some (.matrix pair guess.1 bit out inner false) ∧ sr ij.2 = some (.column pair guess.2 bit inner true)
        then -1 else 0))
  have hColumn (ij : Fin u × Fin v) :
      (selectorColumn child sl sr (pair, guess, bit, out) ij : R) =
        (∑ inner : Fin 2, ((child inner ij.1 ij.2 : R) + corr inner ij)) + payload ij := by
    rcases ij with ⟨i, j⟩
    simp only [selectorColumn]
    rw [correction_lookup, Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_sum, ← add_assoc]
    rw [← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro inner _
      congr 1
      dsimp only [corr]
      push_cast
      rfl
    · unfold payload
      split
      · split <;> try split <;> simp_all [R]
        exact Int.cast_zero
      · simp
  change quadValue l l' (fun ij => (selectorColumn child sl sr (pair, guess, bit, out) ij : R)) = _
  simp only [hColumn]
  change quadValue l l' ((fun ij => ∑ inner : Fin 2, ((child inner ij.1 ij.2 : R) + corr inner ij)) + payload) = _
  rw [quadValue_add_form, hPayload]
  rw [quadValue_sum_form]
  have hTerm (inner : Fin 2) : quadValue l l' (fun ij => (child inner ij.1 ij.2 : R) + corr inner ij) =
      tape.matrix bit pair.1 guess.1 out inner * tape.column bit pair.2 guess.2 inner *
        selectorDifference tape pair sum guess := by
    change quadValue l l' ((fun ij => (child inner ij.1 ij.2 : R)) + corr inner) = _
    rw [quadValue_add_form, hChild inner]
    unfold corr
    rw [show (fun ij : Fin u × Fin v => _ + _) = (fun ij => _) + (fun ij => _) from rfl,
      quadValue_add_form, hSingle, hSingle]
    simp only [selectorLeftValue, selectorLeftSlotValue, selectorRightValue, selectorRightSlotValue,
      ite_true, Bool.false_eq_true, ite_false, selectorDifference, SelectorCoins.unshift]
    ring
  have hSum : (∑ inner : Fin 2, quadValue l l' (fun ij => (child inner ij.1 ij.2 : R) + corr inner ij)) =
      ∑ inner : Fin 2, tape.matrix bit pair.1 guess.1 out inner * tape.column bit pair.2 guess.2 inner *
        selectorDifference tape pair sum guess := Finset.sum_congr rfl (fun i _ => hTerm i)
  rw [hSum]
  unfold selectorOutput selectorMaskedOutput Matrix.mulVec dotProduct
  rw [Finset.sum_mul]

end Obfuscation.FE1

end
