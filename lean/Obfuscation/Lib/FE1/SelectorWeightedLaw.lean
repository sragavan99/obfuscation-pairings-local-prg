module

public import Obfuscation.Defs.FE1.SelectorForest
public import Obfuscation.Lib.FE1.DescentLayoutLaw
public import Obfuscation.Lib.Bilinear.ForestStructure
public import Obfuscation.Proofs.lem_weighted_descent

/-!
Outside Lean: Mathlib's finite sums (`Finset.sum_congr`, `Finset.single_le_sum`) and
Lean's finite casts and list counts (`Fin.val_cast`, `List.countP_append`).

Checks that each inherited coefficient reads the corresponding weighted child, and that their sum
returns the product of the two integer weights and the private sum.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear
open scoped BigOperators

variable {k M m roots pBits : ℕ} {F : def_pairing} {κ : ℕ} {old next : F.Desc κ}

private theorem cellCount_pos {sh : Shape M} {B : ℕ} (c : sh.Cell B) : 0 < sh.cellCount B := by
  unfold Shape.cellCount Shape.rowBucketCount
  have hRow : 0 < (sh.rows c.bucket.1).card := Finset.card_pos.mpr ⟨_, c.row.property⟩
  exact Nat.mul_pos (Fin.pos c.column) ((Nat.mul_pos hRow (Fin.pos c.bucket.2)).trans_le
    (Finset.single_le_sum (f := fun h => (sh.rows h).card * sh.buckets h)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.bucket.1)))

theorem selectorWeightedCoefficient_eval (s : Schedule k) (ν : Step k)
    (a : Fin roots → Addresses k M m) (address : ForestAddress roots pBits)
    (S : State M m ν.round (s.B M ν.round))
    (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible)
    (active : 0 < privateSumCount s ν (a address.root) S.shape)
    (X : Fin roots → Arrays k M m)
    (weights : ForestWeights s a (selectorInvocationRule s M (F.elementLength .one κ)
      (F.elementLength .two κ)) pBits)
    (tape : SelectorCoins F κ old next (s.r M ν) (SelectorNodeGrid s ν (a address.root) S.shape)
      (SelectorNodeMatching M s ν)) (hP : F.order κ next < 2 ^ pBits)
    (hw : ∀ i, weights address ν S.shape i = selectorForestWeightInvocation s ν
      (a address.root) S.shape active tape hP i)
    (shapes : List (ForestNodeShape k M roots pBits))
    (same : forestPublicShape (descentForest s a _ weights hk hM hA X) = shapes)
    (hParent : (⟨ν.round, address, S⟩ : ForestNode s M m roots pBits) ∈ descentForest s a _ weights hk hM hA X)
    (P : RealisationPlan (descentLevelLayout s shapes (address.level + 1)) s
      (descentLevelAddresses s a shapes (address.level + 1))) (hValid : P.Valid)
    (hRealises : P.Realises (descentLevelStates (descentForest s a _ weights hk hM hA X) shapes same
      (address.level + 1)))
    (pair : SelectorNodeGrid s ν (a address.root) S.shape × SelectorNodeMatching M s ν)
    (guess : SelectorGuess (s.r M ν)) (bit : SelectorPayloadBit F κ) (out inner : Fin 2) :
    let t := address.level + 1
    let E := descentLevelStates (descentForest s a _ weights hk hM hA X) shapes same t
    let L := descentLevelLayout s shapes t
    let maps := descentLevelAddresses s a shapes t
    let hdiv := s.B_dvd_of_admissible M hM hA ν
    quadValue (L.firstValue E) (L.secondValue s maps E)
      (fun ij => selectorWeightedCoefficient F κ s ν (a address.root) S.shape address hdiv
        (descentLevelCoefficient s a shapes t) (pair, guess, bit, out) inner ij.1 ij.2) =
      (tape.matrix bit pair.1 guess.1 out inner).val * (tape.column bit pair.2 guess.2 inner).val *
        privateSum (ν := ν) S (a address.root) pair.1 pair.2.val := by
  let W := selectorInvocationRule s M (F.elementLength .one κ) (F.elementLength .two κ)
  let forest := descentForest s a W weights hk hM hA X
  let A := a address.root
  let t := address.level + 1
  let E := descentLevelStates forest shapes same t
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  let hdiv := s.B_dvd_of_admissible M hM hA ν
  let slot : SelectorInvocation F κ (s.r M ν) := (guess, bit, out, inner)
  let id := selectorInvocationEquiv F κ (s.r M ν) slot
  have hCount : invocationCount s A W ν S.shape = selectorInvocationCount (F.elementLength .one κ)
      (F.elementLength .two κ) (s.r M ν) := by
    simp [invocationCount, Nat.ne_of_gt active, A, W, selectorInvocationRule, weightedInvocationRule]
  let i := Fin.cast hCount.symm id
  let U : WeightInvocation s ν A S.shape pBits := selectorWeightInvocation s ν A S.shape tape hP slot
  have hWeights : weights address ν S.shape i = U := by
    rw [hw]
    simp only [selectorForestWeightInvocation, i, Fin.cast_cast, Fin.cast_eq_self, id,
      Equiv.symm_apply_apply, U, A]
  have hNodup := descentForest_address_nodup a W weights hk hM hA X
  let Coeff := descentLevelCoefficient s a shapes t
  have hTerm (s₁ s₂ : Fin pBits) (cell : GridCell (s.B M ν.round)) :
      quadValue (L.firstValue E) (L.secondValue s maps E)
        (fun ij => (weightedCell s ν A S.shape hdiv pair.1 cell).elim 0 fun target =>
          Coeff (address.child (.weighted id.val s₁ s₂)) target.code ij.1 ij.2) =
      (weightedCell s ν A S.shape hdiv pair.1 cell).elim 0
        ((weightedChild s ν A S hdiv U s₁ s₂).value A) := by
    obtain ⟨d, hd⟩ := weightedCell_total hdiv pair.1 cell
    change weightedCell s ν A S.shape hdiv pair.1 cell = some d at hd
    simp only [hd]
    let parent : ForestNode s M m roots pBits := ⟨ν.round, address, S⟩
    let child := ForestNode.weighted s ν A address S hdiv i.val (weights address ν S.shape i) s₁ s₂
    have hpos : 0 < child.state.cellCount := cellCount_pos d
    have hMember : child ∈ parent.children a W weights hM hA :=
      (ForestNode.weighted_mem_children a W weights hM hA parent ν.isLt i s₁ s₂).mpr hpos
    have hLevel : child.level = t := by
      simp [child, t, ForestNode.level, ForestNode.weighted, ForestAddress.child, ForestAddress.level,
        List.countP_append]
    have hChild : child ∈ levelNodes forest t := List.mem_filter.mpr
      ⟨descentForest_child_closed a W weights hk hM hA X hParent hMember, decide_eq_true hLevel⟩
    have hEval := descentLevelCoefficient_eval same t a hNodup P hValid hRealises child hChild d
    change quadValue (L.firstValue E) (L.secondValue s maps E)
      (fun ij => Coeff (address.child (.weighted id.val s₁ s₂)) d.code ij.1 ij.2) =
      (weightedChild s ν A S hdiv (weights address ν S.shape i) s₁ s₂).value A d at hEval
    rw [hWeights] at hEval
    exact hEval
  change quadValue (L.firstValue E) (L.secondValue s maps E)
    (fun ij => selectorWeightedCoefficient F κ s ν A S.shape address hdiv Coeff
      (pair, guess, bit, out) inner ij.1 ij.2) = _
  unfold selectorWeightedCoefficient
  simp only [quadValue_sum_form, quadValue_scale_form]
  simp only [show selectorInvocationEquiv F κ (s.r M ν) (guess, bit, out, inner) = id from rfl, hTerm]
  exact weightedEquation_actual s ν A S hdiv U pair.1 pair.2

theorem selectorWeightedCoefficient_extend {n₁ n₂ u v : ℕ} (F : def_pairing) (κ : ℕ)
    (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M)
    (address : ForestAddress roots pBits) (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (lookup : ForestAddress roots pBits → List ℕ → Matrix (Fin n₁) (Fin n₂) ℤ)
    (slot : SelectorOutputSlot F κ (s.r M ν) (SelectorNodeGrid s ν a sh) (SelectorNodeMatching M s ν))
    (inner : Fin 2) :
    selectorWeightedCoefficient F κ s ν a sh address hdiv
        (fun addr code => selectorExtendCoefficient (lookup addr code) (n₁ := u) (n₂ := v)) slot inner =
      selectorExtendCoefficient (selectorWeightedCoefficient F κ s ν a sh address hdiv lookup slot inner) := by
  rcases slot with ⟨pair, guess, bit, out⟩
  funext i j
  by_cases h : i.val < n₁ ∧ j.val < n₂
  · simp only [selectorWeightedCoefficient, selectorExtendCoefficient, dite_eq_left h]
  · simp only [selectorWeightedCoefficient, selectorExtendCoefficient, dite_eq_right h]
    have hZero (opt : Option ((weightedShape s ν a sh).Cell (s.B M ν.next))) :
        opt.elim (0 : ℤ) (fun _ => 0) = 0 := by cases opt <;> rfl
    simp only [hZero, Finset.sum_const_zero, mul_zero]

end Obfuscation.FE1

end
