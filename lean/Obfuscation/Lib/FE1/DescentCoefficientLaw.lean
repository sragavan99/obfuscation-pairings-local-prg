module

public import Obfuscation.Defs.FE1.SelectorForest
public import Obfuscation.Lib.Bilinear.PartitionStructure
public import Obfuscation.Lib.Bilinear.RecipeKeys
public import Obfuscation.Lib.FE1.QuadraticValueLaw

/-!
Outside Lean: Mathlib.Data.List.Nodup (List.Nodup.injective_get), Mathlib finite sum and embedding laws,
and Lean's list search lemmas (List.find?_some, List.find?_isSome).

Checks that the bounded public coefficient recursion implements a valid realisation plan and that
its coefficients extend to padded or concatenated lists.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear
open scoped BigOperators

variable {k M m roots pBits : ℕ} {s : Schedule k}

private theorem index_eq_of_map_get {A B : Type} {l : List A} {f : A → B}
    (h : (l.map f).Nodup) {i j : Fin l.length} (he : f (l.get i) = f (l.get j)) : i = j := by
  have hlen : l.length = (l.map f).length := by simp
  have hv : (l.map f).get (Fin.cast hlen i) = (l.map f).get (Fin.cast hlen j) := by
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using he
  exact Fin.ext (congrArg (fun j : Fin (l.map f).length => j.val) (h.injective_get hv))

theorem descentCellCoefficient_eq_plan {L : RealisationLayout k M}
    {a : Fin L.count → Addresses k M m} (P : RealisationPlan L s a) (hP : P.Valid)
    (fuel : ℕ) (cell : L.Cell) (hfuel : P.depth cell.1 cell.2 < fuel) :
    descentCellCoefficient s a fuel cell = P.coeff cell.1 cell.2 := by
  induction fuel generalizing cell with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨u, c⟩ := cell
    obtain ⟨e, p, q, hex, hp, hq, _, _, hdepth, heval, _⟩ := hP u c
    have hp' (i : Fin (L.firstCount m)) : ((L.firstRecipes m).get i).1 = e.first ↔ i = p := by
      rw [← hp]
      constructor
      · intro h
        exact index_eq_of_map_get (firstRecipeKeys_nodup L) h
      · rintro rfl
        rfl
    have hq' (j : Fin (L.secondCount s a)) : ((L.secondRecipes s a).get j).1 = e.second ↔ j = q := by
      rw [← hq]
      constructor
      · intro h
        exact index_eq_of_map_get (secondRecipeKeys_nodup L s a
          (fun i h => partition_matchingOrder_nodup _ _)) h
      · rintro rfl
        rfl
    funext i j
    rw [descentCellCoefficient, hex, heval]
    simp only [hp', hq']
    congr 2
    apply List.map_congr_left
    intro w hw
    have hwlt := (hdepth w hw).2
    have hwfuel : P.depth w.1 w.2 < fuel := by
      change P.depth u c < fuel + 1 at hfuel
      omega
    rw [ih w hwfuel]

theorem descentCellCoefficient_value {L : RealisationLayout k M}
    {a : Fin L.count → Addresses k M m} (P : RealisationPlan L s a) (hP : P.Valid)
    (E : L.States m) (hE : P.Realises E) (i : Fin L.count) (c : (L.shape i).Cell (L.width i)) :
    quadValue (L.firstValue E) (L.secondValue s a E) (fun ij => descentCellCoefficient s a k ⟨i, c⟩ ij.1 ij.2) =
      (L.state E i).value (a i) c := by
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _⟩ := hP i c
  have hr := (L.round i).isLt
  have hlt : P.depth i c < k := by omega
  rw [descentCellCoefficient_eq_plan P hP k ⟨i, c⟩ hlt, quadValue_eq_bilinear]
  exact (hE i c).symm

theorem list_find_unique {A : Type} (l : List A) (p : A → Bool)
    (x : A) (hx : x ∈ l) (hp : ∀ y, p y = true ↔ y = x) :
    l.find? p = some x := by
  have hs : (l.find? p).isSome := List.find?_isSome.mpr ⟨x, hx, (hp x).mpr rfl⟩
  cases h : l.find? p with
  | none => simp [h] at hs
  | some y => rw [(hp y).mp (List.find?_some h)]

theorem descentLevelCoefficient_at {a : Fin roots → Addresses k M m}
    (shapes : List (ForestNodeShape k M roots pBits)) (t : ℕ)
    (ha : Function.Injective (fun i : Fin (descentLevelLayout s shapes t).count =>
      ((descentLevelShapes shapes t).get i).address))
    (i : Fin (descentLevelLayout s shapes t).count)
    (c : ((descentLevelLayout s shapes t).shape i).Cell ((descentLevelLayout s shapes t).width i))
    (hc : c ∈ ((descentLevelLayout s shapes t).shape i).cells ((descentLevelLayout s shapes t).width i)) :
    descentLevelCoefficient s a shapes t ((descentLevelShapes shapes t).get i).address c.code =
      descentCellCoefficient s (descentLevelAddresses s a shapes t) k ⟨i, c⟩ := by
  let L := descentLevelLayout s shapes t
  let member := (List.finRange L.count).find? (fun j =>
    decide (((descentLevelShapes shapes t).get j).address = ((descentLevelShapes shapes t).get i).address))
  have foundMember : member = some i := by
    apply list_find_unique _ _ _ (List.mem_finRange i)
    intro j
    simp only [decide_eq_true_eq]
    exact ⟨fun e => ha e, fun e => congrArg (fun j : Fin L.count =>
      ((descentLevelShapes shapes t).get j).address) e⟩
  let locate (j : Fin L.count) := ((L.shape j).cells (L.width j)).find? (fun d => d.code == c.code)
  have foundCell : locate i = some c := by
    apply list_find_unique _ _ _ hc
    intro d
    rw [beq_iff_eq]
    exact ⟨fun e => shapeCell_code_injective _ e, fun e => congrArg _ e⟩
  change (member.bind (fun j => (locate j).bind
    (fun d => some (descentCellCoefficient s (descentLevelAddresses s a shapes t) k ⟨j, d⟩)))).getD 0 = _
  rw [foundMember]
  change ((locate i).bind (fun d => some (descentCellCoefficient s
    (descentLevelAddresses s a shapes t) k ⟨i, d⟩))).getD 0 = _
  rw [foundCell]
  rfl

private theorem sum_fin_prefix {R : Type} [AddCommMonoid R] {a n : ℕ} (h : a ≤ n) (f : Fin a → R) :
    (∑ i : Fin n, if hi : i.val < a then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin a, f i := by
  let e : Fin a ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective _⟩
  let I := (Finset.univ : Finset (Fin a)).map e
  have hm (i : Fin n) : i ∈ I ↔ i.val < a := by
    constructor
    · intro hmem
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem
      exact j.isLt
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => dite_eq_right (mt (hm i).mpr hi))]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  exact dite_eq_left i.isLt

theorem quadValue_extendCoefficient {R : Type} [Ring R] {a b n₁ n₂ : ℕ}
    (ha : a ≤ n₁) (hb : b ≤ n₂) (mat : Matrix (Fin a) (Fin b) ℤ)
    (left : Fin n₁ → R) (right : Fin n₂ → R) :
    quadValue left right (fun ij => (selectorExtendCoefficient mat ij.1 ij.2 : R)) =
      quadValue (fun i => left (Fin.castLE ha i)) (fun j => right (Fin.castLE hb j))
        (fun ij => (mat ij.1 ij.2 : R)) := by
  simp only [quadValue_sum_prod, selectorExtendCoefficient]
  have hinner (i : Fin n₁) :
      (∑ j : Fin n₂, left i * right j *
        ((if h : i.val < a ∧ j.val < b then mat ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0 : ℤ) : R)) =
      if h : i.val < a then ∑ j : Fin b, left i * right (Fin.castLE hb j) * (mat ⟨i.val, h⟩ j : R) else 0 := by
    by_cases hi : i.val < a
    · rw [dite_eq_left hi]
      rw [← sum_fin_prefix hb (fun j : Fin b => left i * right (Fin.castLE hb j) * (mat ⟨i.val, hi⟩ j : R))]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val < b
      · simp only [dite_eq_left hj, dite_eq_left (show i.val < a ∧ j.val < b from ⟨hi, hj⟩)]
        rfl
      · simp only [hj, and_false, dite_false, Int.cast_zero, mul_zero]
    · simp only [hi, false_and, dite_false, Int.cast_zero, mul_zero, Finset.sum_const_zero]
  conv_lhs => enter [2, i]; rw [hinner]
  rw [← sum_fin_prefix ha (fun i : Fin a => ∑ j : Fin b,
    left (Fin.castLE ha i) * right (Fin.castLE hb j) * (mat i j : R))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < a
  · simp only [dite_eq_left hi]
    rfl
  · simp only [hi, dite_false]

end Obfuscation.FE1

end
