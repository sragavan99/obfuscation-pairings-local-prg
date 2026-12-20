module

public import Obfuscation.Defs.FE1.Descents
import Obfuscation.Lib.Bilinear.Floors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
Checks a uniform coefficient-width bound for the signed public descent
expansions preceding the root and selector form coefficients.
Outside Lean: Mathlib's `Real.rpow_le_rpow_of_exponent_le`, integer `natAbs`
arithmetic, and Lean's list `mapM`, filter, and sum laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear RealisationLayout

private theorem option_mapM_length {A B : Type} (xs : List A) (f : A → Option B) {result : List B}
    (h : xs.mapM f = some result) : result.length = xs.length := by
  induction xs generalizing result with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst result
    rfl
  | cons first tail ih =>
    cases hf : f first with
    | none => simp [List.mapM_cons, hf] at h
    | some y =>
      cases ht : tail.mapM f with
      | none => simp [List.mapM_cons, hf, ht] at h
      | some ys =>
        simp only [List.mapM_cons, hf, ht, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst result
        simp only [List.length_cons, ih ht]

private theorem gridCellOrder_length (B : ℕ) : (gridCellOrder B).length = B ^ 2 := by
  simp [gridCellOrder, List.length_flatMap, pow_two]

theorem schedule_width_le_rows {k M : ℕ} (s : Schedule k) (hM : 0 < M)
    (hA : s.Admissible) (ν : Fin k) : s.B M ν ≤ M := by
  have hβ : s.beta ν ≤ 1 := by
    obtain ⟨j, hj⟩ := ν
    induction j with
    | zero => exact hA.1 ⟨0, hj⟩ rfl
    | succ j ih =>
      let u : Step k := ⟨j, by omega⟩
      exact (hA.2 u).1.trans (ih (by omega))
  have hBase : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hBound := (s.B_bounds hM ν).2.trans (Real.rpow_le_rpow_of_exponent_le hBase hβ)
  rw [Real.rpow_one] at hBound
  exact_mod_cast hBound

private theorem localExpansion_children_le {k M m : ℕ} {L : RealisationLayout k M}
    (s : Schedule k) (a : Addresses k M m) (i : Fin L.count) (c : (L.shape i).Cell (L.width i))
    {e : L.Expansion} (h : L.localExpansion s a i c = some e) :
    e.subtractions.length ≤ (L.width i) ^ 2 := by
  unfold RealisationLayout.localExpansion at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact Nat.zero_le _
    · rename_i fits direct
      let ν := asStep (L.round i) fits
      let P := partition (L.width i) (s.r M ν)
      cases hMatch : matchingAtCell (L.shape i) (a ν.round) P c with
      | none => simp [ν, P, hMatch] at h
      | some triple =>
        rcases triple with ⟨g, p, matching⟩
        let cross := (gridCellOrder (L.width i)).filter fun q => decide (q ∈ matching.val.erase p)
        let child (q : GridCell (L.width i)) : Option L.Cell := do
          let target ← crossCellUsing (L.shape i) (a ν.round) P (s.B M ν.next) g p q
          let j ← L.subtraction i
          let z ← ((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code)
          return ⟨j, z⟩
        have hReady : (cross.mapM child).map
            (fun children => (⟨L.tableKey i g.bucket p.2 g.group.address,
              L.sumKey i g matching.val, children, s.r M ν⟩ : L.Expansion)) = some e := by
          rw [show matchingAtCell (L.shape i) (a (asStep (L.round i) fits).round)
            (partition (L.width i) (s.r M (asStep (L.round i) fits))) c = some (g, p, matching) from hMatch] at h
          rw [Option.map_eq_bind]
          simpa only [bind, Option.bind_some, Option.pure_def, child, cross, P, ν, Function.comp_def] using h
        cases hc : cross.mapM child with
        | none => simp [hc] at hReady
        | some children =>
          simp only [hc, Option.map_some, Option.some.injEq] at hReady
          rw [← hReady]
          change children.length ≤ (L.width i) ^ 2
          rw [option_mapM_length cross child hc, ← gridCellOrder_length]
          exact List.length_filter_le _ _
  · cases h
    exact Nat.zero_le _

private theorem natAbs_list_sum_le {A : Type} (xs : List A) (f : A → ℤ) (cap : ℕ)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ cap) :
    ((xs.map f).sum).natAbs ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
      (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) |>.trans (Nat.add_comm ..).le)

private theorem descentCellCoefficient_abs_le {k M m : ℕ} {L : RealisationLayout k M}
    (s : Schedule k) (a : Fin L.count → Addresses k M m)
    (hWidth : ∀ i, L.width i ≤ M) (fuel : ℕ) (cell : L.Cell)
    (i : Fin (L.firstCount m)) (j : Fin (L.secondCount s a)) :
    (descentCellCoefficient s a fuel cell i j).natAbs ≤ (M ^ 2 + 1) ^ fuel := by
  induction fuel generalizing cell with
  | zero => simp [descentCellCoefficient]
  | succ fuel ih =>
    obtain ⟨member, cell⟩ := cell
    rw [descentCellCoefficient]
    cases he : L.localExpansion s (a member) member cell with
    | none => simp
    | some e =>
      have hCount := (localExpansion_children_le s (a member) member cell he).trans
        (Nat.pow_le_pow_left (hWidth member) 2)
      have hSum := natAbs_list_sum_le e.subtractions
        (fun child => descentCellCoefficient s a fuel child i j) ((M ^ 2 + 1) ^ fuel)
        (fun child _ => ih child)
      have hConst :
          (if ((L.firstRecipes m).get i).1 = e.first ∧ ((L.secondRecipes s a).get j).1 = e.second
            then (1 : ℤ) else 0).natAbs ≤ 1 := by split <;> decide
      calc
        _ ≤ 1 + e.subtractions.length * (M ^ 2 + 1) ^ fuel :=
          (Int.natAbs_sub_le ..).trans (Nat.add_le_add hConst hSum)
        _ ≤ 1 + M ^ 2 * (M ^ 2 + 1) ^ fuel := by gcongr
        _ ≤ (M ^ 2 + 1) ^ fuel + M ^ 2 * (M ^ 2 + 1) ^ fuel :=
          Nat.add_le_add_right (Nat.pow_pos (by omega)) _
        _ = _ := by rw [pow_succ]; ring

theorem descentLevelCoefficient_natAbs_le {k M m roots pBits : ℕ}
    (s : Schedule k) (a : Fin roots → Addresses k M m)
    (hM : 0 < M) (hA : s.Admissible)
    (shapes : List (ForestNodeShape k M roots pBits)) (t : ℕ)
    (address : ForestAddress roots pBits) (code : List ℕ)
    (i : Fin ((descentLevelLayout s shapes t).firstCount m))
    (j : Fin ((descentLevelLayout s shapes t).secondCount s (descentLevelAddresses s a shapes t))) :
    (descentLevelCoefficient s a shapes t address code i j).natAbs ≤ 2 ^ (k * (M ^ 2 + 1)) := by
  have hFuel : (M ^ 2 + 1) ^ k ≤ 2 ^ (k * (M ^ 2 + 1)) := by
    rw [Nat.mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  unfold descentLevelCoefficient descentLevelCoefficient?
  dsimp only
  let L := descentLevelLayout s shapes t
  cases hMember : (List.finRange L.count).find? (fun i =>
      decide (((descentLevelShapes shapes t).get i).address = address)) with
  | none =>
    simp [bind]
  | some member =>
    simp only [bind, Option.bind_some]
    cases hCell : ((L.shape member).cells (L.width member)).find? (fun c => c.code == code) with
    | none =>
      simp
    | some cell =>
      simp only [Option.bind_some, Option.pure_def, Option.getD_some]
      exact (descentCellCoefficient_abs_le s (descentLevelAddresses s a shapes t)
        (fun q => schedule_width_le_rows s hM hA ((descentLevelShapes shapes t).get q).round)
        k ⟨member, cell⟩ i j).trans hFuel

end Obfuscation.FE1

end
