module

public import Obfuscation.Defs.FE1.Descents
public import Obfuscation.Lib.FE1.DescentLayoutLaw
public import Obfuscation.Lib.Bilinear.RebucketFacts
public import Obfuscation.Lib.Bilinear.ForestStructure
public import Obfuscation.Proofs.cor_layer_realise

/-!
Outside Lean: Mathlib.Logic.Equiv.Fin.Basic (finProdFinEquiv), Mathlib.Algebra.Order.Floor.Div
(ceilDiv_le_iff_le_mul), and Mathlib's finite indicator sums (`Equiv.sum_comp`, `Finset.sum_ite_eq'`).

Checks that the direct and recursive root matrices evaluate the root product, with right and left padding.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear
open scoped BigOperators

variable {k M m roots pBits : ℕ}

private theorem rootPadValue_castLE {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    DescentPlan.padValues v (Fin.castLE (le_max_right 3 n) i) = v i := by
  unfold DescentPlan.padValues
  exact dite_eq_left i.isLt

theorem paddedRootCoefficient_value {arity q ellP W h S₀ : ℕ}
    (D : DescentPlan (6 * arity) (Routing.M q) m (rootCount q ellP W h S₀ arity) pBits)
    (weights : D.Weights) (arrays : Fin (rootCount q ellP W h S₀ arity) → Arrays (6 * arity) (Routing.M q) m)
    (root : Fin (rootCount q ellP W h S₀ arity)) (cell : SharingCell (Routing.M q)) :
    let forest := D.numericalForest weights arrays
    quadValue (DescentPlan.padValues (D.numericalFirst forest 0))
      (DescentPlan.padValues (D.numericalSecond arrays forest 0 true)) (D.paddedRootCoefficients root cell) =
      quadValue (D.numericalFirst forest 0) (D.numericalSecond arrays forest 0 true)
        (fun ij => D.rootCoefficients root cell ij.1 ij.2) := by
  let forest := D.numericalForest weights arrays
  let left := D.numericalFirst forest 0
  let right := D.numericalSecond arrays forest 0 true
  have h := quadValue_extendCoefficient (R := ℤ) (le_max_right 3 (D.rawFirstCount 0))
    (le_max_right 3 (D.rawSecondCount 0)) (D.rootCoefficients root cell)
    (DescentPlan.padValues left) (DescentPlan.padValues right)
  change quadValue (DescentPlan.padValues left) (DescentPlan.padValues right)
      (fun ij => selectorExtendCoefficient (D.rootCoefficients root cell) ij.1 ij.2) = _
  simpa only [Int.cast_id, rootPadValue_castLE] using h

theorem rootCoefficients_direct_eval (D : DescentPlan k M m roots pBits)
    (hD : D.direct = true) (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (root : Fin roots) (cell : Fin M × Fin M) :
    let forest := D.numericalForest weights arrays
    quadValue (D.numericalFirst forest 0) (D.numericalSecond arrays forest 0 true)
      (fun ij => D.rootCoefficients root cell ij.1 ij.2) =
      arrayProduct (D.addresses root) (arrays root) cell.1 cell.2 := by
  let forest := D.numericalForest weights arrays
  let left := D.numericalFirst forest 0
  let right := D.numericalSecond arrays forest 0 true
  have hfirst : D.rawFirstCount 0 = 1 := by simp [DescentPlan.rawFirstCount, hD]
  have hsecond : D.rawSecondCount 0 = roots * (M * M) := by simp [DescentPlan.rawSecondCount, hD, pow_two]
  let first : Fin (D.rawFirstCount 0) := Fin.cast hfirst.symm (0 : Fin 1)
  let e : Fin roots × Fin (M * M) ≃ Fin (roots * (M * M)) := finProdFinEquiv
  let target := e (root, finProdFinEquiv cell)
  let second : Fin (D.rawSecondCount 0) := Fin.cast hsecond.symm target
  have hLeft : left first = 1 := by
    change D.numericalFirst forest 0 first = _
    simp [DescentPlan.numericalFirst, hD]
  have hRight : right second = arrayProduct (D.addresses root) (arrays root) cell.1 cell.2 := by
    change D.numericalSecond arrays forest 0 true second = _
    unfold DescentPlan.numericalSecond
    simp only [hD, dite_true, second, Fin.cast_cast, Fin.cast_eq_self, target, e, Equiv.symm_apply_apply]
  have hmat (i : Fin (D.rawFirstCount 0)) (j : Fin (D.rawSecondCount 0)) :
      D.rootCoefficients root cell i j = if i = first ∧ j = second then 1 else 0 := by
    have hm : D.rootCoefficients root cell = (fun l r =>
        if l.val = 0 ∧ r.val = root.val * M ^ 2 + cell.1.val * M + cell.2.val then 1 else 0) := by
      unfold DescentPlan.rootCoefficients
      exact dite_eq_left hD
    rw [hm]
    have hi : i.val = 0 ↔ i = first := ⟨fun hv => Fin.ext hv, fun e => e.symm ▸ rfl⟩
    have hv : second.val = root.val * M ^ 2 + cell.1.val * M + cell.2.val := by
      change cell.2.val + M * cell.1.val + (M * M) * root.val = _
      rw [pow_two]
      ac_rfl
    have hj : j.val = root.val * M ^ 2 + cell.1.val * M + cell.2.val ↔ j = second :=
      ⟨fun h => Fin.ext (h.trans hv.symm), fun h => h.symm ▸ hv⟩
    simp only [hi, hj]
  change quadValue left right (fun ij => D.rootCoefficients root cell ij.1 ij.2) = _
  simp only [quadValue_sum_prod, hmat, ite_and, mul_ite, mul_one, mul_zero]
  have hj (i : Fin (D.rawFirstCount 0)) :
      (∑ j : Fin (D.rawSecondCount 0), if i = first then if j = second then left i * right j else 0 else 0) =
        if i = first then left i * right second else 0 := by
    split <;> simp [Finset.sum_ite_eq']
  simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hLeft, one_mul, hRight]

theorem forestRoot_mem_levelZero (D : DescentPlan k M m roots pBits)
    (weights : D.Weights) (arrays : Fin roots → Arrays k M m) (root : Fin roots) :
    ForestNode.root D.schedule D.roundsPos D.rowsPos root (arrays root) ∈
      levelNodes (D.numericalForest weights arrays) 0 := by
  apply List.mem_filter.mpr
  refine ⟨?_, rfl⟩
  have hroot : ForestNode.root (n := pBits) D.schedule D.roundsPos D.rowsPos root (arrays root) ∈
      List.ofFn (fun i => ForestNode.root D.schedule D.roundsPos D.rowsPos i (arrays i)) :=
    List.mem_ofFn.mpr ⟨root, rfl⟩
  unfold DescentPlan.numericalForest descentForest
  cases k with
  | zero => exact (Nat.not_lt_zero _ D.roundsPos).elim
  | succ k =>
    rw [forestLayers]
    exact List.mem_append_left _ hroot

private theorem forestRoot_cell_eval (D : DescentPlan k M m roots pBits)
    (arrays : Fin roots → Arrays k M m) (root : Fin roots) (cell : Fin M × Fin M) :
    let node : ForestNode D.schedule M m roots pBits :=
      ForestNode.root D.schedule D.roundsPos D.rowsPos root (arrays root)
    let B := D.schedule.B M (firstRound D.roundsPos)
    ∃ d : node.state.Cell, d.code = [0, cell.2.val / B, cell.1.val, cell.2.val % B] ∧
      node.state.value (D.addresses root) d = arrayProduct (D.addresses root) (arrays root) cell.1 cell.2 := by
  let original := State.root D.roundsPos D.rowsPos (arrays root)
  let B := D.schedule.B M (firstRound D.roundsPos)
  have hB : 0 < B := D.schedule.B_pos _ _
  let z : Fin (M ⌈/⌉ B) := ⟨cell.2.val / B, (Nat.div_lt_iff_lt_mul hB).mpr
    (cell.2.isLt.trans_le (by
      have hh : M ≤ B * (M ⌈/⌉ B) := (ceilDiv_le_iff_le_mul hB).mp le_rfl
      simpa [Nat.mul_comm] using hh))⟩
  let j : Fin B := ⟨cell.2.val % B, Nat.mod_lt _ hB⟩
  let hist : original.shape.History := ⟨0, by change 0 < 1; decide⟩
  let i : original.shape.Row hist := ⟨cell.1, Finset.mem_univ _⟩
  let oldBucket : Fin (original.shape.buckets hist) := ⟨0, by change 0 < 1; decide⟩
  let e : Fin (original.shape.buckets hist) × Fin (M ⌈/⌉ B) ≃
      Fin ((original.rebucket hB).shape.buckets hist) := finProdFinEquiv
  let b := e (oldBucket, z)
  let d : (original.rebucket hB).Cell := ⟨⟨hist, b⟩, i, j⟩
  have hb : b.val = z.val := by
    change z.val + (M ⌈/⌉ B) * 0 = _
    simp
  refine ⟨d, ?_, ?_⟩
  · simp only [Shape.Cell.code]
    change [0, b.val, cell.1.val, j.val] = _
    rw [hb]
  · change (original.rebucket hB).value (D.addresses root) d = _
    rw [State.rebucket_value, State.root_value]
    have hmod : b.modNat = z := congrArg Prod.snd (e.symm_apply_apply (oldBucket, z))
    have hdivmod : b.modNat.val * B + j.val = cell.2.val := by
      rw [hmod]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod cell.2.val B
    have hcol : (original.rebucketCell hB d).column = cell.2 := by
      unfold State.rebucketCell
      change rebucketColumn hB b.modNat j = cell.2
      unfold rebucketColumn
      rw [dite_eq_left (show b.modNat.val * B + j.val < M from hdivmod.symm ▸ cell.2.isLt)]
      exact Fin.ext hdivmod
    rw [hcol]
    rfl

theorem rootCoefficients_eval (D : DescentPlan k M m roots pBits) {α : ℝ}
    (setup : Setup k M m α) (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (hArrays : ∀ root, BitArrays (arrays root)) (root : Fin roots) (cell : Fin M × Fin M) :
    let forest := D.numericalForest weights arrays
    quadValue (D.numericalFirst forest 0) (D.numericalSecond arrays forest 0 true)
      (fun ij => D.rootCoefficients root cell ij.1 ij.2) =
      arrayProduct (D.addresses root) (arrays root) cell.1 cell.2 := by
  by_cases hD : D.direct = true
  · exact rootCoefficients_direct_eval D hD weights arrays root cell
  let forest := D.numericalForest weights arrays
  let L := D.levelLayout 0
  let a := D.levelAddresses 0
  have same : forestPublicShape forest = D.forestShapes := by
    unfold forest DescentPlan.numericalForest DescentPlan.forestShapes
    rw [ite_eq_right hD]
    exact descentForest_shape_eq D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays
  let E := descentLevelStates forest D.forestShapes same 0
  have hState : D.statesAt 0 forest = E := by
    unfold DescentPlan.statesAt
    exact dite_eq_left same
  have hNodup : (forest.map ForestNode.address).Nodup :=
    descentForest_address_nodup D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays
  have hSub : LevelClosedUnderSubtraction D.addresses forest 0 :=
    descentForest_levelClosed D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays 0
  have hWell : L.WellShaped D.schedule := descentLevel_wellShaped same 0 fun node hn =>
    (descentForest_state_invariants D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays hArrays node hn).1
  have hClosed : L.Closed D.schedule a E := descentLevel_closed same 0 D.addresses hSub hNodup
  have hPublic : L.PublicClosed D.schedule a := descentLevel_publicClosed same 0 D.addresses hClosed
  obtain ⟨P, hValid, hRealises⟩ := Obfuscation.cor_layer_realise k M m α setup D.schedule L a hWell hPublic
  let node := ForestNode.root (n := pBits) D.schedule D.roundsPos D.rowsPos root (arrays root)
  have hNode : node ∈ levelNodes forest 0 := forestRoot_mem_levelZero D weights arrays root
  let B := D.schedule.B M (firstRound D.roundsPos)
  let code := [0, cell.2.val / B, cell.1.val, cell.2.val % B]
  obtain ⟨d, hd, hValue⟩ := forestRoot_cell_eval D arrays root cell
  have heval := descentLevelCoefficient_eval same 0 D.addresses hNodup P hValid (hRealises E hClosed) node hNode d
  change quadValue (L.firstValue E) (L.secondValue D.schedule a E)
      (fun ij => descentLevelCoefficient D.schedule D.addresses D.forestShapes 0 ⟨root, []⟩ d.code ij.1 ij.2) =
    node.state.value (D.addresses root) d at heval
  have hEval : quadValue (L.firstValue E) (L.secondValue D.schedule a E)
      (fun ij => descentLevelCoefficient D.schedule D.addresses D.forestShapes 0 ⟨root, []⟩ code ij.1 ij.2) =
        arrayProduct (D.addresses root) (arrays root) cell.1 cell.2 := by
    simpa only [show d.code = code from hd] using heval.trans hValue
  have hFirst : D.rawFirstCount 0 = L.firstCount m := by simp [DescentPlan.rawFirstCount, hD, L]
  have hSecond : D.rawSecondCount 0 = L.secondCount D.schedule a := by simp [DescentPlan.rawSecondCount, hD, L, a]
  let e := (finCongr hFirst).prodCongr (finCongr hSecond)
  let mat := descentLevelCoefficient D.schedule D.addresses D.forestShapes 0 ⟨root, []⟩ code
  have hf : D.numericalFirst forest 0 = fun i => L.firstValue E (Fin.cast hFirst i) := by
    unfold DescentPlan.numericalFirst
    simp only [dite_eq_right hD, hState]
    rfl
  have hg : D.numericalSecond arrays forest 0 true = fun j => L.secondValue D.schedule a E (Fin.cast hSecond j) := by
    unfold DescentPlan.numericalSecond
    simp only [dite_eq_right hD, Bool.true_or, ite_true, hState]
    rfl
  have hm : D.rootCoefficients root cell = fun i j => mat (Fin.cast hFirst i) (Fin.cast hSecond j) := by
    unfold DescentPlan.rootCoefficients
    exact dite_eq_right hD
  change quadValue (D.numericalFirst forest 0) (D.numericalSecond arrays forest 0 true)
      (fun ij => D.rootCoefficients root cell ij.1 ij.2) = _
  rw [hf, hg, hm]
  unfold quadValue at hEval ⊢
  let f : Fin (L.firstCount m) × Fin (L.secondCount D.schedule a) → ℤ := fun ij =>
    L.firstValue E ij.1 * L.secondValue D.schedule a E ij.2 * mat ij.1 ij.2
  change (∑ ij, f (e ij)) = _
  exact (Equiv.sum_comp e f).trans hEval

end Obfuscation.FE1

end
