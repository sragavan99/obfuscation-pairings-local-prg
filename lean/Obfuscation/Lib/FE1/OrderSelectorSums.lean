module

public import Obfuscation.Lib.FE1.OrderSelectionLayout
public import Obfuscation.Statements.def_instruction_list
import Obfuscation.Lib.FE1.DescentLayoutLaw
import Obfuscation.Lib.Bilinear.ForestStateLaw
import Obfuscation.Lib.Bilinear.PrivateSumBounds
import Obfuscation.Lib.FE1.SelectorDigitsLaw

/-!
Outside Lean: Lean's `List.getElem?_eq_some_iff`, `List.getElem_idxOf`, and
`Sigma.mk.inj_iff`, and Mathlib's integer casts and modular arithmetic.

Checks that the compiled omission coordinates of lem:order read the private
matching sums of the numerical forest, which lie between zero and the matching cap.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

theorem numericalForest_shape_eq {weights : D.Weights} {arrays : Fin roots → Arrays k M m}
    (hd : D.direct = false) :
    forestPublicShape (D.numericalForest weights arrays) = D.forestShapes := by
  unfold forestShapes numericalForest
  simp only [hd, Bool.false_eq_true, ite_false]
  exact descentForest_shape_eq D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays

private theorem state_bit_of_pack_eq {round round' : Fin k} {w w' : ℕ}
    {A : State M m round w} {B : State M m round' w'}
    (h : RealisationLayout.packState A = RealisationLayout.packState B)
    (hb : B.Bit) : A.Bit := by
  let pred : RealisationLayout.PackedState k M m → Prop := fun p => p.2.2.Bit
  exact (congrArg pred h).mpr hb

private theorem alignRound_bit {round round' : Fin k} {w : ℕ} {A : State M m round w}
    (h : round = round') (ha : A.Bit) : (RealisationLayout.alignRound A h).Bit := by
  subst round'
  apply And.intro ha.1
  intro q b y addr
  exact ha.2 q b y addr

theorem statesAt_bit (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (hArrays : ∀ root, BitArrays (arrays root)) (hd : D.direct = false)
    (t : ℕ) (i : Fin (D.levelLayout t).count) :
    ((D.levelLayout t).state (D.statesAt t (D.numericalForest weights arrays)) i).Bit := by
  let forest := D.numericalForest weights arrays
  have same : forestPublicShape forest = D.forestShapes := D.numericalForest_shape_eq hd
  let node := descentLevelNode same t i
  have hn : node ∈ forest := (List.mem_filter.mp (descentLevelNode_mem same t i)).1
  have hBit := (descentForest_state_invariants D.addresses D.rule weights D.roundsPos D.rowsPos
    D.admissible arrays hArrays node hn).2.1
  unfold statesAt levelLayout
  dsimp only
  rw [dite_eq_left (show forestPublicShape (D.numericalForest weights arrays) = D.forestShapes from same)]
  exact state_bit_of_pack_eq (descentLevelState_pack same t i) hBit

theorem nodePosition_privateSum (t : ℕ) {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t)
    (offsets : ℕ × ℕ × ℕ × ℕ) (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (hArrays : ∀ root, BitArrays (arrays root))
    (pair : (D.nodeInstructions t node offsets).Omission) :
    ∃ j : Fin (D.rawSecondCount t),
      (D.nodeInstructions t node offsets).position pair.1 pair.2 = j.val ∧
      let value := D.numericalSecond arrays (D.numericalForest weights arrays) t true j
      0 ≤ value ∧ value ≤ (D.schedule.r M node.2 : ℤ) := by
  let L := D.levelLayout t
  let a := D.levelAddresses t
  let recipes := L.secondRecipes D.schedule a
  let E := D.statesAt t (D.numericalForest weights arrays)
  let S := D.nodeInstructions t node offsets
  obtain ⟨i, hi⟩ := D.selectionNode_member hn
  have hRound : L.round i = node.2.round :=
    (congrArg ForestNodeShape.round hi).trans (D.selectionNode_data hn).2.1
  have hStep : (L.round i).val + 1 < k := by
    have := node.2.isLt
    rw [hRound]
    change node.2.val + 1 < k
    omega
  let ν := RealisationLayout.asStep (L.round i) hStep
  have hν : ν = node.2 := Fin.ext (congrArg (fun x : Fin k => x.val) hRound)
  let ordinal := pair.1.val * S.matchings + pair.2.val
  have hOrd : ordinal < (D.nodeOmissions t node).size := by
    rw [D.nodeOmissions_size hn]
    change pair.1.val * S.matchings + pair.2.val < S.grids * S.matchings
    calc
      _ < pair.1.val * S.matchings + S.matchings := Nat.add_lt_add_left pair.2.isLt _
      _ = (pair.1.val + 1) * S.matchings := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ pair.1.isLt
  let keys := D.memberPrivateKeys t i hStep
  have hKeys : (D.nodeOmissions t node).toList = keys.map (D.Keys t).idxOf := by
    rw [D.nodeOmissions_eq_map hi, D.nodeOmissionKeys_eq_member hn hi hStep]
  have hOrdKeys : ordinal < keys.length := by
    rw [← Array.length_toList, hKeys, List.length_map] at hOrd
    exact hOrd
  let key := keys[ordinal]
  have readPos : S.position pair.1 pair.2 = (D.Keys t).idxOf key := by
    unfold SelectionInstructions.position
    change ((D.nodeOmissions t node)[ordinal]?).getD 0 = _
    rw [← Array.getElem?_toList, hKeys, List.getElem?_map, List.getElem?_eq_getElem hOrdKeys]
    rfl
  have hMem : key ∈ keys := List.getElem_mem ..
  change key ∈ ((gridOrder (L.shape i) (a i ν.round) (L.width i)).flatMap fun g =>
    (partition (L.width i) (D.schedule.r M ν)).matchingOrder.map (L.sumKey i g)) at hMem
  obtain ⟨g, hg, hmatch⟩ := List.mem_flatMap.mp hMem
  obtain ⟨matching, hm, hkey⟩ := List.mem_map.mp hmatch
  let A := RealisationLayout.alignRound (L.state E i) (RealisationLayout.asStep_round (L.round i) hStep).symm
  let recipe : L.Recipe m := (key, fun state =>
    privateSum (RealisationLayout.alignRound (L.state state i)
      (RealisationLayout.asStep_round (L.round i) hStep).symm) (a i) g matching)
  have hRecipe : recipe ∈ recipes := by
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange _, ?_⟩
    simp only [List.mem_cons, dite_eq_left hStep]
    apply Or.inr
    apply List.mem_append.mpr
    apply Or.inr
    exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨matching, hm, Prod.ext hkey rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hRecipe
  have hPos : S.position pair.1 pair.2 = j.val := by
    rw [readPos]
    change (recipes.map Prod.fst).idxOf key = j.val
    have hget : (recipes.map Prod.fst)[j.val]'(by simp) = key := by
      simpa only [List.getElem_map, ← List.get_eq_getElem] using congrArg Prod.fst hj
    rw [← hget]
    exact (D.keys_nodup t).idxOf_getElem j.val (by simpa only [DescentPlan.Keys, List.length_map] using j.isLt)
  have hd := D.selectionNode_direct_false hn
  have hdFalse : D.direct = false := Bool.eq_false_iff.mpr hd
  have hSize : D.rawSecondCount t = recipes.length := by
    simp [DescentPlan.rawSecondCount, hd, recipes, L, a, RealisationLayout.secondCount]
  let q := Fin.cast hSize.symm j
  have hValue : D.numericalSecond arrays (D.numericalForest weights arrays) t true q =
      privateSum A (a i) g matching := by
    unfold DescentPlan.numericalSecond
    simp only [hd, Bool.false_eq_true, dite_false, Bool.true_or, ite_true]
    change (recipes.get (Fin.cast _ q)).2 E = _
    rw [show Fin.cast (by exact hSize) q = j from Fin.ext rfl]
    rw [hj]
  have hBit : A.Bit := alignRound_bit _ (D.statesAt_bit weights arrays hArrays hdFalse t i)
  have hMatch : matching ∈ (partition (L.width i) (D.schedule.r M ν)).matchings :=
    List.mem_toFinset.mpr hm
  have hBound := privateSum_matching_bounds (D.schedule.r_pos M ν) A hBit (a i) g ⟨matching, hMatch⟩
  change 0 ≤ privateSum A (a i) g matching ∧ privateSum A (a i) g matching ≤ (D.schedule.r M ν : ℤ) at hBound
  rw [← hValue, hν] at hBound
  exact ⟨q, hPos, hBound⟩

end DescentPlan

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

theorem selectorData_sum_read (H : OrderHonestState S) (old next : Fin C.levels)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hInstructions : S.plan.InstructionsCorrect)
    {node : SelectionInstructions} (hn : node ∈ (S.plan.instructions.levels old).selectors)
    (pair : node.Omission) :
    ∃ j : Fin (S.plan.secondWidth old),
      node.position pair.1 pair.2 = j.val ∧
      0 ≤ H.privateSums old j ∧ H.privateSums old j ≤ (node.matchingCap : ℤ) ∧
      ((H.selectorData old next node).sum pair).val = (H.privateSums old j).toNat := by
  let D := S.plan.descent
  let E := H.encryption
  let arrays := rootArrays (arity := C.generator.arity) E.seeds
  let weights := D.probeWeights E.readPointer
  obtain ⟨sel, hSel, offsets, hNode⟩ := planSelector_node hPlan hn
  subst node
  let node := D.nodeInstructions old.val sel offsets
  have hArrays (root : _) : BitArrays (arrays root) := by
    intro q a j
    unfold arrays rootArrays patternArrays
    cases (rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity).symm root
    dsimp only
    split <;> simp [IsBit]
  obtain ⟨q, hPos, hNonneg, hCap⟩ :=
    D.nodePosition_privateSum old.val hSel offsets weights arrays hArrays pair
  have hSize : (S.plan.instructions.levels old).second.size = D.rawSecondCount old.val :=
    (hInstructions.2.1 old).2.1
  have hWidth : D.rawSecondCount old.val ≤ S.plan.secondWidth old := by
    unfold PublicPlan.secondWidth InstructionList.secondWidth InstructionList.secondCount
    rw [← hSize]
    exact (Nat.le_add_right _ _).trans (le_max_right _ _)
  let j : Fin (S.plan.secondWidth old) := ⟨q.val, q.isLt.trans_le hWidth⟩
  have hSum : H.privateSums old j = D.numericalSecond arrays (D.numericalForest weights arrays) old.val true q := by
    unfold privateSums
    exact dite_eq_left q.isLt
  refine ⟨j, hPos, hSum.symm ▸ hNonneg, hSum.symm ▸ hCap, ?_⟩
  have hBound : (H.privateSums old j).toNat ≤ node.matchingCap := by
    have hc : H.privateSums old j ≤ (node.matchingCap : ℤ) := hSum.symm ▸ hCap
    omega
  have hDigits : node.matchingCap < node.digitBase ^ 2 := by
    have hs := (digitExponent_spec node.matchingCap).1
    rw [show node.digitBase ^ 2 = 4 ^ node.digitWidth by
      unfold SelectionInstructions.digitBase SelectionInstructions.digitWidth Bilinear.digitBase
      rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]]
    exact hs
  let z := node.position pair.1 pair.2
  have hz : z < S.plan.secondWidth old := by change node.position pair.1 pair.2 < _; rw [hPos]; exact j.isLt
  change (if h : z < S.plan.secondWidth old then (H.privateSums old ⟨z, h⟩).toNat else 0) %
    node.digitBase ^ 2 = _
  rw [dite_eq_left hz, show (⟨z, hz⟩ : Fin (S.plan.secondWidth old)) = j from Fin.ext hPos,
    Nat.mod_eq_of_lt (hBound.trans_lt hDigits)]

theorem selectorData_sum_le (H : OrderHonestState S) (old next : Fin C.levels)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hInstructions : S.plan.InstructionsCorrect)
    {node : SelectionInstructions} (hn : node ∈ (S.plan.instructions.levels old).selectors)
    (pair : node.Omission) : ((H.selectorData old next node).sum pair).val ≤ node.matchingCap := by
  obtain ⟨j, _, _, hc, he⟩ := H.selectorData_sum_read old next hPlan hInstructions hn pair
  rw [he]
  omega

end OrderHonestState

end Obfuscation.FE1

end
