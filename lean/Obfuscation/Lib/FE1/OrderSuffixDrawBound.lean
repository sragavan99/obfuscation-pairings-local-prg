module

public import Obfuscation.Lib.FE1.OrderTerminalTape
public import Obfuscation.Lib.FE1.SelectiveNativeCharges
import Mathlib.Tactic.Ring

/-!
Checks that replacing the entire selector and quadratic suffix, including the
root quadratic draw when needed, fits the per-choice field-operation count.
Outside Lean: Mathlib's finite cardinalities, `Fin.sum_univ_succ`,
`Fin.sum_univ_castSucc`, and Lean's list sums.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- Array cardinalities give exactly three masks per omission and one draw per power. -/
theorem selectorSuffixDrawCount_eq (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    selectorSuffixDrawCount F κ node = 3 * node.triples +
      2 * SelectorPayloadLength F κ * (node.grids * node.digitBase) * (node.matchings * node.digitBase) := by
  simp only [selectorSuffixDrawCount, SelectorPlacedSlot, SelectorGuess, SelectorDigit,
    SelectionInstructions.Omission, SelectionInstructions.triples, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The public per-node field envelope used in `SecurityCounts.fieldOperations`. -/
def selectorSuffixFieldBudget (s : SelectionCounts) : ℕ :=
  s.copies * (1 + s.products * s.depthWidth) * (3 + s.columnWidth * s.depthWidth)

/-- The suffix draw array fits five copies of the public selector envelope. -/
theorem selectorSuffixDrawCount_le_fieldBudget (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    selectorSuffixDrawCount F κ node ≤ 5 * selectorSuffixFieldBudget (node.counts F κ) := by
  let L := SelectorPayloadLength F κ
  let G := node.grids * node.digitBase
  let M := node.matchings * node.digitBase
  let B := (1 + G) * (3 + M)
  have hD : 1 ≤ node.digitBase := Nat.two_pow_pos _
  have hL : 1 ≤ L := by
    change 1 ≤ selectorPayloadLength _ _
    unfold selectorPayloadLength Bilinear.payloadLength
    omega
  have hGM : G * M ≤ B := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have hN : node.triples ≤ G * M := by
    unfold SelectionInstructions.triples
    exact Nat.mul_le_mul
      (by simpa only [Nat.mul_one, G] using Nat.mul_le_mul_left node.grids hD)
      (by simpa only [Nat.mul_one, M] using Nat.mul_le_mul_left node.matchings hD)
  rw [selectorSuffixDrawCount_eq]
  change 3 * node.triples + 2 * L * G * M ≤ 5 * (L * (1 + G) * (3 + M))
  have a : node.triples ≤ L * B := (hN.trans hGM).trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right B hL)
  have b : L * (G * M) ≤ L * B := Nat.mul_le_mul_left _ hGM
  rw [Nat.mul_assoc (2 * L), Nat.mul_assoc 2 L, Nat.mul_assoc L (1 + G)]
  change 3 * node.triples + 2 * (L * (G * M)) ≤ 5 * (L * B)
  omega

private theorem incomingCosts_le {k : ℕ} (ins : InstructionList k) (cost : SelectionInstructions → ℕ) :
    (∑ t : Fin k, ((ins.incoming t).map cost).sum) ≤
      ∑ t : Fin k, (((ins.levels t).selectors).map cost).sum := by
  cases k with
  | zero => simp
  | succ k =>
    have prev (t : Fin k) : InstructionList.previousLevel t.succ = some t.castSucc := by
      simp [InstructionList.previousLevel]
      exact Fin.ext rfl
    conv_lhs => rw [Fin.sum_univ_succ]
    simp only [InstructionList.incoming, prev, Option.elim_some]
    have hzero : InstructionList.previousLevel (0 : Fin (k + 1)) = none := by
      simp [InstructionList.previousLevel]
    rw [hzero, Fin.sum_univ_castSucc]
    simp only [Option.elim_none, List.map_nil, List.sum_nil, Nat.zero_add]
    exact Nat.le_add_right _ _

private theorem sum_flatMap_nat {A : Type} (xs : List A) (f : A → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- A full suffix charges the real draw count even when some slots are unused on abort. -/
theorem SetupPlan.orderSuffixDraws_le_fieldOperations (S : SetupPlan C I o)
    (counts : SecurityCounts) (start : ℕ) :
    ((((List.finRange C.levels).drop start).map S.orderSuffixLevelDraws).sum) ≤
      9 * counts.fieldOperations S.plan.toFECounts := by
  let F := C.pairing
  let κ := C.groupIndex I
  let P := S.plan
  let q (t : Fin C.levels) := 1 + P.firstWidth t + P.secondWidth t + P.columns t
  let s (t : Fin C.levels) := ((P.instructions.levels t).selectors.map
    (fun node => selectorSuffixFieldBudget (node.counts F κ))).sum
  have hq : (P.toFECounts.levels.map fun level => 1 + level.firstList + level.secondList + level.keyColumns).sum =
      ∑ t : Fin C.levels, q t := by
    unfold PublicPlan.toFECounts LengthChoice.toFECounts
    simp only [List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hs : (P.toFECounts.selections.map selectorSuffixFieldBudget).sum = ∑ t : Fin C.levels, s t := by
    unfold PublicPlan.toFECounts LengthChoice.toFECounts
    simp only [List.map_map, List.map_flatMap, sum_flatMap_nat, InstructionList.lengthChoice,
      SelectionInstructions.lengthCounts]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hSel : (∑ t : Fin C.levels, selectorSuffixLevelDraws F κ (P.instructions.incoming t)) ≤
      5 * (∑ t : Fin C.levels, s t) := by
    refine (incomingCosts_le P.instructions (selectorSuffixDrawCount F κ)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    unfold s
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun node _ => selectorSuffixDrawCount_le_fieldBudget F κ node
  have hQuad : (∑ t : Fin C.levels, (9 + 9 * (P.firstWidth t + P.secondWidth t))) ≤
      9 * (∑ t : Fin C.levels, q t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    dsimp only [q]
    omega
  calc
    _ ≤ ((List.finRange C.levels).map S.orderSuffixLevelDraws).sum := by
      rw [List.map_drop]
      let weights := (List.finRange C.levels).map S.orderSuffixLevelDraws
      have ht : (weights.take start ++ weights.drop start).sum =
        (weights.take start).sum + (weights.drop start).sum := List.sum_append
      rw [List.take_append_drop] at ht
      change _ ≤ weights.sum
      rw [ht]
      exact Nat.le_add_left _ _
    _ = ∑ t : Fin C.levels, S.orderSuffixLevelDraws t := by rw [← List.ofFn_eq_map, List.sum_ofFn]
    _ ≤ 5 * (∑ t : Fin C.levels, s t) + 9 * (∑ t : Fin C.levels, q t) := by
      simp only [SetupPlan.orderSuffixLevelDraws, Finset.sum_add_distrib]
      simpa only [Finset.sum_add_distrib] using add_le_add hSel hQuad
    _ ≤ 9 * ((∑ t : Fin C.levels, s t) + (∑ t : Fin C.levels, q t)) := by omega
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [← hq, ← hs]
      change _ ≤ counts.fieldOperations P.toFECounts
      unfold SecurityCounts.fieldOperations selectorSuffixFieldBudget
      omega

/-- The stated field envelope has room for the full suffix. -/
theorem SetupPlan.orderSuffixDraws_le_fieldOperationBound (S : SetupPlan C I o)
    (counts : SecurityCounts) (hchoice : S.plan.toFECounts ∈ counts.choices) (start : ℕ) :
    ((((List.finRange C.levels).drop start).map S.orderSuffixLevelDraws).sum) ≤ counts.fieldOperationBound :=
  (S.orderSuffixDraws_le_fieldOperations counts start).trans
    (counts.scaledFieldOperations_le_fieldOperationBound S.plan.toFECounts hchoice (by decide))

/-- The full terminal including the root uses the same field envelope. -/
theorem SetupPlan.orderTerminalDraws_le_fieldOperations (S : SetupPlan C I o)
    (counts : SecurityCounts) : S.orderTerminalDraws ≤ 9 * counts.fieldOperations S.plan.toFECounts := by
  have hroot : S.plan.instructions.incoming S.rootLevel = [] := by
    simp [InstructionList.incoming, InstructionList.previousLevel]
  have hcount : S.orderSuffixLevelDraws S.rootLevel = S.orderRootDraws := by
    simp [SetupPlan.orderSuffixLevelDraws, selectorSuffixLevelDraws, hroot, SetupPlan.orderRootDraws]
  have hstart : 0 < (List.finRange C.levels).length := by simpa using S.hk
  have hfull : List.finRange C.levels = S.rootLevel :: S.orderLaterLevels := by
    simpa only [List.drop_zero, List.getElem_finRange, Fin.cast_mk, Nat.zero_add, SetupPlan.rootLevel, SetupPlan.orderLaterLevels] using
      (List.drop_eq_getElem_cons hstart)
  have hsum : ((List.finRange C.levels).map S.orderSuffixLevelDraws).sum = S.orderTerminalDraws := by
    conv_lhs => rw [hfull]
    simp only [List.map_cons, List.sum_cons, hcount, SetupPlan.orderTerminalDraws]
  simpa only [List.drop_zero, hsum] using S.orderSuffixDraws_le_fieldOperations counts 0

theorem SetupPlan.orderTerminalDraws_le_fieldOperationBound (S : SetupPlan C I o)
    (counts : SecurityCounts) (hchoice : S.plan.toFECounts ∈ counts.choices) :
    S.orderTerminalDraws ≤ counts.fieldOperationBound :=
  (S.orderTerminalDraws_le_fieldOperations counts).trans
    (counts.scaledFieldOperations_le_fieldOperationBound S.plan.toFECounts hchoice (by decide))

end Obfuscation.FE1

end
