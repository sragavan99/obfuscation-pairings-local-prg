module

public import Obfuscation.Lib.FE1.SelectorContinuationDistance
public import Obfuscation.Lib.FE1.SelectiveNativeCharges
import Obfuscation.Lib.FE1.OrderSuffixDrawBound
public import Obfuscation.Lib.FE1.SelectorReductionDimensions
public import Obfuscation.Statements.def_instruction_list
import Mathlib.Tactic.Ring

/-!
Checks that the preceding native words, local selector row, and continuation
all fit the single per-endpoint field envelope.
Outside Lean: Mathlib's `Fintype.card_fin`, `List.le_sum_of_mem`, and natural arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem rowDraws_le_suffixDraws (F : def_pairing) (κ : ℕ) (node : SelectionInstructions)
    (active : 0 < node.triples) :
    selectorRowDrawCount F κ node.matchingCap (Fin node.grids) (Fin node.matchings) ≤
      4 * selectorSuffixDrawCount F κ node := by
  let G := node.grids
  let M := node.matchings
  let D := node.digitBase
  let L := SelectorPayloadLength F κ
  have hG : 1 ≤ G := Nat.pos_of_mul_pos_right active
  have hM : 1 ≤ M := Nat.pos_of_mul_pos_left active
  have hD : 1 ≤ D := Nat.two_pow_pos _
  have hGG : G * D ≤ (G * D) * (M * D) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hM hD)
  have hMM : M * D ≤ (G * D) * (M * D) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hG hD)
  have hb := Nat.mul_le_mul_left L hGG
  have hc := Nat.mul_le_mul_left L hMM
  rw [selectorRowDrawCount_eq, selectorSuffixDrawCount_eq]
  simp only [Fintype.card_fin]
  change L * D * (4 * G + 2 * M) + 2 * L * G * M * D ^ 2 ≤ 4 * (3 * node.triples + 2 * L * (G * D) * (M * D))
  have hEq₁ : L * D * (4 * G + 2 * M) = 4 * (L * (G * D)) + 2 * (L * (M * D)) := by ring
  have hEq₂ : 2 * L * G * M * D ^ 2 = 2 * (L * ((G * D) * (M * D))) := by ring
  have hEq₃ : 2 * L * (G * D) * (M * D) = 2 * (L * ((G * D) * (M * D))) := by ring
  rw [hEq₁, hEq₂, hEq₃]
  omega

theorem SetupPlan.selectorContinuationDraws_le_fieldOperations (S : SetupPlan C I o)
    (counts : SecurityCounts) (t : Fin C.levels) :
    S.selectorContinuationDraws t ≤ 18 * counts.fieldOperations S.plan.toFECounts := by
  let F := C.pairing
  let κ := C.groupIndex I
  let nodes := S.plan.instructions.incoming t
  have hPlace : selectorContinuationPlacedDraws F κ nodes ≤ selectorSuffixLevelDraws F κ nodes := by
    unfold selectorContinuationPlacedDraws selectorSuffixLevelDraws selectorSuffixDrawCount
    exact List.sum_le_sum fun node _ => Nat.le_add_left _ _
  have hLevel : S.orderSuffixLevelDraws t ≤ (((List.finRange C.levels).drop 0).map S.orderSuffixLevelDraws).sum := by
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange t))
  have hLater := S.orderSuffixDraws_le_fieldOperations counts (t.val + 1)
  have hAll := S.orderSuffixDraws_le_fieldOperations counts 0
  have h : selectorContinuationPlacedDraws F κ nodes + (9 + 9 * (S.plan.firstWidth t + S.plan.secondWidth t)) ≤
      9 * counts.fieldOperations S.plan.toFECounts :=
    (Nat.add_le_add hPlace (Nat.le_refl _)).trans (hLevel.trans hAll)
  unfold selectorContinuationDraws
  change selectorContinuationPlacedDraws F κ nodes + (9 + 9 * (S.plan.firstWidth t + S.plan.secondWidth t)) +
    (((List.finRange C.levels).drop (t.val + 1)).map S.orderSuffixLevelDraws).sum ≤ _
  omega

theorem SetupPlan.selectorRowDraws_le_fieldOperations (S : SetupPlan C I o)
    (counts : SecurityCounts) (correct : S.plan.InstructionsCorrect) (t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) :
    let node := S.SelectorContinuationNode t i
    selectorRowDrawCount C.pairing (C.groupIndex I) node.matchingCap (Fin node.grids) (Fin node.matchings) ≤
      36 * counts.fieldOperations S.plan.toFECounts := by
  intro node
  let F := C.pairing
  let κ := C.groupIndex I
  let nodes := S.plan.instructions.incoming t
  have hMem : node ∈ nodes := List.get_mem _ _
  have hNode := S.plan.instructions.incoming_triples_pos correct.selectors_triples_pos t node hMem
  have hLocal : selectorSuffixDrawCount F κ node ≤ selectorSuffixLevelDraws F κ nodes :=
    List.le_sum_of_mem (List.mem_map_of_mem hMem)
  have hLevel : S.orderSuffixLevelDraws t ≤ (((List.finRange C.levels).drop 0).map S.orderSuffixLevelDraws).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange t))
  have hAll := S.orderSuffixDraws_le_fieldOperations counts 0
  have h := rowDraws_le_suffixDraws F κ node hNode
  have bound := h.trans (Nat.mul_le_mul_left 4 (hLocal.trans ((Nat.le_add_right _ _).trans (hLevel.trans hAll))))
  rw [← Nat.mul_assoc] at bound
  exact bound

private theorem columns_le_fieldOperations (P : PublicPlan C I) (counts : SecurityCounts) (t : Fin C.levels) :
    P.columns t ≤ counts.fieldOperations P.toFECounts := by
  let q (j : Fin C.levels) := 1 + P.firstWidth j + P.secondWidth j + P.columns j
  have hq : (P.toFECounts.levels.map fun level => 1 + level.firstList + level.secondList + level.keyColumns).sum =
      ∑ j : Fin C.levels, q j := by
    unfold PublicPlan.toFECounts LengthChoice.toFECounts
    simp only [List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have h : q t ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ t)
  unfold SecurityCounts.fieldOperations
  rw [hq]
  change 1 + P.firstWidth t + P.secondWidth t + P.columns t ≤ ∑ j, q j at h
  omega

theorem SetupPlan.selectorComparisonDraws_le_fieldOperationBound (S : SetupPlan C I o)
    (counts : SecurityCounts) (hChoice : S.plan.toFECounts ∈ counts.choices)
    (correct : S.plan.InstructionsCorrect) (t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) :
    let node := S.SelectorContinuationNode t i
    S.plan.orderFieldDrawCount + S.selectorContinuationDraws t +
      selectorRowDrawCount C.pairing (C.groupIndex I) node.matchingCap (Fin node.grids) (Fin node.matchings) +
      3 * SelectorRowWidth node.matchingCap (Fin node.matchings) ≤ counts.fieldOperationBound := by
  intro node
  have nativeCount := S.plan.orderFieldDrawCount_le_fieldOperations counts
  have contCount := S.selectorContinuationDraws_le_fieldOperations counts t
  have rowCount := S.selectorRowDraws_le_fieldOperations counts correct t i
  change selectorRowDrawCount C.pairing (C.groupIndex I) node.matchingCap (Fin node.grids) (Fin node.matchings) ≤ _ at rowCount
  have widthCount : SelectorRowWidth node.matchingCap (Fin node.matchings) ≤ counts.fieldOperations S.plan.toFECounts :=
    ((S.selectorDimensions_le_columns correct t).2 node (List.get_mem _ i)).2.1.trans
      (columns_le_fieldOperations S.plan counts t)
  refine (show _ ≤ 73 * counts.fieldOperations S.plan.toFECounts by omega).trans ?_
  exact counts.scaledFieldOperations_le_fieldOperationBound _ hChoice (by decide)

end Obfuscation.FE1

end
