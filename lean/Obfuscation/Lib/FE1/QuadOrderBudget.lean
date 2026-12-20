module

public import Obfuscation.Lib.FE1.QuadOrderBoundedLinks
public import Obfuscation.Lib.FE1.SelectiveNativeCharges
import Obfuscation.Lib.FE1.OrderSuffixDrawBound
public import Obfuscation.Lib.FE1.OrderSuffixTape

/-!
Outside Lean: Mathlib's `Fintype.card_sum`, `Fintype.card_prod`,
`Fintype.card_fin`, and `Finset.single_le_sum`.
Checks the maximum of the three local quadratic tapes plus their width-matrix draws against the public field
operation envelope, with room for preceding native and subsequent suffix draws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

abbrev quadOrderTapeCount (u v : ℕ) : ℕ :=
  max (Fintype.card (QuadResponseTape u v))
    (max (Fintype.card (QuadFirstTape u v) + 3 * u) (Fintype.card (QuadSecondTape u v) + 3 * v))

theorem quadOrderTapeCount_le (u v : ℕ) : quadOrderTapeCount u v ≤ 12 * (1 + u + v) := by
  simp only [quadOrderTapeCount, QuadResponseTape, QuadFirstTape, QuadSecondTape, QuadStackTape,
    QuadStackIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, max_le_iff]
  omega

variable {C : Configuration} {I : Instance} {o : ℕ}

theorem PublicPlan.quadOrderTapeCount_le_fieldOperations (P : PublicPlan C I)
    (counts : SecurityCounts) (t : Fin C.levels) :
    quadOrderTapeCount (P.firstWidth t) (P.secondWidth t) ≤ 12 * counts.fieldOperations P.toFECounts := by
  let cost (i : Fin C.levels) := 1 + P.firstWidth i + P.secondWidth i + P.columns i
  have hq : (P.toFECounts.levels.map fun level => 1 + level.firstList + level.secondList + level.keyColumns).sum =
      ∑ i : Fin C.levels, cost i := by
    unfold PublicPlan.toFECounts LengthChoice.toFECounts
    simp only [List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have member : cost t ≤ ∑ i : Fin C.levels, cost i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (cost i)) (Finset.mem_univ t)
  refine (quadOrderTapeCount_le _ _).trans (Nat.mul_le_mul_left _ ?_)
  have sum_le : (∑ i : Fin C.levels, cost i) ≤ counts.fieldOperations P.toFECounts := by
    rw [← hq]
    unfold SecurityCounts.fieldOperations
    omega
  exact (Nat.le_add_right _ _ : _ ≤ cost t).trans (member.trans sum_le)

theorem SetupPlan.quadOrderTapes_le_fieldOperationBound (S : SetupPlan C I o)
    (counts : SecurityCounts) (hchoice : S.plan.toFECounts ∈ counts.choices) (t : Fin C.levels) :
    S.plan.orderFieldDrawCount +
      quadOrderTapeCount (S.plan.firstWidth t) (S.plan.secondWidth t) +
      (((List.finRange C.levels).drop (t.val + 1)).map S.orderSuffixLevelDraws).sum ≤
        counts.fieldOperationBound := by
  have hNative := S.plan.orderFieldDrawCount_le_fieldOperations counts
  have hLocal := S.plan.quadOrderTapeCount_le_fieldOperations counts t
  have hSuffix := S.orderSuffixDraws_le_fieldOperations counts (t.val + 1)
  exact (show _ ≤ 37 * counts.fieldOperations S.plan.toFECounts by omega).trans
    (counts.scaledFieldOperations_le_fieldOperationBound _ hchoice (by decide))

end Obfuscation.FE1

end
