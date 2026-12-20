module

public import Obfuscation.Statements.lem_layer
import Obfuscation.Lib.Bilinear.LayerCounting
import Obfuscation.Lib.Bilinear.LayerPositions
import Obfuscation.Lib.Bilinear.LayerPublicBounds
import Obfuscation.Proofs.lem_matching_identity
public import Obfuscation.Statements.lem_matching_partition
import Obfuscation.Proofs.lem_cross_descent
import Obfuscation.Proofs.lem_weighted_descent

/-!
Outside Lean: Mathlib's `Fintype.prod_unique`, `Fintype.card_prod`,
`Finset.card_univ`, `Real.rpow_neg`, `div_le_iff₀`, and cast laws.
Uses Lean's `List.getElem_map`.

Checks the terminal, matching, descent and storage clauses of lem:layer.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

variable {k M m : ℕ} {α : ℝ}

private theorem layerLast (a : Addresses k M m) (ν : Fin k) (w : ℕ)
    (S : State M m ν w) (last : ν.val + 1 = k) : LayerLast a ν S := by
  refine ⟨?_, (rowBuckets_length S.shape).trans (rowBucketCount_eq_div S.shape S.width_pos)⟩
  intro c
  let current : Remaining ν := ⟨ν, le_rfl⟩
  let : Unique (Remaining ν) :=
    ⟨⟨current⟩, fun q => Subtype.ext (Fin.ext (by
      have ge : ν.val ≤ q.val.val := q.property
      have lt : q.val.val < k := q.val.isLt
      change q.val.val = ν.val
      omega))⟩
  rw [State.value, Fintype.prod_unique, mul_comm]
  rfl

private theorem layerDirect (s : Schedule k) (a : Addresses k M m) (ν : Step k)
    (S : State M m ν.round (s.B M ν.round)) : LayerDirect s a ν S := by
  refine ⟨gridAt_none_iff_leftover, directCells_mem_iff _, ?_⟩
  intro j
  rw [List.getElem_map, one_mul]
  rfl

private theorem layerFinalCount (H : Setup k M m α) (s : Schedule k)
    (S : State M m (lastRound H.rounds_pos) (s.B M (lastRound H.rounds_pos)))
    (positive : 0 < S.cellCount) :
    (S.cellCount : ℝ) / s.B M (lastRound H.rounds_pos) <
      2 * (M : ℝ) ^ (-s.beta (lastRound H.rounds_pos)) * S.cellCount := by
  let ν := lastRound H.rounds_pos
  have h := floorInvPow_lt H.rows_pos (s.B_bounds H.rows_pos ν).1 (d := 1) (by norm_num)
  rw [Real.rpow_neg (by positivity), Real.rpow_one, Real.rpow_one, mul_one] at h
  rw [div_eq_inv_mul]
  exact mul_lt_mul_of_pos_right h (by exact_mod_cast positive)

theorem layer_of_partition_uniform (partitionFacts : Statements.lem_matching_partition)
    (uniform : LayerPublicUniform) : Statements.lem_layer := by
  refine ⟨?_, layerBucketRecipes_public, uniform⟩
  intro k M m α H s a
  refine ⟨fun ν w S _ last => layerLast a ν w S last, ?_, ?_,
    fun S _ positive => layerFinalCount H s S positive⟩
  · intro ν S reduced
    let B := s.B M ν.round
    let r := s.r M ν
    let P := roundPartition (M := M) s ν
    have p := partitionFacts.1 B _ r rfl (s.r_pos M ν)
    obtain ⟨cover, _, matching, _, exceptional, matchingCountBound, _, _, _, _⟩ := p
    have coverOrdinary (c : GridCell B) (hc : c ∉ P.exceptional) :
        ∃ C ∈ P.matchings, c ∈ C := by
      rcases cover c with h | ⟨_, ⟨C, hC, _⟩⟩
      · exact (hc h.1).elim
      · exact ⟨C.val, C.property, hC⟩
    have matchingLayer : LayerMatching s a ν S := by
      refine ⟨matchingAtCell_of_not_direct P coverOrdinary, ?_, ?_, fun admissible => s.r_le H.rows_pos admissible ν⟩
      · intro g C
        obtain ⟨isMatching, size⟩ := matching C.val C.property
        obtain ⟨value, bit, monomial⟩ := Obfuscation.lem_matching_identity H s ν a S g C.val isMatching
        exact ⟨value, fun hb => ⟨(bit hb).1, (bit hb).2.trans (by exact_mod_cast size)⟩,
          fun X hX => ⟨size, monomial X hX⟩⟩
      · simp [privateSumCount, gridCount, matchingCount, grids]
    obtain ⟨_, _, _, _, _, crossMap, crossCount⟩ :=
      Obfuscation.lem_cross_descent k M m α H s ν a S reduced
    have crossBound :
        ((crossChild s ν a S).cellCount : ℝ) ≤
          ((s.r M ν : ℝ) - 1 + (s.B M ν.next : ℝ) * (s.B M ν.round : ℝ) ^ (-(1 : ℝ) / 64)) *
            S.cellCount := (by exact_mod_cast crossCount.2.1 : (_ : ℝ) ≤ _).trans crossCount.2.2
    have weightLayer : LayerWeighted s a ν S := by
      intro hd bit n hn W
      obtain ⟨_, shapes, equation⟩ := Obfuscation.lem_weighted_descent k M m α H s ν a S reduced bit hd n hn W
      exact ⟨equation, fun j₁ j₂ => (shapes j₁ j₂).2.2.2.1⟩
    obtain ⟨exceptBound, matchBound⟩ := storageCount_of_partition s ν a S.shape exceptional matchingCountBound
    have gridBound : (gridCount s ν a S.shape : ℝ) ≤ S.cellCount / (B : ℝ) ^ (2 : ℕ) := by
      have hB : (0 : ℝ) < B := by exact_mod_cast s.B_pos M ν.round
      apply (le_div_iff₀ (pow_pos hB 2)).2
      exact_mod_cast gridCount_mul_sq_le s ν a S.shape
    have gridLayer : LayerGridCounts s a ν S := by
      exact ⟨by simpa only [neg_div] using exceptBound, by simpa only [neg_div] using matchBound,
        gridBound, rowBucketCount_eq_div S.shape S.width_pos⟩
    refine ⟨layerDirect s a ν S, matchingLayer, crossMap, crossBound, weightLayer, gridLayer, ?_⟩
    intro pop populated
    have leftovers := leftoverCount_popBound s H.rows_pos H.rounds_pos a ν S pop populated
    refine ⟨populationRowGroups s H.rounds_pos H.addresses_pos a ν S pop populated, leftovers, ?_⟩
    have direct : ((directCells S.shape (a ν.round) P).length : ℝ) ≤
        (leftoverCount s ν a S.shape : ℝ) + exceptionalCount s ν a S.shape := by
      exact_mod_cast directCells_length_bound S.shape (a ν.round) P
    linarith only [direct, leftovers, gridLayer.1, gridLayer.2.1]
  · intro ν S _ pop populated
    exact ⟨s.statePopulationHalf H.rounds_pos populated S pop,
      tableCount_popBound s H.rows_pos H.rounds_pos S pop populated⟩

end Obfuscation.Bilinear

end
