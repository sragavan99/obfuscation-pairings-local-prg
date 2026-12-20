module

public import Obfuscation.Statements.lem_matching_partition
public import Obfuscation.Lib.Bilinear.PartitionKeyCount
public import Obfuscation.Lib.Bilinear.PartitionProgram

/-!
Outside Lean: none

Checks `lem_matching_partition` using the class and cross-list laws, the
binomial tail counts, and the compiled machine for the canonical partition.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear

theorem lem_matching_partition : Statements.lem_matching_partition := by
  refine ⟨?_, partition_polynomialTime⟩
  intro B s r hB hr
  refine ⟨?_, ?_, ?_, fun C hC c hc d hd hne => partition_cross_distances hB hC hc hd hne,
    partition_exceptional_count hB, partition_matching_count hB hr,
    partition_orderedPairs_bound hr, partition_crossPairs_subset hB,
    fun _ hc => partition_crossPair_dist hB hc, partition_crossPairs_count hB⟩
  · intro c
    by_cases hc : c ∈ (partition B r).exceptional
    · exact Or.inl ⟨hc, fun _ hC hmem => partition_nonexceptional_of_mem hC hmem hc⟩
    · exact Or.inr ⟨hc, partition_matching_unique hc⟩
  · exact fun _ _ _ _ hclass hcoord => partition_class_match hclass hcoord
  · exact fun _ hC => ⟨partition_isMatching hC, partition_matching_card_le hr hC⟩

end Obfuscation

end
