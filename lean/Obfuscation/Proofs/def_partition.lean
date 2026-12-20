module

public import Obfuscation.Statements.def_partition
public import Obfuscation.Lib.Bilinear.PartitionWords
public import Obfuscation.Lib.Bilinear.PartitionStructure

/-!
Outside Lean: Mathlib.Data.Nat.Log (`Nat.log_pow`).

Checks `def_partition`, including the greedy least-colour rule and the
equivalence of the normalized and original caps when forming pieces.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear

theorem def_partition : Statements.def_partition := by
  intro B s r hB hr
  dsimp only
  have hlog : Nat.log 2 B = s := hB ▸ Nat.log_pow (by decide) s
  have hpos : 0 < B := hB ▸ Nat.pow_pos (by decide)
  refine ⟨?_, partitionClass_iff_bits hB, orientationWord_facts s,
    fun q _ => greedyColours_facts q, ?_, ?_, (partition B r).crossPairs_mem_iff⟩
  · intro c
    simp only [partition_exceptional_iff, hlog, outsideBand, decide_eq_true_eq]
  · intro C
    rw [← hlog]
    exact partition_matching_iff_pieces hpos hr C
  · intro c
    constructor
    · intro he
      exact ((partition B r).matchingAt_eq_none_iff c).mpr fun C hC hc =>
        partition_nonexceptional_of_mem hC hc he
    · intro he
      obtain ⟨C, hC, _⟩ := partition_matching_unique he
      exact ⟨C, partition_matchingAt_of_mem hC, hC⟩

end Obfuscation

end
