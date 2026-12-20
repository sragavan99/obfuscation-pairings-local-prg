module

public import Obfuscation.Statements.lem_cross_lists
public import Obfuscation.Lib.Bilinear.CrossListFacts

/-!
Outside Lean: none.

Checks `lem_cross_lists` by the ordered cross-term bijection and the finite
matching-family count.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

theorem lem_cross_lists : Statements.lem_cross_lists := by
  intro B r hB hr
  obtain ⟨s, hs⟩ := hB
  exact ⟨partition_crossList_bijOn hs, partition_crossList_sum hs,
    partition_orderedPairs_bound hr, partition_crossPairs_iff_list hs⟩

end Obfuscation

end
