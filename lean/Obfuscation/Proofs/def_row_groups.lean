module

public import Obfuscation.Statements.def_row_groups
public import Obfuscation.Lib.Bilinear.RowGroupFacts

/-!
Outside Lean: Mathlib.Data.Finset.Basic (`Finset.mem_filter`).

Checks `def_row_groups` using the two inverse laws for the group lookup and
the product split at the current round.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

theorem def_row_groups : Statements.def_row_groups := by
  intro k M m α _ s ν a S
  dsimp only
  refine ⟨?_, ?_, ?_, grid_value_factors S a⟩
  · intro h b
    exact ⟨fun _ => Finset.mem_filter, by
      rw [leftoverClass_card]
      exact Nat.mod_lt _ S.width_pos⟩
  · intro h g
    exact ⟨g.row_strictMono, fun x => ⟨g.row_address x, rfl, rfl, rowGroupAt_groupRow g x⟩⟩
  · intro h i
    exact ⟨(rowGroupAt_eq_none_iff_leftover i S.width_pos).symm, fun _ _ => groupAt_row⟩

end Obfuscation

end
