module

public import Obfuscation.Statements.cor_descents
import Obfuscation.Lib.Bilinear.ConstructionBranches
import Obfuscation.Lib.Bilinear.ConstructionReadout
import Obfuscation.Lib.Bilinear.DirectLength
import Obfuscation.Lib.Bilinear.LevelListTotal
import Obfuscation.Proofs.lem_count
import Obfuscation.Proofs.lem_descent_terminates
import Obfuscation.Proofs.lem_history_rows
import Obfuscation.Proofs.lem_list_length
import Obfuscation.Proofs.lem_node_costs

/-!
Outside Lean: none. The decoding and length proofs use the outside declarations
listed in the imported construction and length modules.

Checks cor:descents by using the fixed public level plans for recursive
decoding and by applying the count and list bounds to the same forest.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear

theorem cor_descents : Statements.cor_descents := by
  intro k M m α c
  refine ⟨fun direct X _ => ⟨c.directDecodes_all X, c.directLengthBound_of_direct X direct,
    c.directListTotal_le_bound X direct⟩, ?_⟩
  intro recursive
  obtain ⟨hA, count⟩ := lem_count c recursive
  obtain ⟨_, history⟩ := lem_history_rows c recursive
  obtain ⟨_, cost⟩ := lem_node_costs c recursive
  obtain ⟨_, lengthBound⟩ := (lem_list_length c).2.2 recursive
  obtain ⟨plan, valid, realises⟩ := construction_level_plans c hA
  have bits : 0 < c.pBits := by
    have orderBound := c.groupOrder_bounds (firstRound c.setup.rounds_pos)
    by_contra! notPos
    rw [show c.pBits = 0 by omega, pow_zero] at orderBound
    omega
  refine ⟨hA, plan, valid, ?_⟩
  intro X weights hX
  obtain ⟨nodes, _, _, shape, indices⟩ :=
    lem_descent_terminates c.setup c.schedule hA c.rootCount c.pBits c.rootAddresses bits
      c.invocationRule weights X hX
  refine ⟨fun p mem => ?_, c.matchingDecodes_of_bit hA (fun p mem => (nodes p mem).2.1), ?_,
    shape, indices, c.levelLists_le_recursiveListTotal hA X weights hX, lengthBound X weights hX,
    count X weights hX, history X weights hX, cost X weights hX⟩
  · obtain ⟨reduced, bit, _, level, _, path⟩ := nodes p mem
    exact ⟨reduced, bit, level, path⟩
  · exact ⟨c.levelStates hA X weights, construction_levelFamily_eq c hA X weights,
      realises X weights, construction_recursiveRootDecodes c hA plan X weights (realises X weights),
      construction_weightedDecodes c hA plan X weights (realises X weights) hX⟩

end Obfuscation

end
