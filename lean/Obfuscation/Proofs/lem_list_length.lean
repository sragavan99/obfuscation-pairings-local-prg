module

public import Obfuscation.Statements.lem_list_length
import Obfuscation.Lib.Bilinear.DirectLength
import Obfuscation.Lib.Bilinear.RecursiveLength
import Obfuscation.Proofs.lem_count
import Obfuscation.Proofs.lem_node_costs

/-!
Outside Lean: none. The direct and recursive bounds use the outside declarations
listed in `Obfuscation.Lib.Bilinear.DirectLength` and
`Obfuscation.Lib.Bilinear.RecursiveLength`.

Checks lem:list-length by combining the padded direct-list bound and the
round-by-round charge bound for the canonical forest.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear

theorem lem_list_length : Statements.lem_list_length := by
  intro k M m α c
  refine ⟨totalLengthConstant_le k, fun hd X _ => c.directListTotal_le_bound X hd, ?_⟩
  intro recursive
  obtain ⟨admissible, count⟩ := lem_count c recursive
  obtain ⟨_, cost⟩ := lem_node_costs c recursive
  exact ⟨admissible, fun X weights hX => c.recursiveListTotal_le_bound (count X weights hX) (cost X weights hX)⟩

end Obfuscation

end
