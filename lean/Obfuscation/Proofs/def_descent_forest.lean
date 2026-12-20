module

public import Obfuscation.Statements.def_descent_forest
public import Obfuscation.Proofs.lem_descent_terminates
public import Obfuscation.Lib.Bilinear.ForestStructure

/-!
Outside Lean: none.

Checks `def_descent_forest` with explicit address uniqueness and coverage
of exactly the nonempty weighted children.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear

theorem def_descent_forest : Statements.def_descent_forest := by
  intro k M m α δ s hA roots n a hn W weights X hX
  let F := descentForest s a W weights δ.rounds_pos δ.rows_pos hA X
  have all := Obfuscation.lem_descent_terminates δ s hA roots n a hn W weights X hX
  refine ⟨descentForest_address_nodup a W weights δ.rounds_pos δ.rows_pos hA X,
    descentForest_roots a W weights δ.rounds_pos δ.rows_pos hA X,
    ?_, fun _ => descentForest_has_parent a W weights δ.rounds_pos δ.rows_pos hA X,
    ?_, ?_, ?_, ?_⟩
  · intro node hnode
    have h := all.1 node hnode
    exact ⟨h.1, h.2.1, descentForest_cells_pos a W weights δ.rounds_pos δ.rows_pos hA X hnode⟩
  · intro p hp c
    exact descentForest_iff_child a W weights δ.rounds_pos δ.rows_pos hA X hp
  · intro p hp h
    dsimp only
    intro i j l
    exact ⟨fun hChild => (ForestNode.weighted_mem_children a W weights δ.rows_pos hA p h i j l).mp
      ((descentForest_iff_child a W weights δ.rounds_pos δ.rows_pos hA X hp).mp
        ⟨hChild, ⟨.weighted i.val j l, rfl⟩⟩),
      fun hpos => descentForest_child_closed a W weights δ.rounds_pos δ.rows_pos hA X hp
        ((ForestNode.weighted_mem_children a W weights δ.rows_pos hA p h i j l).mpr hpos)⟩
  · intro node _ hlast
    exact ForestNode.children_eq_nil_of_last a W weights δ.rounds_pos δ.rows_pos hA node hlast
  · intro root ν shape h
    simp [invocationCount, h]

end Obfuscation

end
