module

public import Obfuscation.Statements.lem_routing
public import Obfuscation.Lib.Routing.DemandBounds
import Obfuscation.Lib.Routing.PlacementCorrect
import Obfuscation.Lib.Routing.TrackOffsets

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Basic`
(`Circuit.length_code_fst`) through `DemandBounds`.
The shape and offset proofs use `Mathlib.Data.List.Sort` (`List.perm_insertionSort`),
`Mathlib.Algebra.BigOperators.Group.Finset.Defs` (`Equiv.sum_comp`),
`Mathlib.Algebra.BigOperators.Fin` (`Fin.sum_univ_castSucc`, `Fin.sum_univ_succ`)
and Lean's `Nat.xor_div_two_pow`, `Nat.xor_mod_two_pow` and `List.eraseDups_cons`.
The compiler proof uses `CslibFrontier.Computability.Circuit.Local`
(`IsLocal.eq_of_isFixed`) and `CslibFrontier.Computability.Circuit.WireNumber`
(`Wire.equivFin`) through the layout evaluation lemmas. It also uses
`Mathlib.Logic.Relation` (`Relation.TransGen.trans_induction_on`),
`Mathlib.Data.List.Nodup` (`List.nodup_flatMap`, `List.Nodup.map_on`), and Lean's
`Array.foldl_toList`, `Array.getElem?_setIfInBounds` and `Option.bind_eq_some_iff`
through the routing and placement lemmas.

The four structural and RAM-charge clauses are proved separately.
-/

@[expose] public section

namespace Obfuscation

open Routing

theorem lem_routing_A : Statements.lem_routing_A :=
  ⟨fun _ => networkShape, 6144, by decide, fun _ hq => ⟨shapeWordWork_le hq, position_word_bounds hq⟩⟩

theorem lem_routing_B : Statements.lem_routing_B := by
  refine ⟨15360, by decide, ?_⟩
  intro q _ _ C positive _ formed enough
  have levels : 0 < bM q := by change 0 < 2 * q; omega
  obtain ⟨fits, _, _, placedRun, placed⟩ := placeCircuit_spec levels C formed enough
  obtain ⟨compiled, run, verified, work⟩ := compile_of_placement positive C fits placedRun placed
  exact ⟨fits, compiled, run, verified, work⟩

theorem lem_routing_C : Statements.lem_routing_C := by
  constructor
  · intro τ N o C positive _ inputs outputs gates
    have demand := C.siteDemand_le
    exact ⟨by omega, by omega⟩
  · intro q τ N o C _ _ positive cap
    refine ⟨cap_demand C cap, ?_⟩
    intro grid
    omega

theorem lem_routing_D : Statements.lem_routing_D := by
  intro q hq
  exact ⟨offsetCode_bijective, fun _ => rfl,
    fun r y => ⟨flipSite_column_bit r y, flipSite_row_bit r y⟩,
    usedTrackOffsets_exact hq, usedTrackOffsets_nodup q, usedTrackOffsets_length hq,
    ownTrackOffsets_length hq⟩

theorem lem_routing : Statements.lem_routing :=
  ⟨lem_routing_A, lem_routing_B, lem_routing_C, lem_routing_D⟩

end Obfuscation

end
