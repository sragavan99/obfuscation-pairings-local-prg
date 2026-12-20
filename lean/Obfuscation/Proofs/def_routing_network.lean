module

public import Obfuscation.Statements.def_routing_network
import Obfuscation.Lib.Routing.Incidence

/-!
Outside Lean: `Mathlib.Data.List.Sort` (`List.mem_insertionSort`),
`Mathlib.Data.List.Nodup` (`List.inj_on_of_nodup_map`) and Lean's
`List.find?_some` through the proofs in `Obfuscation.Lib.Routing.Incidence`.

The two adjacency enumerations and the occurrence lookup satisfy the four incidence rules.
-/

@[expose] public section

namespace Obfuscation

theorem def_routing_network : Statements.def_routing_network :=
  fun _ _ u v i =>
    ⟨Routing.successors_iff_edge u v i, Routing.predecessors_iff_edge u v i,
      Routing.useIndex_iff_edge u v i⟩

end Obfuscation

end
