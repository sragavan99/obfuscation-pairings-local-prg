module

public import Obfuscation.Defs.Routing.Network

/-!
Provenance: new-here — `def:routing-network`.

At every power-of-two side length M = 2^q at least two, the coordinates are the
n_trk = 1 + 4b_M tracks at the M² row-major addresses, with b_M from `def:params`.
The incidence relation of the two generated adjacency lists is exactly the four
rules of `def:routing-network`: unchanged-site interfaces to H (R0), low-to-high
turns (R1), ascents to the two child switches (R2) and descents back (R3). Each edge has the
same index in both lists, given by the fixed R0–R3 table in {0,…,5}. The Lean statement compares the
computable lists with the rule relation and also checks the occurrence lookup.
The lists and the lexicographic order are concrete definitions from M alone.
-/

@[expose] public section

namespace Obfuscation.Statements

open Obfuscation.Routing

/-- `def:routing-network` states the exact incidence and occurrence rule for each listed edge. -/
def def_routing_network : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (u v : Position q) (use : Fin 6),
    (⟨v, use⟩ ∈ successors u ↔ W6Edge q u v use) ∧
    (⟨u, use⟩ ∈ predecessors v ↔ W6Edge q u v use) ∧
    (useIndex u v = some use ↔ W6Edge q u v use)

end Obfuscation.Statements

end
