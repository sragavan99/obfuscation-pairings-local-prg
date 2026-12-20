module

public import Obfuscation.Defs.Routing.Normalize

/-!
Provenance: new-here — `conv:ttc-normalize`.

A circuit of size at most τ with a nonempty output list is read as a
circuit with N̄ distinct referenced input sources at their original indices,
both constant sources and at most 2τ gates in topological order. Each gate
has one or two arguments. Evaluation preserves all ordered outputs, including
repeated output wires. The demand of a wire counts the gate-argument slots
and output entries reading it. The exact site count is N̄ + 2 + g + o plus
one distribution copy for each demand in excess of the first two at a wire.
The normalization uses unary gates. The gate and incidence bounds use
`circuitSize`.
-/

@[expose] public section

namespace Obfuscation.Statements

open Obfuscation.Routing

/-- `conv:ttc-normalize` gives the normal form on referenced inputs and the exact demand count. -/
def conv_ttc_normalize : Prop :=
  ∀ (N o τ : ℕ) (C : def_circuit N o), 0 < o → circuitSize C ≤ τ →
    let C' := normalize C
    C'.WellFormed ∧
      (∀ i : Fin N, i ∈ C'.inputs.toList ↔ Referenced C i) ∧
      C'.inputs.size ≤ min N τ ∧ C'.gates.size ≤ 2 * τ ∧
      (∀ x, C'.eval x = evalCircuit C x) ∧
      (∀ w : Fin C'.wireCount, C'.demands.getD w.val 0 = C'.demand w) ∧
      C'.siteDemand = C'.inputs.size + 2 + C'.gates.size + o +
        ((List.finRange C'.wireCount).map fun w => C'.demand w - 2).sum

end Obfuscation.Statements

end
