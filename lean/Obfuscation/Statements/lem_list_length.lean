module

public import Obfuscation.Defs.Bilinear.ConstructionLists

/-!
Provenance: new-here — `lem:list-length` and `eq:bd-list-length`.

The paper gives the Kₖ coefficient and its quadratic upper bound. Lean
states the bound on the actual padded direct lists and on the recursive
total with its four charges and 6k padding allowance. The direct lists use
each root's maps and the recursive total sums costs evaluated with the maps
of each node's root. A_M and F_M use the two encoding lengths through
the common payload length.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `lem:list-length` bounds the total lengths and charges in both branches. -/
def lem_list_length : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α),
    totalLengthConstant k ≤ 2 * k * (k + 250) ∧
    (c.direct → ∀ X : c.RootArrays, c.BitRoots X →
      (c.directListTotal X : ℝ) ≤ c.listLengthBound) ∧
    (¬ c.direct →
      ∃ hA : c.schedule.Admissible,
        ∀ (X : c.RootArrays) (weights : c.Weights), c.BitRoots X →
          (c.recursiveListTotal (c.forest hA X weights) : ℝ) ≤ c.listLengthBound)

end Obfuscation.Statements

end
