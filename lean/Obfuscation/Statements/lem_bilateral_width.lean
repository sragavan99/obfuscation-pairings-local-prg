module

public import Obfuscation.Defs.QuadSimulation
public import Obfuscation.Statements.Assumptions.asm_bilateral_row
public import Obfuscation.Statements.Assumptions.asm_mddh

/-!
Provenance: new-here — `lem:bilateral-width`.
Conjunct 3 follows Escala et al.'s random self-reducibility as cited in [Wee20] §2.1.
The serialization equivalence, bilateral width lift and either-source projections
are new in this work.

At every width `w` (including `1` and `2`), a width-three comparison with an
circuit-size overhead `c_bilateral_width` bounds the width-`w` gap by `eps + 2/(p_min - 1)`.
For a fixed group `p_min` is its order, and with group setup it is the least
order in the support. The two rank-failure charges come from multiplying both
challenge rows and matrices on the right by one independent uniform `3 × w`
matrix. Either source can be discarded by a lossless projection, charging its
circuit-size cost `c_bilateral_projection`. The width lift also holds using only the
retained source at both widths. The first clause equates the two serializations
of the bilateral experiment.
-/

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:bilateral-width` compares the row and column serializations, lifts width three to
any width `w` with the two rank-event charges, and permits either single-source projection. -/
def lem_bilateral_width : Prop :=
  ∀ (P : def_pairing) (κ w t : ℕ) (eps : ℝ≥0),
    (asm_bilateral_row P κ w t eps ↔ asm_bilateral P κ 2 w 1 t eps) ∧
    (asm_bilateral_row P κ 3 (t + c_bilateral_width P κ w) eps →
      asm_bilateral_row P κ w t (eps + quadWidthSlack P κ)) ∧
    (∀ s : SourceSide, asm_mddh P κ s 2 3 1 (t + c_bilateral_width P κ w) eps →
      asm_mddh P κ s 2 w 1 t (eps + quadWidthSlack P κ)) ∧
    (∀ s : SourceSide, asm_bilateral_row P κ w (t + c_bilateral_projection P κ w) eps →
      asm_mddh P κ s 2 w 1 t eps)

end Obfuscation.Statements

end
