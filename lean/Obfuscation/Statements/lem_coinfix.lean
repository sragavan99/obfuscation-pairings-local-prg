module

public import Obfuscation.Defs.Indist

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:coinfix` preserves the same gap when the pair of input laws and the processor are chosen by shared auxiliary coins. -/
def lem_coinfix : Prop :=
  ∀ {α : Type} {n o t c : ℕ} {eps : ℝ≥0}
    (Z : PMF α) (X Y : α → BitLaw n) (P : α → def_circuit n o),
    (∀ z ∈ Z.support, circuitSize (P z) ≤ c ∧ def_indist (t + c) eps (X z) (Y z)) →
      def_indist t eps (processMixture Z X P) (processMixture Z Y P)

end Obfuscation.Statements

end
