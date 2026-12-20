module

public import Obfuscation.Defs.Indist

/-!
Provenance: standard — The two stages in `def:io` and [BV15] Definition 2.2.

For each output of the first stage, the second stage is a fixed test on
one admissible pair with fixed state. Averaging the signed differences over
that output bounds the gap by the supremum of the fixed-output gaps.
-/

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `def:io` uses this internal averaging lemma at the second stage's size. -/
def lem_two_stage : Prop :=
  ∀ {AdmissiblePair : Type} {a m t : ℕ}
    (stage : PMF (AdmissiblePair × def_bits a))
    (view : AdmissiblePair → Bool → BitLaw m) (D : def_circuit (a + m) 1),
    def_test t D →
      (def_adv D (twoStageView stage view false) (twoStageView stage view true) ≤
        sSup (Set.range fun output : AdmissiblePair × def_bits a =>
          def_adv D (fixedStageView view output.1 output.2 false)
            (fixedStageView view output.1 output.2 true))) ∧
      (∀ eps : ℝ≥0, (∀ pair, def_indist t eps (view pair false) (view pair true)) →
        def_adv D (twoStageView stage view false) (twoStageView stage view true) ≤ eps)

end Obfuscation.Statements

end
