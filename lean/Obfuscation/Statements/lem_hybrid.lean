module

public import Obfuscation.Defs.Indist

@[expose] public section

namespace Obfuscation.Statements

open scoped BigOperators NNReal

/-- `lem:hybrid` adds the individual gaps in any finite sequence at the same test size. -/
def lem_hybrid : Prop :=
  ∀ {n H t : ℕ} (X : Fin (H + 1) → BitLaw n) (eps : Fin H → ℝ≥0),
    (∀ i, def_indist t (eps i) (X i.castSucc) (X i.succ)) →
      def_indist t (∑ i, eps i) (X 0) (X (Fin.last H))

end Obfuscation.Statements

end
