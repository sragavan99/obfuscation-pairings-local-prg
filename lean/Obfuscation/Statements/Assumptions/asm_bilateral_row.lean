module

public import Obfuscation.Defs.QuadBilateral
public import Obfuscation.Statements.Assumptions.asm_bilateral

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `asm:bilateral-row` gives the concrete size and gap version of the two-sided row game
defined in the paper. At width three it is the bilateral 2-Lin game of [Wee20] §1.2
with a uniform 2 × 3 matrix. -/
def asm_bilateral_row (P : def_pairing) (κ w t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (bilateralRowLaw P κ w true) (bilateralRowLaw P κ w false)

end Obfuscation.Statements

end
