module

public import Obfuscation.Defs.MDDH

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `asm:bilateral` bounds the uniform-matrix Diffie–Hellman gap when both source encodings
of the shared scalar data are revealed. -/
def asm_bilateral (F : def_pairing) (κ k l d t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (bilateralLaw F κ k l d true) (bilateralLaw F κ k l d false)

end Obfuscation.Statements

end
