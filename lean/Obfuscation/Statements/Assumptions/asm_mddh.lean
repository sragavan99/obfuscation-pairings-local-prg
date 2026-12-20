module

public import Obfuscation.Defs.MDDH

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `asm:mddh` bounds the one-sided uniform-matrix Diffie–Hellman gap of any specified size. -/
def asm_mddh (F : def_pairing) (κ : ℕ) (s : SourceSide) (k l d t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (mddhLaw F κ s k l d true) (mddhLaw F κ s k l d false)

end Obfuscation.Statements

end
