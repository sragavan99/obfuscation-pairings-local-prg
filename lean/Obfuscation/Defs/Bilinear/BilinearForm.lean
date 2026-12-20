module

public import Mathlib.Data.Matrix.Mul

/-!
Provenance: standard — `cor:layer-realise` and `lem:layer`.

A form uses indexed integer vectors and a Mathlib matrix. A list of signed
terms can specify the entries of that same matrix, including repeated terms.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped Matrix

def bilinearValue {ι κ : Type} [Fintype ι] [Fintype κ]
    (left : ι → ℤ) (coeff : Matrix ι κ ℤ) (right : κ → ℤ) : ℤ :=
  left ⬝ᵥ coeff *ᵥ right

end Obfuscation.Bilinear

end
