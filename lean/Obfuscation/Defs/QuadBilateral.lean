module

public import Obfuscation.Defs.MDDH

@[expose] public noncomputable section

namespace Obfuscation

/-- Bit length of the serialized bilateral row challenge. -/
abbrev bilateralRowLength (P : def_pairing) (κ w : ℕ) : ℕ :=
  P.descriptionLength κ + ((groupMatrixLength P κ .one 2 w + groupMatrixLength P κ .one 1 w) +
    (groupMatrixLength P κ .two 2 w + groupMatrixLength P κ .two 1 w))

/-- Encode `(Γ, [T]₁, [row]₁, [T]₂, [row]₂)`. The existing sampler stores `Tᵀ` and
`rowᵀ`. In the real experiment `(MS)ᵀ = Sᵀ Mᵀ` is exactly `zT`. -/
def encodeBilateralRowChallenge (P : def_pairing) (κ w : ℕ) (X : MDDHChallenge P κ 2 w 1) :
    def_bits (bilateralRowLength P κ w) :=
  bitsAppend (P.encodeDesc κ X.desc) (bitsAppend
    (bitsAppend
      (encodeGroupMatrix P κ .one X.desc (def_bracket P .one κ X.desc X.matrix.transpose))
      (encodeGroupMatrix P κ .one X.desc (def_bracket P .one κ X.desc X.response.transpose)))
    (bitsAppend
      (encodeGroupMatrix P κ .two X.desc (def_bracket P .two κ X.desc X.matrix.transpose))
      (encodeGroupMatrix P κ .two X.desc (def_bracket P .two κ X.desc X.response.transpose))))

/-- Sample the common matrix and response, and publish both source encodings in row form. -/
def bilateralRowLaw (P : def_pairing) (κ w : ℕ) (real : Bool) :
    BitLaw (bilateralRowLength P κ w) :=
  (mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) real).map
    (encodeBilateralRowChallenge P κ w)

/-- Circuit-size overhead for one width change, using the existing uniform MDDH reduction
budget at rank two and one response column. The row reordering is an input permutation. -/
def c_bilateral_width (P : def_pairing) (κ w : ℕ) : ℕ :=
  mddhReductionOverhead P κ 2 w 1

/-- Input budget for dropping the other source and transposing the selected fields. A test
relabeled onto the bilateral input has only the increase in input ports to pay. -/
def c_bilateral_projection (P : def_pairing) (κ w : ℕ) : ℕ :=
  bilateralRowLength P κ w

end Obfuscation

end
