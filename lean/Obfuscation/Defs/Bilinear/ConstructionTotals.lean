module

public import Obfuscation.Defs.Bilinear.Digits

/-!
Provenance: new-here — the lists and costs in `sec:bd-descents`, `lem:node-costs` and `lem:list-length`.

The paper charges its 32-entry upper bound to the next level and counts a
private sum D times in all. The list-entry and field-draw charges use the
common payload length L. The 3Z masks are counted with the omissions in
`lem:public-work`. These charges do not construct the selectors.
-/

@[expose] public section

namespace Obfuscation.Bilinear

/-- Charge for private sums plus the three selector-related resources. -/
structure SelectorCharges where
  privateSlots : ℕ
  listEntries : ℕ
  shiftBits : ℕ
  fieldDraws : ℕ

def SelectorCharges.total (cost : SelectorCharges) : ℕ :=
  cost.privateSlots + cost.listEntries + cost.shiftBits + cost.fieldDraws

def selectorCharges (ℓ₁ ℓ₂ r grids matchings : ℕ) : SelectorCharges :=
  let Z := grids * matchings
  if Z = 0 then ⟨0, 0, 0, 0⟩
  else
    let e := digitExponent r
    let D := digitBase r
    let L := payloadLength ℓ₁ ℓ₂
    ⟨D * Z, 32 * L * D * Z, 2 * e * Z, selectorFieldDrawCount L D grids matchings⟩

/-- The printed Kₖ is nonnegative for the allowed k ≥ 1. -/
def totalLengthConstant (k : ℕ) : ℕ :=
  2 * k ^ 2 + 500 * k - 486

/-- Padding with zeros leaves a bilinear form unchanged if no coefficient uses the padding. -/
def padListToThree (l : List ℤ) : List ℤ :=
  l ++ List.replicate (3 - l.length) 0

end Obfuscation.Bilinear

end
