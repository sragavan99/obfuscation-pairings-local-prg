module

public import Obfuscation.Defs.FE1.EncodedGroup
public import Obfuscation.Defs.FE1.PatternForms

/-!
Provenance: new-here — `lem:root-decode`, `def:fe-scheme` and `lem:pattern-forms`.

The decryptor uses the ordinal of each root column. It reads the
emitted bits of the connector sharing by comparing encoded target elements
with zero and the generator, and takes the aggregate mask words as encoded
target-group elements.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling OpenPower

variable {F : def_pairing} {κ : ℕ}

/-- Read the term and connector emissions for every entry of every encoded formula. -/
def rootEmittedView (q ellP W h S₀ : ℕ) (G : EncodedGroup F κ)
    (columns : ℕ → G.Word .target) :
    Sharing.SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (LocalVariables.JLoc q ellP W) :=
  fun cell f position v =>
    let j := rootColumnOrdinal q ellP W h S₀ (cell, .inl (f, position, v))
    Sharing.bitValue (G.readBit (columns j.val))

/-- Use the aggregate column directly as the target-group word for the mask. -/
def rootAggregateWord (q ellP W h S₀ : ℕ) (G : EncodedGroup F κ)
    (columns : ℕ → G.Word .target) (cell : SharingCell (Routing.M q)) (scalar : Scalar q ellP) :
    G.Word .target :=
  columns (rootColumnOrdinal q ellP W h S₀ (cell, .inr scalar)).val

end Obfuscation.FE1

end
