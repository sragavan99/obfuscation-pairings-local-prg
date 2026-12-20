module

public import Obfuscation.Defs.FE1.SelectorPayload
public import Obfuscation.Defs.QuadSimulation
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
Provenance: new-here — `lem:order` and `lem:missing-entries`.

The simulated instance uses the quadratic view encoding. These
projections recover its three fields and separate the transmitted fields
from the entries supplied as masked shares to the receiving level.
-/

@[expose] public section

namespace Obfuscation.FE1

open Cslib.BitString (block)

/-- The public key, all keyed columns and the complete ciphertext. -/
structure QuadEncodedView (F : def_pairing) (κ u v Q : ℕ) where
  publicKey : def_bits (quadPublicKeyLength F κ u v)
  keys : def_bits (groupMatrixLength F κ .two Q 3)
  ciphertext : def_bits (quadCiphertextLength F κ u v)

def quadSplitView {F : def_pairing} {κ u v Q : ℕ}
    (word : def_bits (quadViewLength F κ u v Q)) : QuadEncodedView F κ u v Q :=
  let tail : def_bits (groupMatrixLength F κ .two Q 3 + quadCiphertextLength F κ u v) :=
    bitsRight (n := quadPublicKeyLength F κ u v) word
  ⟨bitsLeft word, bitsLeft tail, bitsRight tail⟩

/-- The four ciphertext vectors, retaining their fixed-width group words. -/
structure QuadEncodedCiphertext (F : def_pairing) (κ u v : ℕ) where
  c₀ : Fin 3 → def_bits (F.elementLength .one κ)
  y₁ : Fin u → def_bits (F.elementLength .one κ)
  y₀ : QuadStackIndex u v → def_bits (F.elementLength .one κ)
  y₂ : Fin v → def_bits (F.elementLength .two κ)

def quadSplitCiphertext {F : def_pairing} {κ u v : ℕ}
    (word : def_bits (quadCiphertextLength F κ u v)) : QuadEncodedCiphertext F κ u v :=
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let c₀ : def_bits (3 * one) := bitsLeft word
  let tail : def_bits (u * one + ((2 * v + 2 * u) * one + v * two)) := bitsRight word
  let y₁ : def_bits (u * one) := bitsLeft tail
  let tail₂ : def_bits ((2 * v + 2 * u) * one + v * two) := bitsRight tail
  let y₀ : def_bits ((2 * v + 2 * u) * one) := bitsLeft tail₂
  let y₂ : def_bits (v * two) := bitsRight tail₂
  ⟨block c₀, block y₁, block y₀ ∘ quadStackIndexEquiv u v, block y₂⟩

def quadEncodedOmittedAt {F : def_pairing} {κ u v : ℕ}
    (word : def_bits (quadCiphertextLength F κ u v)) (j : Fin v) : SelectorEncodedTriple F κ :=
  let ct := quadSplitCiphertext (F := F) (κ := κ) (u := u) (v := v) word
  (ct.y₂ j, fun i => ct.y₀ (.inl (i, j)))

end Obfuscation.FE1

end
