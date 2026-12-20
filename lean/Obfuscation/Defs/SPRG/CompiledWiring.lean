module

public import Obfuscation.Defs.SPRG.TapeForm
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
Provenance: new-here — `def:compiled-wiring`.

For a prefix of r outputs, the row tables use Φ_s(m,r) = r(d ceil(log₂(m+1)) + 2^d)
bits. In the tape wiring these follow the E_s(m)-bit framed public sampler string, for a
total of Φ_t(m,r) = E_s(m) + Φ_s(m,r) bits. The fixed padded tape length I(m) of
IdSamp is its circuit's tape width. The compiled word contains only the public string
and the requested rows. The seed sampler uses the bounded circuit of `def:sprg`.

The fields use zero-based addresses and the cslib binary order. Row tables are
stored in increasing output order. The encoder is total and its agreement is required
on supported indices of a valid generator.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib

def addressWidth (m : ℕ) : ℕ :=
  Nat.clog 2 (m + 1)

def rowWidth (m d : ℕ) : ℕ :=
  d * addressWidth m + 2 ^ d

def slotWiringLength (m d rows : ℕ) : ℕ :=
  rows * rowWidth m d

def tapeWiringLength (m d e rows : ℕ) : ℕ :=
  publicFieldLength m e + slotWiringLength m d rows

def Row.word {m : ℕ} (W : Row m) : def_bits (rowWidth m W.arity) :=
  bitsAppend
    (BitString.blocksEquiv.symm (fun j => binaryField (addressWidth m) (W.addresses j).val))
    (fun a => W.table ((BitString.equivFin W.arity).symm a))

/-- Store the first r rows using the family's fixed row width. -/
def AtLength.slotWiring {m out r : ℕ} (B : AtLength m out) (d : ℕ)
    (I : def_bits B.indexWidth) (hr : r ≤ out) : def_bits (slotWiringLength m d r) :=
  BitString.blocksEquiv.symm fun j =>
    let row := B.wire I (Fin.castLE hr j)
    if h : row.arity = d then h ▸ row.word else fun _ => false

def AtLength.tapeWiring {m out r : ℕ} (B : AtLength m out) (d e : ℕ)
    (I : def_bits B.indexWidth) (hr : r ≤ out) : def_bits (tapeWiringLength m d e r) :=
  bitsAppend (frame (tapeLength m e) (B.publicString I)) (B.slotWiring d I hr)

/-- Interpret a stored address. The modulo fallback makes decoding total on arbitrary
words, and has no effect on addresses printed by Wire. -/
def readAddress {m : ℕ} (hm : 0 < m) (field : def_bits (addressWidth m)) : Fin m :=
  ⟨((BitString.equivFin _ field).val % m), Nat.mod_lt _ hm⟩

def readRow {m d : ℕ} (hm : 0 < m) (word : def_bits (rowWidth m d)) : Row m where
  arity := d
  addresses := fun j => readAddress hm
    (BitString.block (bitsLeft (n := d * addressWidth m) word) j)
  table := fun inputs => bitsRight (n := d * addressWidth m) word (BitString.equivFin d inputs)

def readSlotRow {m d r : ℕ} (hm : 0 < m) (word : def_bits (slotWiringLength m d r))
    (j : Fin r) : Row m :=
  readRow (d := d) hm (BitString.block word j)

def unframe {capacity : ℕ} (word : def_bits (framedWidth capacity)) : List Bool :=
  let length := (BitString.equivFin (Nat.clog 2 (capacity + 1)) (bitsLeft word)).val
  (List.ofFn (bitsRight word)).take length

/-- Use only the seed sampler circuit, its public field and the designated tape prefix. -/
def AtLength.seedFromField {m out e : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ tapeLength m e)
    (field : def_bits (publicFieldLength m e)) (u : def_bits (tapeLength m e)) :
    def_bits m :=
  B.seedSampler.run (frame B.publicCapacity (unframe field)) (fun j => u (Fin.castLE hq j))

end Obfuscation.SPRG

end
