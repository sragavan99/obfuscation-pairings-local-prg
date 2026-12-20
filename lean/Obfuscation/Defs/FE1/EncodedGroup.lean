module

public import Obfuscation.Defs.FE1.ModPDraw
public import Obfuscation.Defs.Pairing

/-!
Provenance: new-here — `def:pairing-group`, `def:fe-scheme` and `lem:modp-draw`.

Encryption and decryption receive encoded descriptions. The pairing
circuits read their orders and operate on the transmitted group words. Field
calculations use the order read from the description. This requires no
inverse map from arbitrary strings to the abstract group carriers.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

structure EncodedGroup (F : def_pairing) (κ : ℕ) where
  description : def_bits (F.descriptionLength κ)

namespace EncodedGroup

variable {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)

abbrev Word (_G : EncodedGroup F κ) (s : PairingSide) := def_bits (F.elementLength s κ)

def order : ℕ :=
  (Cslib.BitString.equivFin _ (evalCircuit (F.orderCircuit κ) G.description)).val

abbrev Scalar := ZMod G.order

def draw {width : ℕ} (tape : def_bits width) : G.Scalar := modPDraw tape

def zero (s : PairingSide) : G.Word s :=
  evalCircuit (F.operations κ s).zero G.description

def generator (s : PairingSide) : G.Word s :=
  evalCircuit (F.operations κ s).generator G.description

def add (s : PairingSide) (a b : G.Word s) : G.Word s :=
  evalCircuit (F.operations κ s).add (bitsAppend G.description (bitsAppend a b))

def neg (s : PairingSide) (a : G.Word s) : G.Word s :=
  evalCircuit (F.operations κ s).neg (bitsAppend G.description a)

def smul (s : PairingSide) (a : G.Scalar) (x : G.Word s) : G.Word s :=
  evalCircuit (F.operations κ s).smul
    (bitsAppend G.description (bitsAppend (pairingNatWord _ a.val) x))

def pair (a : G.Word .one) (b : G.Word .two) : G.Word .target :=
  evalCircuit (F.pairCircuit κ) (bitsAppend G.description (bitsAppend a b))

def bracket (s : PairingSide) (a : G.Scalar) : G.Word s := G.smul s a (G.generator s)

def sum (s : PairingSide) (values : List (G.Word s)) : G.Word s :=
  values.foldl (G.add s) (G.zero s)

def readBit (x : G.Word .target) : Bool :=
  if x = G.zero .target then false else decide (x = G.generator .target)

end EncodedGroup

end Obfuscation.FE1

end
