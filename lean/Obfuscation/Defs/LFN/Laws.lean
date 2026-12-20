module

public import Obfuscation.Defs.LFN.LocalDesc
public import Obfuscation.Defs.Indist
public import CslibFrontier.GameTheory.VonNeumannMorgenstern
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel

/-!
Provenance: published-definition — [RVV24] Definition 8 (`def:lfn-laws`).
Lean exposes the public description as a fixed-length word, uses PMFs for the exact laws and
uses cslib's binary symmetric channel for the independent Bernoulli noise.
-/

@[expose] public noncomputable section

namespace Obfuscation

/-- The convex mixture of two laws, with the first law chosen with probability `mu`. -/
abbrev lfnMixture {α : Type*} (mu : unitInterval) (G B : PMF α) : PMF α :=
  Cslib.GameTheory.VonNeumannMorgenstern.mix mu G B

/-- Independent Bernoulli noise of the specified real rate in every coordinate. -/
abbrev lfnBernoulli (m : ℕ) (eta : unitInterval) : BitLaw m :=
  Cslib.BitString.bscNoise (ι := Fin m) eta

/-- Coordinatewise exclusive or. -/
def lfnXor {m : ℕ} (x z : def_bits m) : def_bits m :=
  fun j => Bool.xor (x j) (z j)

/-- Coordinatewise XOR is addition in the bit-string Boolean ring. -/
theorem lfnXor_eq_add {m : ℕ} (x z : def_bits m) : lfnXor x z = x + z := rfl

/-- Draw the public object, the seed and the noise independently, returning the encoded public
object and the noisy value. -/
def lfnPlantedView {α : Type*} {w n m : ℕ} (encode : α → def_bits w)
    (f : α → def_bits n → def_bits m) (eta : unitInterval) (G : PMF α) : BitLaw (w + m) :=
  G.bind fun a => (uniformBits n).bind fun s =>
    (lfnBernoulli m eta).map fun e => bitsAppend (encode a) (lfnXor (f a s) e)

/-- Draw the public object and an independent uniform label. -/
def lfnRandomView {α : Type*} {w : ℕ} (encode : α → def_bits w)
    (m : ℕ) (G : PMF α) : BitLaw (w + m) :=
  G.bind fun a => (uniformBits m).map (bitsAppend (encode a))

/-- The planted law of `def:lfn-laws` presents the description itself to the test. -/
def lfnPlanted {n m d : ℕ} (hn : 0 < n) (eta : unitInterval) (G : PMF (LocalDesc n m d)) :
    BitLaw (localDescLength n m d + m) :=
  lfnPlantedView id (localEval hn) eta G

/-- Conditionally on the description and seed, the planted labels pass through cslib's
binary symmetric channel at rate η. The same description prefixes the channel output. -/
theorem lfnPlanted_eq_bsc {n m d : ℕ} (hn : 0 < n) (eta : unitInterval)
    (G : PMF (LocalDesc n m d)) :
    lfnPlanted hn eta G = G.bind (fun F => (uniformBits n).bind fun s =>
      (Cslib.BitString.bsc eta (localEval hn F s)).map (bitsAppend F)) := by
  simp only [lfnPlanted, lfnPlantedView, id_eq, Cslib.BitString.bsc_eq_map, PMF.map_comp,
    Function.comp_def, lfnXor_eq_add]

/-- The random law of `def:lfn-laws` has the same description draw. -/
def lfnRand {n m d : ℕ} (G : PMF (LocalDesc n m d)) : BitLaw (localDescLength n m d + m) :=
  lfnRandomView id m G

end Obfuscation

end
