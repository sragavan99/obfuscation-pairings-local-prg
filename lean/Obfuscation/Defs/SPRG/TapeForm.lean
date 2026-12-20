module

public import Obfuscation.Defs.SPRG.Hypothesis

/-!
Provenance: new-here — `def:tape-form`.

For L(m) = ceil(log₂(m+2)), choose an integer e covering the public string, seed tape
and circuit costs. The fair tape has q(m) = m L(m)^e bits. The public string is
framed by its length and padded to q(m) + ceil(log₂(q(m)+1)) bits. The real output
is the first floor(m^(1+τ)) outputs of G_I on the sampled seed. The sampler consumes
the prefix of the tape which it needs. The security test still receives the raw index.

Lean represents the rounded logarithms by natural ceiling logarithms and takes a tape
prefix using a proof of its length bound. The polylogarithmic factor bounds
the public string length, tape length and sampler circuit size per seed bit.
Running and printing time are polynomial.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

def logLength (m : ℕ) : ℕ :=
  Nat.clog 2 (m + 2)

def tapeLength (m e : ℕ) : ℕ :=
  m * logLength m ^ e

def publicFieldLength (m e : ℕ) : ℕ :=
  framedWidth (tapeLength m e)

def AtLength.TapeFits {m out : ℕ} (B : AtLength m out) (e : ℕ) : Prop :=
  (∀ I ∈ B.indexLaw.support, (B.publicString I).length ≤ tapeLength m e) ∧
    B.seedSampler.coins ≤ tapeLength m e ∧
    circuitSize B.seedSampler.circuit ≤ tapeLength m e

/-- Keep the actual sampler tape and ignore its independent fair suffix. -/
def AtLength.seedFromTape {m out q : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (I : def_bits B.indexWidth) (tape : def_bits q) :
    def_bits m :=
  B.seedSampler.run (B.publicInput I) (fun j => tape (Fin.castLE hq j))

def AtLength.tapeEval {m out q : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (I : def_bits B.indexWidth) (tape : def_bits q) :
    def_bits out :=
  B.evaluate I (B.seedFromTape hq I tape)

/-- Evaluate the tape generator with an independent uniform tape at the stated width. -/
def AtLength.tapeLaw {m out q : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (I : def_bits B.indexWidth) : BitLaw out :=
  (uniformBits q).map (B.tapeEval hq I)

end Obfuscation.SPRG

end
