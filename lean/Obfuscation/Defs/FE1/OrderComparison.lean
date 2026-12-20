module

public import Obfuscation.Defs.MDDH
public import Cslib.Probability.StatisticalDistance

/-!
Provenance: new-here — `def:selective-game` and `lem:order`.
The numerical quadratic scheme follows [Wee20]
Appendix A at the ranks used by the paper.

One group comparison uses the uniform-matrix game, in either one
source group or in both. A single Markov kernel binds to both challenge laws.
Sizes and gaps are unrestricted by this predicate. The equivalence
`widthComparison_iff_processMixture` gives the equivalent circuit-mixture form.
The proof of `lem:fe-selective` constructs its own size-bounded reductions and
charges their bounded draws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal

/-- The absent source tag requests the bilateral view. -/
abbrev widthChallengeLength (F : def_pairing) (κ w : ℕ) (source : Option SourceSide) : ℕ :=
  source.elim (bilateralLength F κ 2 w 1) (fun side => mddhLength F κ side 2 w 1)

def widthChallengeLaw (F : def_pairing) (κ w : ℕ) (source : Option SourceSide)
    (real : Bool) : BitLaw (widthChallengeLength F κ w source) :=
  match source with
  | none => bilateralLaw F κ 2 w 1 real
  | some side => mddhLaw F κ side 2 w 1 real

/-- Bind one common kernel to the real and random challenge laws. -/
def WidthComparison {n : ℕ} (F : def_pairing) (κ w : ℕ) (source : Option SourceSide)
    (X Y : BitLaw n) : Prop :=
  ∃ kernel : def_bits (widthChallengeLength F κ w source) → BitLaw n,
    X = (widthChallengeLaw F κ w source true).bind kernel ∧
    Y = (widthChallengeLaw F κ w source false).bind kernel

/-- Average a description-dependent statistical charge over the generator's law. -/
def groupAverage (F : def_pairing) (κ : ℕ) (charge : F.Desc κ → ℝ) : ℝ :=
  ∑' d, ((F.setup κ) d).toReal * charge d

end Obfuscation.FE1

end
